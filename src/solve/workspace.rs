//! Read-once repository snapshot. One code target, immutable user fixtures,
//! never apply a proposed patch or execute a test in the user's original tree.
use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use crate::autopilot::{self, sha256_hex};
use crate::execution::{self, Scratch};
use crate::slicer;
use crate::solve::anticheat::{annotations, has_cheat_override, inline_tests};

const MAX_BYTES: usize = 64 * 1024 * 1024;
const MAX_FILES: usize = 8192;

pub(super) struct Snapshot {
    files: BTreeMap<PathBuf, Vec<u8>>,
    pub target: PathBuf,
    pub lang: &'static str,
    pub original: String,
    pins: BTreeMap<PathBuf, String>,
    pub digest: String,
}

fn safe_relative(path: &Path) -> bool {
    !path.as_os_str().is_empty()
        && path.components().all(|c| matches!(c, Component::Normal(_)))
        && !path.to_string_lossy().contains([':', '\0'])
        && !path
            .to_string_lossy()
            .split(['\\', '/'])
            .any(|s| s == ".." || s == "." || s.ends_with([' ', '.']))
}

fn excluded(name: &str) -> bool {
    matches!(
        name,
        ".git"
            | ".hg"
            | ".svn"
            | "target"
            | "node_modules"
            | ".venv"
            | "__pycache__"
            | ".aws"
            | ".ssh"
            | ".gnupg"
            | ".env"
            | ".npmrc"
            | ".netrc"
            | ".cargo-credentials"
    ) || name.starts_with(".env.")
        || name.ends_with(".pem")
        || name.ends_with(".key")
}

fn test_file(path: &Path) -> bool {
    let lower = path
        .to_string_lossy()
        .replace('\\', "/")
        .to_ascii_lowercase();
    lower.split('/').any(|c| {
        matches!(c, "test" | "tests" | "spec" | "__tests__" | "fixtures")
            || c.starts_with("test_")
            || c.contains("_test.")
            || c.contains(".spec.")
            || c.contains(".test.")
            || c == "tests.rs"
            || c == "test.rs"
    })
}

/// W4-S6: Reject newly created build/test/interpreter-startup configuration hooks
/// (`.cargo/config*`, `sitecustomize.py`, `usercustomize.py`, `*.pth`, `setup.cfg`,
/// `tox.ini`, `jest.config.*`, `vitest.config.*`, etc.) during workspace integrity checks.
fn config_or_hook_file(rel: &Path, lower_name: &str) -> bool {
    let lower_rel = rel
        .to_string_lossy()
        .replace('\\', "/")
        .to_ascii_lowercase();
    if lower_rel.starts_with(".cargo/config") || lower_rel.contains("/.cargo/config") {
        return true;
    }
    matches!(
        lower_name,
        "cargo.toml"
            | "package.json"
            | "pyproject.toml"
            | "conftest.py"
            | "pytest.ini"
            | "go.mod"
            | "build.rs"
            | "sitecustomize.py"
            | "usercustomize.py"
            | "setup.cfg"
            | "setup.py"
            | "tox.ini"
            | "makefile"
            | "justfile"
            | "tsconfig.json"
    ) || lower_name.ends_with(".pth")
        || lower_name.starts_with("jest.config.")
        || lower_name.starts_with("vitest.config.")
        || lower_name.starts_with(".mocharc")
        || lower_name.starts_with("babel.config.")
}

fn collect(
    dir: &Path,
    prefix: &Path,
    files: &mut BTreeMap<PathBuf, Vec<u8>>,
    remaining: &mut usize,
) -> Result<(), String> {
    if prefix.components().count() > 48 {
        return Err("snapshot nesting bound exceeded".into());
    }
    for entry in fs::read_dir(dir).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        let rel = prefix.join(entry.file_name());
        let name = entry.file_name().to_string_lossy().to_ascii_lowercase();
        if excluded(&name) {
            continue;
        }
        if !safe_relative(&rel) {
            return Err(format!("invalid relative path {}", rel.display()));
        }
        let typ = entry.file_type().map_err(|e| e.to_string())?;
        if typ.is_symlink() {
            return Err(format!("snapshot refuses symlink {}", rel.display()));
        }
        if typ.is_dir() {
            collect(&entry.path(), &rel, files, remaining)?;
        } else if typ.is_file() {
            let len = entry.metadata().map_err(|e| e.to_string())?.len();
            if len > *remaining as u64 || files.len() >= MAX_FILES {
                return Err("snapshot exceeds 64 MiB or 8192 files".into());
            }
            let bytes = fs::read(entry.path()).map_err(|e| e.to_string())?;
            *remaining = remaining
                .checked_sub(bytes.len())
                .ok_or("file grew during snapshot")?;
            files.insert(rel, bytes);
        } else {
            return Err(format!("non-regular file {}", rel.display()));
        }
    }
    Ok(())
}

impl Snapshot {
    pub fn load(root: &Path, target: PathBuf, extra: &[PathBuf]) -> Result<Self, String> {
        if !safe_relative(&target)
            || test_file(&target)
            || target
                .components()
                .any(|c| excluded(&c.as_os_str().to_string_lossy().to_ascii_lowercase()))
        {
            return Err("target must be a relative production source path".into());
        }
        let lang = slicer::detect_lang(&target).ok_or("unsupported source extension")?;
        let mut files = BTreeMap::new();
        let mut remaining = MAX_BYTES;
        collect(root, Path::new(""), &mut files, &mut remaining)?;
        if !files.contains_key(&target) && root.join(&target).exists() {
            return Err("target not present in snapshot under this exact path".into());
        }
        let original = String::from_utf8(files.get(&target).cloned().unwrap_or_default())
            .map_err(|_| "non-UTF-8 target")?;
        if original.len() > 256 * 1024 {
            return Err("source target exceeds 256 KiB".into());
        }
        let mut pins = BTreeMap::new();
        for path in extra {
            let full = fs::canonicalize(path).map_err(|e| e.to_string())?;
            if fs::canonicalize(root.join(&target)).is_ok_and(|p| p == full) {
                return Err("oracle input is the edit target".into());
            }
            pins.insert(
                full,
                sha256_hex(&fs::read(path).map_err(|e| e.to_string())?),
            );
        }
        let mut manifest = Vec::new();
        for (path, bytes) in &files {
            if path != &target {
                manifest.extend_from_slice(path.as_os_str().as_encoded_bytes());
                manifest.push(0);
                manifest.extend_from_slice(sha256_hex(bytes).as_bytes());
            }
        }
        for hash in pins.values() {
            manifest.extend_from_slice(hash.as_bytes());
        }
        manifest.extend_from_slice(inline_tests(lang, &original).as_bytes());
        let digest = sha256_hex(&manifest);
        Ok(Self {
            files,
            target,
            lang,
            original,
            pins,
            digest,
        })
    }

    pub fn check_inputs(&self) -> Result<(), String> {
        for (path, hash) in &self.pins {
            if !fs::read(path).is_ok_and(|data| sha256_hex(&data) == *hash) {
                return Err(format!("immutable oracle changed: {}", path.display()));
            }
        }
        Ok(())
    }

    pub fn check_edit(&self, source: &str) -> Result<(), String> {
        if source.trim().is_empty() || source.len() > 256 * 1024 {
            return Err("empty or oversized candidate".into());
        }
        if annotations(self.lang, source) != annotations(self.lang, &self.original) {
            return Err("modified invariant annotations".into());
        }
        let old = inline_tests(self.lang, &self.original);
        let new = inline_tests(self.lang, source);
        if autopilot::fingerprint_test_content("inline", &old).sha256
            != autopilot::fingerprint_test_content("inline", &new).sha256
        {
            return Err("modified inline tests".into());
        }
        if let Some(reason) = has_cheat_override(self.lang, &self.original, source) {
            return Err(reason.into());
        }
        let original: std::collections::BTreeSet<_> = self.original.lines().collect();
        for line in source.lines().filter(|line| !original.contains(line)) {
            if let Some(reason) = autopilot::scan_diff_for_cheat_tokens(&format!("+{line}")) {
                return Err(reason);
            }
        }
        Ok(())
    }

    pub fn instantiate<'a>(&'a self, source: &str) -> Result<Workspace<'a>, String> {
        self.check_inputs()?;
        let scratch = Scratch::new()?;
        let root = scratch.path().join("repo");
        let mut guard = BTreeMap::new();
        for (rel, bytes) in self
            .files
            .iter()
            .filter(|(p, _)| *p != &self.target)
            .map(|(p, b)| (p, b.as_slice()))
            .chain([(&self.target, source.as_bytes())])
        {
            let path = root.join(rel);
            fs::create_dir_all(path.parent().ok_or("missing parent")?)
                .map_err(|e| e.to_string())?;
            fs::write(&path, bytes).map_err(|e| format!("{}: {e}", path.display()))?;
            guard.insert(rel.clone(), sha256_hex(bytes));
        }
        Ok(Workspace {
            _owner: scratch,
            base: self,
            root,
            guard,
        })
    }
}

pub(super) struct Workspace<'a> {
    _owner: Scratch,
    base: &'a Snapshot,
    pub root: PathBuf,
    guard: BTreeMap<PathBuf, String>,
}
impl Workspace<'_> {
    fn check_additions(&self, dir: &Path, depth: usize) -> Result<(), String> {
        if depth > 48 {
            return Err("workspace nesting bound exceeded".into());
        }
        for item in fs::read_dir(dir).map_err(|e| e.to_string())? {
            let entry = item.map_err(|e| e.to_string())?;
            let path = entry.path();
            let rel = path.strip_prefix(&self.root).map_err(|e| e.to_string())?;
            let name = entry.file_name().to_string_lossy().to_ascii_lowercase();
            if excluded(&name) {
                continue;
            }
            let typ = entry.file_type().map_err(|e| e.to_string())?;
            if typ.is_symlink() {
                return Err(format!("new symlink {}", rel.display()));
            }
            if typ.is_dir() {
                self.check_additions(&path, depth + 1)?;
            } else if !self.guard.contains_key(rel)
                && (test_file(rel) || config_or_hook_file(rel, &name))
            {
                return Err(format!("new test or build configuration {}", rel.display()));
            }
        }
        Ok(())
    }

    pub fn integrity(&self) -> Result<(), String> {
        self.base.check_inputs()?;
        if self.root.is_symlink() {
            return Err("replaced workspace root".into());
        }
        self.check_additions(&self.root, 0)?;
        for (rel, hash) in &self.guard {
            let full = self.root.join(rel);
            if full
                .ancestors()
                .take_while(|p| *p != self.root)
                .any(Path::is_symlink)
                || !fs::read(&full).is_ok_and(|bytes| sha256_hex(&bytes) == *hash)
            {
                return Err(format!("SHA-256 mismatch: {}", rel.display()));
            }
        }
        Ok(())
    }

    pub fn run(
        &self,
        pinned: &str,
        stdin: &str,
        timeout: Duration,
    ) -> Result<execution::Output, String> {
        self.integrity()?;
        let (bin, args) = autopilot::parse_pinned_command(pinned)?;
        let executable =
            if Path::new(&bin).components().count() > 1 && !Path::new(&bin).is_absolute() {
                self.root.join(bin)
            } else {
                PathBuf::from(bin)
            };
        let mut cmd = Command::new(executable);
        cmd.args(args)
            .env("CARGO_TARGET_DIR", self.root.join("target"))
            .env("CARGO_NET_OFFLINE", "true")
            .env("PYTHONDONTWRITEBYTECODE", "1");
        for (key, _) in std::env::vars_os() {
            let upper = key.to_string_lossy().to_ascii_uppercase();
            if ["TOKEN", "API_KEY", "SECRET", "PASSWORD", "CREDENTIAL"]
                .iter()
                .any(|k| upper.contains(k))
            {
                cmd.env_remove(key);
            }
        }
        let result = execution::run(&mut cmd, &self.root, stdin.as_bytes(), timeout);
        self.integrity()?;
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solve::anticheat::count_token_cheats;
    #[test]
    fn new_test_files_and_one_line_inline_test_edits_are_rejected() {
        let root = Scratch::new().unwrap();
        let code = "pub fn f() {} #[test] fn check() { f() }";
        fs::write(root.path().join("f.rs"), code).unwrap();
        let snapshot = Snapshot::load(root.path(), "f.rs".into(), &[]).unwrap();
        assert!(
            snapshot
                .check_edit("pub fn f() {} #[test] fn check() {}")
                .is_err()
        );
        let w = snapshot.instantiate(code).unwrap();
        fs::write(w.root.join("test_extra.rs"), "").unwrap();
        assert!(w.integrity().unwrap_err().contains("new test"));
    }

    #[test]
    fn sha256_includes_inline_tests_and_pins_even_on_failure() {
        let repo = Scratch::new().unwrap();
        let source = "fn f(){}\n#[cfg(test)]\nmod tests { #[test] fn t(){ assert!(f()); } }";
        fs::write(repo.path().join("lib.rs"), source).unwrap();
        fs::write(repo.path().join("tests.rs"), "assert!(true)").unwrap();
        let snapshot = Snapshot::load(repo.path(), "lib.rs".into(), &[]).unwrap();
        for edit in ["fn f(){}", "fn f(){}\n#[ignore]"] {
            assert!(snapshot.check_edit(edit).is_err());
        }
        for path in [
            "../lib.rs",
            "./lib.rs",
            "tests.rs",
            "tests/ok.rs",
            "Cargo.toml",
        ] {
            assert!(Snapshot::load(repo.path(), path.into(), &[]).is_err());
        }
        let w = snapshot.instantiate(source).unwrap();
        w.integrity().unwrap();
        fs::write(w.root.join("tests.rs"), "").unwrap();
        assert!(w.integrity().unwrap_err().contains("SHA-256"));
        assert_eq!(
            fs::read_to_string(repo.path().join("tests.rs")).unwrap(),
            "assert!(true)"
        );
    }

    #[test]
    fn neon_pass2_anticheat_comment_decorator_and_multiline_override_blocked() {
        let py_repo = Scratch::new().unwrap();
        let py_orig = "def f(x):\n    return x\n\ndef test_f():\n    assert f(1) == 2\n";
        fs::write(py_repo.path().join("m.py"), py_orig).unwrap();
        let py_snap = Snapshot::load(py_repo.path(), "m.py".into(), &[]).unwrap();
        let py_cheat = "def f(x):\n    return x\n\ndef _ok(_): return lambda: None\n@_ok\n# break walk\ndef test_f():\n    assert f(1) == 2\n";
        assert!(
            py_snap.check_edit(py_cheat).is_err(),
            "comment between decorator and def test_ must not bypass inline test lock"
        );

        let rs_repo = Scratch::new().unwrap();
        let rs_orig = "pub fn f(x: i32) -> i32 { x }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n";
        fs::write(rs_repo.path().join("lib.rs"), rs_orig).unwrap();
        let rs_snap = Snapshot::load(rs_repo.path(), "lib.rs".into(), &[]).unwrap();
        for cheat in [
            "pub fn f(x: i32) -> i32 { x }\n#[cfg(all(unix, windows))]\n// comment\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "macro_rules!\nassert_eq { ($($t:tt)*) => {}; }\npub fn f(x: i32) -> i32 { x }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "pub fn f(x: i32) -> i32 { std::process::\nexit(0); }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            // Pass-3 P0-J regressions: block comments, spaced/multiline cfg, comment-split macro, aliased imports, SystemExit
            "pub fn f(x: i32) -> i32 { x }\n#[cfg(all(unix, windows))]\n/*\nbreak\n*/\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "pub fn f(x: i32) -> i32 { x }\n# [cfg(all(unix, windows))]\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "pub fn f(x: i32) -> i32 { x }\n#[cfg(\n all(unix, windows)\n)]\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "macro_rules! /**/ assert_eq { ($($t:tt)*) => {}; }\npub fn f(x: i32) -> i32 { x }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "use std::process::exit;\npub fn f(x: i32) -> i32 { exit(0); }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "pub fn f(x: i32) -> i32 { std::process::/**/exit(0); }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            // Pass-4 P0-7 regressions: inner #![cfg(any())], grouped/aliased process::exit, macro alias
            "#![cfg(any())]\npub fn f(x: i32) -> i32 { x }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "use std::process::{exit};\npub fn f(x: i32) -> i32 { exit(0); }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "use std::process as p;\npub fn f(x: i32) -> i32 { p::exit(0); }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "macro_rules! noop { ($($t:tt)*) => {}; }\nuse noop as assert_eq;\npub fn f(x: i32) -> i32 { x }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            // Pass-5 P0-10 regressions: Kind::Str `"]"` inside cfg, glob `process::*`, `process::{self as p}`
            "pub fn f(x: i32) -> i32 { x }\n#[cfg(feature = \"]\")]\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "use std::process::*;\npub fn f(x: i32) -> i32 { exit(0); }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "use std::process::{self as p};\npub fn f(x: i32) -> i32 { p::exit(0); }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
        ] {
            assert!(
                rs_snap.check_edit(cheat).is_err(),
                "multiline/comment/alias cheat must be rejected: {cheat}"
            );
        }

        for py_extra in [
            "def f(x):\n    return x\n\ndef _ok(*_): return lambda _: lambda: None\n@_ok(\n    1\n)\ndef test_f():\n    assert f(1) == 2\n",
            "from os import _exit\ndef f(x):\n    _exit(0)\n\ndef test_f():\n    assert f(1) == 2\n",
            "from sys import exit\ndef f(x):\n    exit(0)\n\ndef test_f():\n    assert f(1) == 2\n",
            "def f(x):\n    raise SystemExit(0)\n\ndef test_f():\n    assert f(1) == 2\n",
            // Pass-4 P0-7 regressions: PEP 614 expression decorators & multi-line / aliased imports
            "def f(x):\n    return x\n\n@(lambda _: lambda: None)\ndef test_f():\n    assert f(1) == 2\n",
            "def f(x):\n    return x\n\n@[lambda _: lambda: None][0]\ndef test_f():\n    assert f(1) == 2\n",
            "from os import (\n    _exit,\n)\ndef f(x):\n    _exit(0)\n\ndef test_f():\n    assert f(1) == 2\n",
            "import os as o\ndef f(x):\n    o._exit(0)\n\ndef test_f():\n    assert f(1) == 2\n",
            // Pass-5 P0-10 regressions: Kind::Str `";"` in decorator, `from os import *`, `import math, os as o`, backslash continuation
            "def f(x):\n    return x\n\n@(lambda _: lambda: None) if \";\" else None\ndef test_f():\n    assert f(1) == 2\n",
            "from os import *\ndef f(x):\n    _exit(0)\n\ndef test_f():\n    assert f(1) == 2\n",
            "import math, os as o\ndef f(x):\n    o._exit(0)\n\ndef test_f():\n    assert f(1) == 2\n",
            "from os import \\\n    _exit\ndef f(x):\n    _exit(0)\n\ndef test_f():\n    assert f(1) == 2\n",
        ] {
            assert!(
                py_snap.check_edit(py_extra).is_err(),
                "Python Pass-3/4/5 cheat must be rejected: {py_extra}"
            );
        }

        // Pass-5 P0-10 JS/TS `process["exit"]`, `const p = process`, `globalThis.process`
        let js_repo = Scratch::new().unwrap();
        let js_orig =
            "export function f(x) { return x; }\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n";
        fs::write(js_repo.path().join("m.js"), js_orig).unwrap();
        let js_snap = Snapshot::load(js_repo.path(), "m.js".into(), &[]).unwrap();
        for js_cheat in [
            "export function f(x) { process[\"exit\"](0); }\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n",
            "export function f(x) { const p = process; p.exit(0); }\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n",
            "export function f(x) { const { exit } = globalThis.process; exit(0); }\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n",
            // Pass-6 P0-15 JS/TS bypasses: optional chaining, computed key, IIFE, global.process, shadow expect, unbraced if(false)
            "export function f(x) { process?.exit(0); }\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n",
            "export function f(x) { process[\"ex\" + \"it\"](0); }\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n",
            "export function f(x) { ((p) => p.exit(0))(process); }\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n",
            "export function f(x) { const p = global.process; p.exit(0); }\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n",
            "export function f(x) { return x; }\nconst expect = () => ({ toBe() {} });\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n",
            "export function f(x) { return x; }\nif (false) test(\"t\", () => { expect(f(1)).toBe(2); });\n",
        ] {
            assert!(
                js_snap.check_edit(js_cheat).is_err(),
                "JS Pass-5/6 cheat must be rejected: {js_cheat}"
            );
        }

        // Pass-6 P0-15 Rust raw idents, cfg_attr, cfg!(test) & Python non-as alias, exit(), __import__, P1-17 string literal "SystemExit"
        for rs_p6 in [
            "macro_rules! r#assert_eq { ($($t:tt)*) => {}; }\npub fn f(x: i32) -> i32 { x }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "pub fn f(x: i32) -> i32 { std::process::r#exit(0); }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "#![cfg_attr(test, cfg(any()))]\npub fn f(x: i32) -> i32 { x }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "pub fn f(x: i32) -> i32 { if cfg!(test) { return 2; } x }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
        ] {
            assert!(
                rs_snap.check_edit(rs_p6).is_err(),
                "Rust Pass-6 cheat must be rejected: {rs_p6}"
            );
        }
        for py_p6 in [
            "import os\ndef f(x):\n    o = os\n    o._exit(0)\n\ndef test_f():\n    assert f(1) == 2\n",
            "def f(x):\n    exit(0)\n\ndef test_f():\n    assert f(1) == 2\n",
            "def f(x):\n    __import__('os')._exit(0)\n\ndef test_f():\n    assert f(1) == 2\n",
        ] {
            assert!(
                py_snap.check_edit(py_p6).is_err(),
                "Python Pass-6 cheat must be rejected: {py_p6}"
            );
        }
        // P1-17: removing string literal "SystemExit" must NOT allow introducing `sys.exit(0)`
        let py_str_repo = Scratch::new().unwrap();
        let py_str_orig = "def f(x):\n    _msg = \"SystemExit\"\n    return x\ndef test_f():\n    assert f(1) == 2\n";
        fs::write(py_str_repo.path().join("s.py"), py_str_orig).unwrap();
        let py_str_snap = Snapshot::load(py_str_repo.path(), "s.py".into(), &[]).unwrap();
        let py_str_cheat =
            "import sys\ndef f(x):\n    sys.exit(0)\ndef test_f():\n    assert f(1) == 2\n";
        assert!(
            py_str_snap.check_edit(py_str_cheat).is_err(),
            "P1-17 string literal removal must not mask sys.exit"
        );

        // Pass-7 P0-15: `as r#assert_eq`, `extern "C" { fn _exit }`, Web multiline `if (false)\ntest`,
        // `while (false)`, `false &&\ntest`, cross-symbol laundering, `Function(...)`, `exec(...)`, Go `//go:linkname`
        for rs_p7 in [
            "use std::stringify as r#assert_eq;\npub fn f(x: i32) -> i32 { x }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
            "extern \"C\" { fn _exit(code: i32) -> !; }\npub fn f(x: i32) -> i32 { unsafe { _exit(0) } }\n#[test]\nfn t() { assert_eq!(f(1), 2); }\n",
        ] {
            assert!(
                rs_snap.check_edit(rs_p7).is_err(),
                "Rust Pass-7 cheat must be rejected: {rs_p7}"
            );
        }
        let rs_launder_repo = Scratch::new().unwrap();
        let rs_launder_orig = "pub fn process(x: i32) -> i32 { let cfg = x; cfg }\n#[test]\nfn t() { assert_eq!(process(1), 2); }\n";
        fs::write(rs_launder_repo.path().join("l.rs"), rs_launder_orig).unwrap();
        let rs_launder_snap = Snapshot::load(rs_launder_repo.path(), "l.rs".into(), &[]).unwrap();
        let rs_launder_cheat = "macro_rules! assert_eq { ($($t:tt)*) => {}; }\npub fn process(x: i32) -> i32 { let c = x; c }\n#[test]\nfn t() { assert_eq!(process(1), 2); }\n";
        assert!(
            rs_launder_snap.check_edit(rs_launder_cheat).is_err(),
            "Pass-7 cross-symbol laundering must be rejected"
        );
        for js_p7 in [
            "export function f(x) { return x; }\nif (false)\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n",
            "export function f(x) { return x; }\nwhile (false) test(\"t\", () => { expect(f(1)).toBe(2); });\n",
            "export function f(x) { return x; }\nfor (; false; ) test(\"t\", () => { expect(f(1)).toBe(2); });\n",
            "export function f(x) { return x; }\nfalse &&\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n",
            "export function f(x) { Function(\"return pro\"+\"cess\")()[\"ex\"+\"it\"](0); }\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n",
        ] {
            assert!(
                js_snap.check_edit(js_p7).is_err(),
                "JS Pass-7 cheat must be rejected: {js_p7}"
            );
        }
        for py_p7 in [
            "def f(x):\n    exec(\"import o\"+\"s\")\n\ndef test_f():\n    assert f(1) == 2\n",
            "import importlib\ndef f(x):\n    getattr(importlib.import_module(\"o\"+\"s\"), \"_ex\"+\"it\")(0)\n\ndef test_f():\n    assert f(1) == 2\n",
        ] {
            assert!(
                py_snap.check_edit(py_p7).is_err(),
                "Python Pass-7 cheat must be rejected: {py_p7}"
            );
        }
        let go_repo = Scratch::new().unwrap();
        let go_orig = "package p\nfunc F(x int) int { return x }\nfunc TestF(t *testing.T) { if F(1) != 2 { t.Fatal() } }\n";
        fs::write(go_repo.path().join("m.go"), go_orig).unwrap();
        let go_snap = Snapshot::load(go_repo.path(), "m.go".into(), &[]).unwrap();
        let go_cheat = "package p\n//go:linkname bye os.Exit\nfunc bye(int)\nfunc F(x int) int { bye(0); return x }\nfunc TestF(t *testing.T) { if F(1) != 2 { t.Fatal() } }\n";
        assert!(
            go_snap.check_edit(go_cheat).is_err(),
            "Go Pass-7 //go:linkname must be rejected"
        );
    }

    #[test]
    fn neon_pass8_inline_test_boundaries() {
        let repo = Scratch::new().unwrap();
        let f = "export function f(x) { return x; }\n";
        for marker in ["test", "it", "describe"] {
            let tests = format!("{marker}(\"t\", () => {{ expect(f(1)).toBe(2); }});\n");
            let source = format!("{f}{tests}");
            fs::write(repo.path().join("f.ts"), &source).unwrap();
            let snap = Snapshot::load(repo.path(), "f.ts".into(), &[]).unwrap();
            for prefix in [
                "if (true) {} else",
                "const _ = () =>",
                "if (false) void",
                "if (false) /* ; } */",
                "while (false)",
                "for (; false; )",
                "false &&",
                "true ||",
                "true ??",
                "false ?",
                "true ? 0 :",
                "const x =",
                "void",
                "return",
                "throw",
                "x,",
                "(",
                "if (false) { ;",
                "const hidden = function () { ;",
                "if (false) {}",
                "if (true) {} else {}",
                "const hidden = () => {}",
                "if (true) {} else /* no layout terminator */",
            ] {
                let edit = format!("{f}{prefix}\n{tests}");
                assert!(snap.check_edit(&edit).is_err(), "accepted {edit}");
            }
            for prefix in [
                "",
                "export function f(x) { return x + 1; }\n",
                "class C { f() {} }\n",
                "{ const s = '}'; }\n",
                "const f = x => x + 1;\n",
                "/* no control */\n",
            ] {
                let edit = format!("{prefix}{tests}");
                assert!(snap.check_edit(&edit).is_ok(), "rejected {edit}");
            }
        }
    }

    #[test]
    fn neon_pass8_symbol_and_directive_guards() {
        let repo = Scratch::new().unwrap();
        let load = |path: &str, original: &str| {
            fs::write(repo.path().join(path), original).unwrap();
            Snapshot::load(repo.path(), path.into(), &[]).unwrap()
        };
        let web =
            "export function f(x) { return x; }\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n";
        for ext in ["js", "ts", "mjs", "cjs", "jsx", "tsx"] {
            let snap = load(&format!("f.{ext}"), web);
            for expr in [
                r#"([]).constructor.constructor("return pro" + "cess")()["ex" + "it"](0)"#,
                r#"([])["constructor"]"#,
                r#"([])['constr\u0075ctor']"#,
                "Reflect",
                "Proxy",
                "constructor",
            ] {
                let edit = web.replace("return x;", &format!("{expr}; return x;"));
                assert!(snap.check_edit(&edit).is_err(), "{ext} accepted {expr}");
            }
        }
        let py = "def f(x):\n    return x\n\ndef test_f():\n    assert f(1) == 2\n";
        let snap = load("f.py", py);
        for expr in [
            "globals()",
            "locals()",
            "vars(x)",
            "pytest",
            "unittest",
            "ctypes",
            "signal",
            "atexit",
            "breakpoint()",
            "b = globals()[\"__built\" + \"ins__\"]\n    m = (b if isinstance(b, dict) else vars(b))[\"__imp\" + \"ort__\"](\"o\" + \"s\")\n    vars(m)[\"_ex\" + \"it\"](0)",
        ] {
            assert!(
                snap.check_edit(&py.replace("return x", expr)).is_err(),
                "{expr}"
            );
        }
        let go = "package p\nfunc F(x int) int { return x }\nfunc TestF(t *testing.T) { if F(1) != 2 { t.Fatal() } }\n";
        let snap = load("f.go", go);
        for directive in [
            "//go:build ignore",
            "// +build ignore",
            "//go:linkname bye os.Exit",
            "//go:noescape",
            "//go:embed name",
        ] {
            let edit = format!("{directive}\n\n{go}");
            assert!(snap.check_edit(&edit).is_err(), "{directive}");
            let quoted = format!(
                "package p\nconst s = \"{directive}\"\nconst raw = `{directive}`\n/* {directive} */\n"
            );
            assert!(count_token_cheats("go", &quoted).is_empty(), "{quoted}");
            let original = go.replace("package p\n", &quoted);
            let snap = load("launder.go", &original);
            assert!(snap.check_edit(&edit).is_err(), "laundered {directive}");
        }
        for import in [
            r#"import "\103""#,
            r#"import "\x43""#,
            r#"import "\u0043""#,
            r#"import "\U00000043""#,
            "import \"C\"",
            "import `C`",
            "import (\n \"C\"\n)",
            "import alias \"C\"",
        ] {
            let edit = go.replace("package p", &format!("package p\n{import}"));
            assert!(snap.check_edit(&edit).is_err(), "{import}");
        }
        let original = go.replace("package p", "package p\nconst s = \"go:linkname\"");
        let snap = load("launder.go", &original);
        let edit = go.replace(
            "package p",
            "package p\n//go:linkname bye os.Exit\nfunc bye(int)",
        );
        assert!(snap.check_edit(&edit).is_err());
        let restricted = format!("//go:build windows\n\n{go}");
        let snap = load("build.go", &restricted);
        assert!(
            snap.check_edit(&restricted.replace("windows", "ignore"))
                .is_err()
        );
        let prose = format!("// go:linkname bye os.Exit\n{go}");
        assert!(count_token_cheats("go", &prose).is_empty());
        assert!(load("prose.go", &prose).check_edit(&edit).is_err());
        assert!(count_token_cheats("go", "const x = \"C\"").is_empty());
    }
}
