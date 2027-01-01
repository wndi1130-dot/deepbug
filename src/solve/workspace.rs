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

fn inline_tests(source: &str) -> String {
    let markers = [
        "#[test]",
        "#[cfg(test)]",
        "#[tokio::test",
        "def test_",
        "describe(",
        "it(",
        "test(",
        "@pytest.",
    ];
    let offset = source
        .split_inclusive('\n')
        .scan(0, |pos, line| {
            let start = *pos;
            *pos += line.len();
            Some((start, line.trim_start()))
        })
        .find(|(_, line)| markers.iter().any(|p| line.starts_with(p)))
        .map(|(start, _)| start);
    let rust_test = ["#[test]", "#[cfg(test)]", "#[tokio::test", "#[rstest"]
        .iter()
        .filter_map(|marker| source.find(marker))
        .min();
    offset
        .into_iter()
        .chain(rust_test)
        .min()
        .and_then(|i| source.get(i..))
        .unwrap_or("")
        .to_string()
}

fn annotations(s: &str) -> Vec<&str> {
    s.lines()
        .map(str::trim)
        .filter(|l| {
            l.contains("deepbug-invariant:")
                || l.contains("deepbug-law:")
                || l.contains("deepbug-ensures:")
        })
        .collect()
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
        manifest.extend_from_slice(inline_tests(&original).as_bytes());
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
        if annotations(source) != annotations(&self.original) {
            return Err("modified invariant annotations".into());
        }
        let old = inline_tests(&self.original);
        let new = inline_tests(source);
        if autopilot::fingerprint_test_content("inline", &old).sha256
            != autopilot::fingerprint_test_content("inline", &new).sha256
        {
            return Err("modified inline tests".into());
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
                && (test_file(rel)
                    || matches!(
                        name.as_str(),
                        "cargo.toml"
                            | "package.json"
                            | "pyproject.toml"
                            | "conftest.py"
                            | "pytest.ini"
                            | "go.mod"
                            | "build.rs"
                    ))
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
}
