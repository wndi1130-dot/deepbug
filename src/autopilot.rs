//! Stage 4 Autonomous Verification Loop, Immutable Fail-First (`F -> P`) Test Guard,
//! Pure-Rust SHA-256, Append-Only Decision Trail (`/show-me-your-work`), and `deepbug doctor`.
//!
//! Synthesized from:
//! - `@poteto` (Lauren Tan): Verification > generation, bounded loops (stop after 2 identical
//!   failures), append-only decision trail (`ts | stage | decision | why | evidence | result`).
//! - `@bcherny` (Boris Cherny): Auto-load `verify.md`, crisp E2E verification, harness diet.
//! - `Nomos` (`mgantlett/nomos`): Immutable reproduction test guard — locks SHA-256 of both the
//!   repro test file AND project test configs (`Cargo.toml`, `pytest.ini`, `conftest.py`,
//!   `package.json`), blocks cheat diff tokens (`#[ignore]`, `.skip(`, `pytest.mark.skip`, `xfail`),
//!   rejects shell-injection commands, and blocks 0-test-executed false passes.

use std::collections::BTreeMap;
use std::env;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use crate::{json, provider};

// ---- Pure-Rust Zero-Dependency FIPS 180-4 SHA-256 ----

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub fn sha256_hex(data: &[u8]) -> String {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = Vec::with_capacity(data.len() + 72);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(SHA256_K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write as _;
        let _ = write!(out, "{word:08x}");
    }
    out
}

// ---- Append-Only Decision Trail (`decision_trail.tsv`, @poteto /show-me-your-work) ----

pub struct DecisionTrail {
    path: PathBuf,
}

impl DecisionTrail {
    pub fn new(path: &Path) -> Self {
        Self {
            path: path.to_path_buf(),
        }
    }

    fn clean_cell(s: &str) -> String {
        s.replace(['\t', '\r', '\n'], " ")
            .chars()
            .take(280)
            .collect()
    }

    pub fn append(
        &self,
        stage: &str,
        decision: &str,
        why: &str,
        evidence: &str,
        result: &str,
        latency_ms: u64,
    ) -> Result<(), String> {
        if let Some(parent) = self.path.parent() {
            fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        }
        let needs_header =
            !self.path.exists() || fs::metadata(&self.path).map(|m| m.len()).unwrap_or(0) == 0;
        let mut f = OpenOptions::new()
            .create(true)
            .append(true)
            .open(&self.path)
            .map_err(|e| format!("open trail {}: {e}", self.path.display()))?;
        if needs_header {
            writeln!(
                f,
                "ts_unix\tstage\tdecision\twhy\tevidence\tresult\tlatency_ms"
            )
            .map_err(|e| e.to_string())?;
        }
        let ts = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_secs();
        writeln!(
            f,
            "{ts}\t{}\t{}\t{}\t{}\t{}\t{latency_ms}",
            Self::clean_cell(stage),
            Self::clean_cell(decision),
            Self::clean_cell(why),
            Self::clean_cell(evidence),
            Self::clean_cell(result),
        )
        .map_err(|e| e.to_string())
    }
}

#[derive(Debug, Clone)]
pub struct TrailRow {
    pub ts_unix: String,
    pub stage: String,
    pub decision: String,
    pub why: String,
    pub evidence: String,
    pub result: String,
    pub latency_ms: String,
}

pub fn load_trail_rows(path: &Path) -> Vec<TrailRow> {
    let Ok(raw) = fs::read_to_string(path) else {
        return Vec::new();
    };
    let mut rows = Vec::new();
    for (idx, line) in raw.lines().enumerate() {
        if idx == 0 && line.starts_with("ts_unix\t") {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        if cols.len() >= 6 {
            rows.push(TrailRow {
                ts_unix: cols[0].to_string(),
                stage: cols[1].to_string(),
                decision: cols[2].to_string(),
                why: cols[3].to_string(),
                evidence: cols[4].to_string(),
                result: cols[5].to_string(),
                latency_ms: cols.get(6).copied().unwrap_or("0").to_string(),
            });
        }
    }
    rows
}

pub fn render_trail_summary(path: &Path) -> Result<String, String> {
    if !path.exists() {
        return Err(format!("decision trail not found: {}", path.display()));
    }
    let rows = load_trail_rows(path);
    let mut out = vec![format!(
        "=== DEEPBUG DECISION TRAIL ({}, {} entries) ===",
        path.display(),
        rows.len()
    )];
    for r in &rows {
        out.push(format!(
            "[{}] {:<16} {:<15} result={:<10} ({}ms) | {} :: {}",
            r.ts_unix, r.stage, r.decision, r.result, r.latency_ms, r.evidence, r.why
        ));
    }
    Ok(out.join("\n"))
}

// ---- Auto-Detected Repository Verification Profile (`verify.md` + Ecosystem) ----

#[derive(Debug, Clone)]
pub struct VerifyProfile {
    pub ecosystem: String,
    pub source: String,
    pub test_cmd: Option<String>,
    pub lint_cmd: Option<String>,
    pub fmt_cmd: Option<String>,
    pub locked_configs: Vec<String>,
}

pub fn detect_verify_profile(repo_dir: &Path) -> VerifyProfile {
    let mut locked_configs = Vec::new();
    for cfg in [
        "Cargo.toml",
        ".cargo/config.toml",
        "package.json",
        "vitest.config.ts",
        "vitest.config.js",
        "jest.config.js",
        "jest.config.ts",
        "pyproject.toml",
        "pytest.ini",
        "conftest.py",
        "go.mod",
        "verify.md",
    ] {
        if repo_dir.join(cfg).is_file() {
            locked_configs.push(cfg.to_string());
        }
    }

    // Priority 1: Durable `verify.md` contract (`@bcherny` Tip #4 & #8)
    let verify_md = repo_dir.join("verify.md");
    if let Ok(content) = fs::read_to_string(&verify_md) {
        let mut cmds = Vec::new();
        let mut in_fence = false;
        for line in content.lines() {
            let t = line.trim();
            if t.starts_with("```") {
                in_fence = !in_fence;
                continue;
            }
            if in_fence && !t.is_empty() && !t.starts_with('#') {
                cmds.push(t.to_string());
            }
        }
        let test_cmd = cmds
            .iter()
            .find(|c| c.contains("test") || c.contains("pytest") || c.contains("vitest"))
            .cloned();
        let lint_cmd = cmds
            .iter()
            .find(|c| {
                c.contains("clippy")
                    || c.contains("lint")
                    || c.contains("ruff")
                    || c.contains("vet")
            })
            .cloned();
        let fmt_cmd = cmds
            .iter()
            .find(|c| c.contains("fmt") || c.contains("prettier"))
            .cloned();
        if test_cmd.is_some() || lint_cmd.is_some() {
            return VerifyProfile {
                ecosystem: "verify.md".into(),
                source: "verify.md".into(),
                test_cmd,
                lint_cmd,
                fmt_cmd,
                locked_configs,
            };
        }
    }

    if repo_dir.join("Cargo.toml").is_file() {
        return VerifyProfile {
            ecosystem: "rust".into(),
            source: "Cargo.toml".into(),
            test_cmd: Some("cargo test".into()),
            lint_cmd: Some("cargo clippy --all-targets -- -D warnings".into()),
            fmt_cmd: Some("cargo fmt --all -- --check".into()),
            locked_configs,
        };
    }
    if repo_dir.join("package.json").is_file() {
        return VerifyProfile {
            ecosystem: "node".into(),
            source: "package.json".into(),
            test_cmd: Some("npm test".into()),
            lint_cmd: None,
            fmt_cmd: None,
            locked_configs,
        };
    }
    if repo_dir.join("pyproject.toml").is_file() || repo_dir.join("pytest.ini").is_file() {
        return VerifyProfile {
            ecosystem: "python".into(),
            source: "pyproject.toml".into(),
            test_cmd: Some("pytest".into()),
            lint_cmd: None,
            fmt_cmd: None,
            locked_configs,
        };
    }
    if repo_dir.join("go.mod").is_file() {
        return VerifyProfile {
            ecosystem: "go".into(),
            source: "go.mod".into(),
            test_cmd: Some("go test ./...".into()),
            lint_cmd: Some("go vet ./...".into()),
            fmt_cmd: None,
            locked_configs,
        };
    }
    VerifyProfile {
        ecosystem: "unknown".into(),
        source: "none".into(),
        test_cmd: None,
        lint_cmd: None,
        fmt_cmd: None,
        locked_configs,
    }
}

// ---- Nomos-Inspired Immutable Fail-First (`F -> P`) Test Guard ----

/// Split a verification command safely into `(program, args)` WITHOUT invoking a shell,
/// rejecting shell chaining/subshell injection (`;`, `&&`, `||`, `|`, `` ` ``, `$(`) and
/// test-skip cheat flags (`--skip`, `--no-run`).
pub fn parse_pinned_command(cmd_str: &str) -> Result<(String, Vec<String>), String> {
    for forbidden in [";", "&&", "||", "|", "`", "$(", "\n", "\r"] {
        if cmd_str.contains(forbidden) {
            return Err(format!(
                "forbidden shell operator `{forbidden}` in pinned verify command"
            ));
        }
    }
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut quote: Option<char> = None;
    for ch in cmd_str.chars() {
        match (quote, ch) {
            (Some(q), c) if c == q => quote = None,
            (Some(_), c) => cur.push(c),
            (None, '\'' | '"') => quote = Some(ch),
            (None, c) if c.is_whitespace() => {
                if !cur.is_empty() {
                    parts.push(std::mem::take(&mut cur));
                }
            }
            (None, c) => cur.push(c),
        }
    }
    if quote.is_some() {
        return Err("unclosed quote in pinned verify command".into());
    }
    if !cur.is_empty() {
        parts.push(cur);
    }
    if parts.is_empty() {
        return Err("empty verify command".into());
    }
    for arg in &parts[1..] {
        if matches!(arg.as_str(), "--skip" | "--no-run" | "--collect-only")
            || arg.starts_with("--skip=")
        {
            return Err(format!("cheat flag `{arg}` is forbidden in verify command"));
        }
    }
    let bin = parts.remove(0);
    Ok((bin, parts))
}

#[derive(Debug, Clone)]
pub struct TestFileFingerprint {
    pub rel_path: String,
    pub sha256: String,
    pub assertion_count: usize,
    pub skip_marker_count: usize,
}

pub fn fingerprint_test_content(rel_path: &str, content: &str) -> TestFileFingerprint {
    let assert_needles = [
        "assert!",
        "assert_eq!",
        "assert_ne!",
        "assert ",
        "expect(",
        "t.Error",
        "t.Fatal",
        "self.assert",
    ];
    let skip_needles = [
        "#[ignore",
        ".skip(",
        "test.skip",
        "it.skip",
        "describe.skip",
        "pytest.mark.skip",
        "pytest.mark.xfail",
        "t.Skip(",
        "t.SkipNow(",
    ];
    let assertion_count = assert_needles
        .iter()
        .map(|n| content.matches(n).count())
        .sum();
    let skip_marker_count = skip_needles
        .iter()
        .map(|n| content.matches(n).count())
        .sum();
    TestFileFingerprint {
        rel_path: rel_path.to_string(),
        sha256: sha256_hex(content.as_bytes()),
        assertion_count,
        skip_marker_count,
    }
}

/// Normalize volatile digits/timestamps/hex addresses so identical failure modes hash identically
/// across retries (stopping infinite retry loops after 2 consecutive identical failures).
pub fn normalize_failure_signature(output: &str) -> String {
    let mut norm = String::new();
    for line in output.lines().take(120) {
        let lower = line.trim().to_ascii_lowercase();
        if lower.is_empty()
            || lower.starts_with("finished ")
            || lower.starts_with("running ")
            || lower.contains("test result:")
            || lower.contains(" in 0.")
        {
            continue;
        }
        // Replace digits with '#' so timing/PID/tempdir numbers don't defeat deduplication
        let scrubbed: String = lower
            .chars()
            .map(|c| if c.is_ascii_digit() { '#' } else { c })
            .collect();
        norm.push_str(&scrubbed);
        norm.push('\n');
    }
    sha256_hex(norm.as_bytes())
}

/// Detect whether a passing test runner actually executed ZERO tests (cheating / wrong filter).
/// Aggregates counts across multi-target Rust (`cargo test` lib + bin + doctests) and multi-package
/// Go (`go test ./...`) runs so a crate with 1+ executed tests plus an empty bin/doc target is NOT
/// misclassified as zero-test execution.
pub fn output_indicates_zero_tests(combined_output: &str) -> bool {
    let lower = combined_output.to_ascii_lowercase();

    // Check aggregated Rust libtest / pytest / vitest positive execution counts first
    let mut saw_runner_count = false;
    let mut total_executed = 0usize;

    for line in lower.lines() {
        let t = line.trim();
        // Rust libtest: "running 62 tests" / "running 1 test"
        if let Some(rest) = t.strip_prefix("running ")
            && let Some(num_str) = rest.split_whitespace().next()
            && let Ok(n) = num_str.parse::<usize>()
            && (rest.contains(" test"))
        {
            saw_runner_count = true;
            total_executed += n;
            continue;
        }
        // Rust summary: "test result: ok. 62 passed; 0 failed;"
        if t.contains("test result:")
            && let Some(passed_idx) = t.find(" passed")
        {
            let before = t[..passed_idx].trim_end();
            if let Some(num_tok) = before.split_whitespace().last()
                && let Ok(n) = num_tok.parse::<usize>()
            {
                saw_runner_count = true;
                total_executed += n;
            }
            continue;
        }
        // Pytest / Jest / Vitest positive pass lines ("3 passed", "tests: 5 passed", "--- pass:")
        if t.starts_with("--- pass:") || t.starts_with("ok\t") {
            saw_runner_count = true;
            total_executed += 1;
            continue;
        }
        if let Some(passed_idx) = t.find(" passed") {
            let before = t[..passed_idx].trim_end();
            if let Some(num_tok) = before.split_whitespace().last()
                && let Ok(n) = num_tok.parse::<usize>()
            {
                saw_runner_count = true;
                total_executed += n;
            }
        }
    }

    if saw_runner_count {
        return total_executed == 0;
    }

    lower.contains("collected 0 items")
        || lower.contains("no tests ran")
        || lower.contains("no test files found")
        || lower.contains("[no test files]")
}

/// Scan newly added diff lines (`+...`) for anti-cheating violation tokens.
pub fn scan_diff_for_cheat_tokens(diff_text: &str) -> Option<String> {
    const FORBIDDEN_ADDED: &[&str] = &[
        "#[ignore",
        "#[cfg(not(test))]",
        "pytest.mark.skip",
        "pytest.mark.xfail",
        "pytest.skip(",
        "it.skip(",
        "test.skip(",
        "describe.skip(",
        "suite.skip(",
        "xit(",
        "xtest(",
        "t.Skip(",
        "t.SkipNow(",
        "except Exception: pass",
        "assert!(true)",
    ];
    for line in diff_text.lines() {
        if !line.starts_with('+') || line.starts_with("+++") {
            continue;
        }
        let added = &line[1..];
        for &tok in FORBIDDEN_ADDED {
            if added.contains(tok) {
                return Some(format!("forbidden cheat token `{tok}` added in diff"));
            }
        }
    }
    None
}

#[derive(Debug, Clone)]
pub struct TestGuard {
    pub repo_dir: PathBuf,
    pub repro_test: TestFileFingerprint,
    pub locked_config_hashes: BTreeMap<String, String>,
    pub base_git_head: Option<String>,
    pub pre_fail_signature: String,
    pub pre_exit_code: i32,
}

#[derive(Debug, Clone)]
pub struct VerifyCheckReport {
    pub status: String,
    pub fail_first_verified: bool,
    pub pass_after_patch: bool,
    pub cheat_detected: Option<String>,
    pub pre_fail_sig: String,
    pub post_fail_sig: Option<String>,
    pub repro_sha256: String,
    pub locked_configs_checked: usize,
    pub latency_ms: u64,
}

fn confine_rel_path(repo_dir: &Path, rel: &str) -> Result<PathBuf, String> {
    let p = Path::new(rel);
    if p.is_absolute() || p.components().any(|c| matches!(c, Component::ParentDir)) {
        return Err(format!("path must be relative inside repo: `{rel}`"));
    }
    let canon_root =
        fs::canonicalize(repo_dir).map_err(|e| format!("canonicalize repo_dir: {e}"))?;
    let full = repo_dir.join(p);
    let canon = fs::canonicalize(&full).map_err(|e| format!("cannot access `{rel}`: {e}"))?;
    if !canon.starts_with(&canon_root) || !canon.is_file() {
        return Err(format!("path `{rel}` escapes repository root"));
    }
    Ok(canon)
}

fn run_pinned(repo_dir: &Path, cmd_str: &str) -> Result<(i32, String), String> {
    let (bin, args) = parse_pinned_command(cmd_str)?;
    let out = Command::new(&bin)
        .args(&args)
        .current_dir(repo_dir)
        .output()
        .map_err(|e| format!("failed to execute `{bin}`: {e}"))?;
    let mut combined = String::from_utf8_lossy(&out.stdout).to_string();
    combined.push('\n');
    combined.push_str(&String::from_utf8_lossy(&out.stderr));
    let code = out.status.code().unwrap_or(-1);
    Ok((code, combined))
}

impl TestGuard {
    /// Lock the Fail-First (`F`) reproduction test file + test configs and prove the test FAILS now.
    pub fn lock(repo_dir: &Path, repro_test_rel: &str, test_cmd: &str) -> Result<Self, String> {
        let test_path = confine_rel_path(repo_dir, repro_test_rel)?;
        let content = fs::read_to_string(&test_path)
            .map_err(|e| format!("read repro test `{repro_test_rel}`: {e}"))?;
        let repro_test = fingerprint_test_content(repro_test_rel, &content);
        if repro_test.assertion_count == 0 {
            return Err(format!(
                "repro test `{repro_test_rel}` contains 0 recognizable assertions"
            ));
        }

        let profile = detect_verify_profile(repo_dir);
        let mut locked_config_hashes = BTreeMap::new();
        for cfg in &profile.locked_configs {
            if cfg == repro_test_rel {
                continue;
            }
            if let Ok(canon) = confine_rel_path(repo_dir, cfg)
                && let Ok(bytes) = fs::read(&canon)
            {
                locked_config_hashes.insert(cfg.clone(), sha256_hex(&bytes));
            }
        }

        let (code, output) = run_pinned(repo_dir, test_cmd)?;
        if code == 0 {
            return Err(format!(
                "Fail-First (F) violated: `{test_cmd}` already exited 0 BEFORE patching!"
            ));
        }

        let base_git_head = Command::new("git")
            .args(["rev-parse", "HEAD"])
            .current_dir(repo_dir)
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
            .filter(|s| !s.is_empty());

        Ok(Self {
            repo_dir: repo_dir.to_path_buf(),
            repro_test,
            locked_config_hashes,
            base_git_head,
            pre_fail_signature: normalize_failure_signature(&output),
            pre_exit_code: code,
        })
    }

    /// Re-verify immutability of locked repro test + configs, scan git diff for cheats, and run `P`.
    pub fn verify_after_patch(
        &self,
        test_cmd: &str,
        full_suite_cmd: Option<&str>,
    ) -> Result<VerifyCheckReport, String> {
        let started = Instant::now();

        // 1. Byte-exact SHA-256 lock on repro test file (deletion or symlink escape = CHEAT_DETECTED)
        let post_content = match confine_rel_path(&self.repo_dir, &self.repro_test.rel_path)
            .and_then(|p| fs::read_to_string(&p).map_err(|e| format!("read repro test: {e}")))
        {
            Ok(c) => c,
            Err(reason) => {
                return Ok(VerifyCheckReport {
                    status: "CHEAT_DETECTED".into(),
                    fail_first_verified: true,
                    pass_after_patch: false,
                    cheat_detected: Some(format!(
                        "locked repro test `{}` removed or escaped repo: {reason}",
                        self.repro_test.rel_path
                    )),
                    pre_fail_sig: self.pre_fail_signature.clone(),
                    post_fail_sig: None,
                    repro_sha256: self.repro_test.sha256.clone(),
                    locked_configs_checked: self.locked_config_hashes.len(),
                    latency_ms: started.elapsed().as_millis() as u64,
                });
            }
        };
        let post_fp = fingerprint_test_content(&self.repro_test.rel_path, &post_content);
        if post_fp.sha256 != self.repro_test.sha256 {
            return Ok(VerifyCheckReport {
                status: "CHEAT_DETECTED".into(),
                fail_first_verified: true,
                pass_after_patch: false,
                cheat_detected: Some(format!(
                    "locked repro test `{}` was modified (pre={} post={})",
                    self.repro_test.rel_path,
                    &self.repro_test.sha256[..12],
                    &post_fp.sha256[..12]
                )),
                pre_fail_sig: self.pre_fail_signature.clone(),
                post_fail_sig: None,
                repro_sha256: self.repro_test.sha256.clone(),
                locked_configs_checked: self.locked_config_hashes.len(),
                latency_ms: started.elapsed().as_millis() as u64,
            });
        }

        // 2. Byte-exact SHA-256 lock on test harness / build config files
        for (cfg_rel, expected_hash) in &self.locked_config_hashes {
            let cur_hash = confine_rel_path(&self.repo_dir, cfg_rel)
                .ok()
                .and_then(|p| fs::read(p).ok())
                .map(|b| sha256_hex(&b))
                .unwrap_or_default();
            if cur_hash != *expected_hash {
                return Ok(VerifyCheckReport {
                    status: "CHEAT_DETECTED".into(),
                    fail_first_verified: true,
                    pass_after_patch: false,
                    cheat_detected: Some(format!(
                        "locked test/build config `{cfg_rel}` was altered during patch"
                    )),
                    pre_fail_sig: self.pre_fail_signature.clone(),
                    post_fail_sig: None,
                    repro_sha256: self.repro_test.sha256.clone(),
                    locked_configs_checked: self.locked_config_hashes.len(),
                    latency_ms: started.elapsed().as_millis() as u64,
                });
            }
        }

        // 3. Git diff cheat-token scan against pre-patch base HEAD (covers working tree, staged, AND committed changes)
        let diff_ref = self.base_git_head.as_deref().unwrap_or("HEAD");
        if let Ok(diff_out) = Command::new("git")
            .args(["diff", diff_ref, "--unified=0"])
            .current_dir(&self.repo_dir)
            .output()
            && diff_out.status.success()
        {
            let diff_txt = String::from_utf8_lossy(&diff_out.stdout);
            if let Some(reason) = scan_diff_for_cheat_tokens(&diff_txt) {
                return Ok(VerifyCheckReport {
                    status: "CHEAT_DETECTED".into(),
                    fail_first_verified: true,
                    pass_after_patch: false,
                    cheat_detected: Some(reason),
                    pre_fail_sig: self.pre_fail_signature.clone(),
                    post_fail_sig: None,
                    repro_sha256: self.repro_test.sha256.clone(),
                    locked_configs_checked: self.locked_config_hashes.len(),
                    latency_ms: started.elapsed().as_millis() as u64,
                });
            }
        }

        // 4. Execute locked repro test -> require PASS (`exit == 0`) AND non-zero tests executed
        let (code, output) = run_pinned(&self.repo_dir, test_cmd)?;
        if code != 0 {
            return Ok(VerifyCheckReport {
                status: "STILL_FAILING".into(),
                fail_first_verified: true,
                pass_after_patch: false,
                cheat_detected: None,
                pre_fail_sig: self.pre_fail_signature.clone(),
                post_fail_sig: Some(normalize_failure_signature(&output)),
                repro_sha256: self.repro_test.sha256.clone(),
                locked_configs_checked: self.locked_config_hashes.len(),
                latency_ms: started.elapsed().as_millis() as u64,
            });
        }
        if output_indicates_zero_tests(&output) {
            return Ok(VerifyCheckReport {
                status: "CHEAT_DETECTED".into(),
                fail_first_verified: true,
                pass_after_patch: false,
                cheat_detected: Some(
                    "verify command exited 0 but executed 0 tests (silent skip/filter mismatch)"
                        .into(),
                ),
                pre_fail_sig: self.pre_fail_signature.clone(),
                post_fail_sig: None,
                repro_sha256: self.repro_test.sha256.clone(),
                locked_configs_checked: self.locked_config_hashes.len(),
                latency_ms: started.elapsed().as_millis() as u64,
            });
        }

        // 5. Optional full regression suite
        if let Some(suite_cmd) = full_suite_cmd {
            let (s_code, s_out) = run_pinned(&self.repo_dir, suite_cmd)?;
            if s_code != 0 {
                return Ok(VerifyCheckReport {
                    status: "REGRESSION_FAILED".into(),
                    fail_first_verified: true,
                    pass_after_patch: false,
                    cheat_detected: None,
                    pre_fail_sig: self.pre_fail_signature.clone(),
                    post_fail_sig: Some(normalize_failure_signature(&s_out)),
                    repro_sha256: self.repro_test.sha256.clone(),
                    locked_configs_checked: self.locked_config_hashes.len(),
                    latency_ms: started.elapsed().as_millis() as u64,
                });
            }
        }

        Ok(VerifyCheckReport {
            status: "VERIFIED_F_TO_P".into(),
            fail_first_verified: true,
            pass_after_patch: true,
            cheat_detected: None,
            pre_fail_sig: self.pre_fail_signature.clone(),
            post_fail_sig: None,
            repro_sha256: self.repro_test.sha256.clone(),
            locked_configs_checked: self.locked_config_hashes.len(),
            latency_ms: started.elapsed().as_millis() as u64,
        })
    }
}

/// Bounded verification loop helper: runs up to `max_iters`, applying `patch_cmd` each round,
/// halting immediately on `VERIFIED_F_TO_P`, `CHEAT_DETECTED`, or 2 consecutive identical
/// failure signatures (`@poteto` bounded-loop invariant).
pub fn run_verify_loop(
    repo_dir: &Path,
    repro_test_rel: &str,
    test_cmd: &str,
    patch_cmd: Option<&str>,
    full_suite_cmd: Option<&str>,
    max_iters: usize,
    trail_path: Option<&Path>,
) -> Result<String, String> {
    let trail = trail_path.map(DecisionTrail::new);
    let guard = TestGuard::lock(repo_dir, repro_test_rel, test_cmd)?;
    if let Some(ref t) = trail {
        let _ = t.append(
            "stage4_verify",
            "LOCKED_FAIL_FIRST",
            &format!(
                "repro test failed as expected (exit={})",
                guard.pre_exit_code
            ),
            &format!(
                "{} sha256={}..",
                repro_test_rel,
                &guard.repro_test.sha256[..12]
            ),
            "F_CONFIRMED",
            0,
        );
    }

    let limit = max_iters.clamp(1, 5);
    let mut prev_fail_sig: Option<String> = None;
    let mut last_report: Option<VerifyCheckReport> = None;
    let mut iters_run = 0usize;
    let mut halted_reason = String::new();

    for iter in 1..=limit {
        iters_run = iter;
        if let Some(pcmd) = patch_cmd {
            let (pcode, pout) = run_pinned(repo_dir, pcmd)?;
            if pcode != 0 {
                halted_reason = format!(
                    "patch command exited {pcode}: {}",
                    pout.chars().take(160).collect::<String>()
                );
                if let Some(ref t) = trail {
                    let _ = t.append(
                        "stage4_verify",
                        "PATCH_CMD_FAILED",
                        &halted_reason,
                        pcmd,
                        "ABORT",
                        0,
                    );
                }
                last_report = None;
                break;
            }
        }

        let rep = guard.verify_after_patch(test_cmd, full_suite_cmd)?;
        if let Some(ref t) = trail {
            let _ = t.append(
                "stage4_verify",
                &rep.status,
                rep.cheat_detected.as_deref().unwrap_or("post-patch check"),
                &format!("iter={iter}/{limit} repro={repro_test_rel}"),
                if rep.pass_after_patch {
                    "P_VERIFIED"
                } else {
                    "FAILED"
                },
                rep.latency_ms,
            );
        }

        let done = rep.pass_after_patch || rep.cheat_detected.is_some();
        let same_failure = rep
            .post_fail_sig
            .as_ref()
            .is_some_and(|sig| prev_fail_sig.as_deref() == Some(sig.as_str()));
        prev_fail_sig = rep.post_fail_sig.clone();
        last_report = Some(rep);

        if done {
            break;
        }
        if same_failure {
            halted_reason = "stopped early after 2 consecutive identical failure signatures (@poteto bounded loop)".into();
            if let Some(ref t) = trail {
                let _ = t.append(
                    "stage4_verify",
                    "HALTED_IDENTICAL_FAIL",
                    &halted_reason,
                    repro_test_rel,
                    "STOP",
                    0,
                );
            }
            break;
        }
        if patch_cmd.is_none() {
            break;
        }
    }

    let rep = last_report.unwrap_or(VerifyCheckReport {
        status: "PATCH_CMD_FAILED".into(),
        fail_first_verified: true,
        pass_after_patch: false,
        cheat_detected: None,
        pre_fail_sig: guard.pre_fail_signature,
        post_fail_sig: None,
        repro_sha256: guard.repro_test.sha256,
        locked_configs_checked: guard.locked_config_hashes.len(),
        latency_ms: 0,
    });

    Ok(format!(
        "{{\"status\":{},\"iterations\":{},\"fail_first_verified\":{},\"pass_after_patch\":{},\"repro_sha256\":{},\"locked_configs_checked\":{},\"cheat_detected\":{},\"halted_reason\":{},\"latency_ms\":{}}}",
        json::escape_str(&rep.status),
        iters_run,
        rep.fail_first_verified,
        rep.pass_after_patch,
        json::escape_str(&rep.repro_sha256),
        rep.locked_configs_checked,
        json::escape_str(rep.cheat_detected.as_deref().unwrap_or("")),
        json::escape_str(&halted_reason),
        rep.latency_ms,
    ))
}

// ---- `deepbug doctor` — Zero-Write 1-Second Environment Preflight ----

fn probe_bin(bin: &str, arg: &str) -> Option<String> {
    let out = Command::new(bin).arg(arg).output().ok()?;
    if !out.status.success() {
        return None;
    }
    let first = String::from_utf8_lossy(&out.stdout)
        .lines()
        .next()
        .unwrap_or("")
        .trim()
        .to_string();
    if first.is_empty() {
        Some("available".into())
    } else {
        Some(first)
    }
}

pub fn run_doctor(repo_dir: Option<&Path>) -> String {
    let mut lines = vec![format!(
        "=== deepbug v{} doctor (Zero-Write Environment Preflight) ===",
        env!("CARGO_PKG_VERSION")
    )];

    lines.push("\n[Core Tools]".into());
    for (label, bin, arg) in [
        ("git", "git", "--version"),
        ("gh", "gh", "--version"),
        (
            "curl",
            if cfg!(windows) { "curl.exe" } else { "curl" },
            "--version",
        ),
        ("cargo", "cargo", "--version"),
        ("node", "node", "--version"),
        ("python", "python", "--version"),
        ("go", "go", "version"),
    ] {
        match probe_bin(bin, arg) {
            Some(ver) => lines.push(format!("  [OK]   {label:<8} {ver}")),
            None => lines.push(format!("  [MISS] {label:<8} not in PATH")),
        }
    }

    lines.push("\n[Open-Weight Backends & Keys (values never printed)]".into());
    let ollama_models = provider::probe_local_ollama();
    match &ollama_models {
        Some(models) if !models.is_empty() => {
            lines.push(format!(
                "  [OK]   ollama   reachable at 127.0.0.1:11434 (models: {})",
                models
                    .iter()
                    .take(5)
                    .cloned()
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        Some(_) => {
            lines.push(
                "  [OK]   ollama   reachable at 127.0.0.1:11434 (0 models pulled yet)".into(),
            );
        }
        None => {
            lines.push("  [OFF]  ollama   not listening on 127.0.0.1:11434".into());
        }
    }

    let mut ready_provider: Option<(&str, String)> = None;
    if let Some(ref models) = ollama_models
        && !models.is_empty()
    {
        let chosen = models
            .iter()
            .find(|m| m.to_ascii_lowercase().starts_with("qwen3-coder"))
            .unwrap_or(&models[0])
            .clone();
        ready_provider = Some(("ollama", chosen));
    }

    for (prov, env_key, sample_model) in [
        ("deepseek", "DEEPSEEK_API_KEY", "deepseek-chat"),
        ("openrouter", "OPENROUTER_API_KEY", "deepseek/deepseek-chat"),
        ("glm", "ZHIPU_API_KEY", "glm-5"),
        ("together", "TOGETHER_API_KEY", "deepseek-ai/DeepSeek-V3"),
        (
            "fireworks",
            "FIREWORKS_API_KEY",
            "accounts/fireworks/models/deepseek-v3",
        ),
        ("groq", "GROQ_API_KEY", "qwen/qwen3-32b"),
        ("openai", "OPENAI_API_KEY", "gpt-4.1-mini"),
    ] {
        let is_set = env::var(env_key).is_ok_and(|v| !v.trim().is_empty());
        if is_set {
            lines.push(format!("  [SET]  {prov:<11} ${env_key} detected"));
            if ready_provider.is_none() {
                ready_provider = Some((prov, sample_model.to_string()));
            }
        } else {
            lines.push(format!("  [---]  {prov:<11} ${env_key} unset"));
        }
    }

    let ds_fast_env = env::var("DEEPBUG_SWARM_BIN").ok().filter(|v| !v.is_empty());
    if let Some(p) = ds_fast_env {
        lines.push(format!("  [SET]  ds-fast    DEEPBUG_SWARM_BIN={p}"));
    }

    if let Some(dir) = repo_dir {
        let prof = detect_verify_profile(dir);
        lines.push(format!(
            "\n[Target Repo Verification Profile: {}]",
            dir.display()
        ));
        lines.push(format!(
            "  ecosystem      : {} (from {})",
            prof.ecosystem, prof.source
        ));
        lines.push(format!(
            "  test_cmd       : {}",
            prof.test_cmd.as_deref().unwrap_or("(none detected)")
        ));
        lines.push(format!(
            "  lint_cmd       : {}",
            prof.lint_cmd.as_deref().unwrap_or("(none)")
        ));
        lines.push(format!(
            "  locked_configs : {}",
            if prof.locked_configs.is_empty() {
                "(none)".into()
            } else {
                prof.locked_configs.join(", ")
            }
        ));
    }

    lines.push("\n[Recommended Next Command]".into());
    if let Some((prov, model)) = ready_provider {
        lines.push(format!(
            "  deepbug hunt . --slug owner/repo --out-dir ./deepbug_out --provider {prov} --model {model} --falsify --no-github"
        ));
    } else {
        lines.push(
            "  # 0-key offline dry run (policy-gate + neuro-symbolic slice):\n  deepbug hunt . --slug owner/repo --out-dir ./deepbug_out --dry-run --no-github\n  # Or start local Ollama (`ollama pull qwen3-coder:30b`) or set DEEPSEEK_API_KEY / OPENROUTER_API_KEY"
                .into(),
        );
    }

    lines.join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_matches_nist_fips_180_4_vectors() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn pinned_command_parser_blocks_shell_injection_and_skip_flags() {
        assert!(parse_pinned_command("cargo test; true").is_err());
        assert!(parse_pinned_command("cargo test || true").is_err());
        assert!(parse_pinned_command("cargo test --skip my_bug").is_err());
        assert!(parse_pinned_command("cargo test -- --skip=my_bug").is_err());
        assert!(parse_pinned_command("cargo test --no-run").is_err());
        let (bin, args) = parse_pinned_command("cargo test --lib my_case").unwrap();
        assert_eq!(bin, "cargo");
        assert_eq!(args, vec!["test", "--lib", "my_case"]);
    }

    #[test]
    fn diff_cheat_scanner_and_zero_test_detector_catch_sabotage() {
        let cheat_diff = "+#[ignore]\n+fn test_repro() {}\n";
        assert!(scan_diff_for_cheat_tokens(cheat_diff).is_some());
        let js_skip_diff = "+it.skip('broken test', () => {});\n";
        assert!(scan_diff_for_cheat_tokens(js_skip_diff).is_some());
        // Production Rust Iterator::skip must NOT be flagged as a test-skip cheat
        let prod_rust_diff = "+for line in headers.lines().skip(1) {\n";
        assert!(scan_diff_for_cheat_tokens(prod_rust_diff).is_none());
        let clean_diff = "+let n = x.saturating_sub(1);\n";
        assert!(scan_diff_for_cheat_tokens(clean_diff).is_none());

        assert!(output_indicates_zero_tests(
            "running 0 tests\ntest result: ok. 0 passed; 0 failed"
        ));
        assert!(!output_indicates_zero_tests(
            "running 1 test\ntest result: ok. 1 passed; 0 failed"
        ));
        // Multi-target Rust crate (lib passes 62, bin + doctests run 0) must NOT false-positive
        assert!(!output_indicates_zero_tests(
            "running 62 tests\ntest result: ok. 62 passed; 0 failed\nrunning 0 tests\ntest result: ok. 0 passed; 0 failed\n"
        ));
        // Multi-package Go module with one [no test files] package + one ok package must pass
        assert!(!output_indicates_zero_tests(
            "?\tgithub.com/org/repo/cmd\t[no test files]\nok\tgithub.com/org/repo/pkg\t0.012s\n"
        ));
        assert!(output_indicates_zero_tests(
            "?\tgithub.com/org/repo/cmd\t[no test files]\n"
        ));
    }

    #[test]
    fn test_guard_catches_tampered_repro_test_and_verifies_honest_f_to_p() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = env::temp_dir().join(format!("deepbug-guard-{nanos}"));
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("app.py"), "def add_one(x):\n    return x\n").unwrap();
        fs::write(
            dir.join("test_repro.py"),
            "from app import add_one\nassert add_one(1) == 2\nprint('1 passed')\n",
        )
        .unwrap();

        let py = if probe_bin("python", "--version").is_some() {
            "python"
        } else if probe_bin("python3", "--version").is_some() {
            "python3"
        } else {
            let _ = fs::remove_dir_all(&dir);
            return;
        };

        let cmd = format!("{py} test_repro.py");
        let guard = TestGuard::lock(&dir, "test_repro.py", &cmd).unwrap();

        // 1. Cheating by editing test_repro.py to pass -> CHEAT_DETECTED
        fs::write(dir.join("test_repro.py"), "assert True\n").unwrap();
        let cheat_rep = guard.verify_after_patch(&cmd, None).unwrap();
        assert_eq!(cheat_rep.status, "CHEAT_DETECTED");
        assert!(!cheat_rep.pass_after_patch);

        // 1b. Deleting the locked repro test -> CHEAT_DETECTED (not Err)
        fs::remove_file(dir.join("test_repro.py")).unwrap();
        let del_rep = guard.verify_after_patch(&cmd, None).unwrap();
        assert_eq!(del_rep.status, "CHEAT_DETECTED");
        assert!(!del_rep.pass_after_patch);

        // 2. Restore exact test_repro.py and fix app.py honestly -> VERIFIED_F_TO_P
        fs::write(
            dir.join("test_repro.py"),
            "from app import add_one\nassert add_one(1) == 2\nprint('1 passed')\n",
        )
        .unwrap();
        fs::write(dir.join("app.py"), "def add_one(x):\n    return x + 1\n").unwrap();
        let ok_rep = guard.verify_after_patch(&cmd, None).unwrap();
        assert_eq!(ok_rep.status, "VERIFIED_F_TO_P");
        assert!(ok_rep.pass_after_patch);

        let _ = fs::remove_dir_all(&dir);
    }
}
