//! Lean 4.35 obligation compiler. `lean-verify DIR|FILE|SPEC.json [--json]
//! [--emit path.lean] [--timeout-ms 300000]`. A spec is `{"invariant":"x >= y
//! -> x-y+y = x"}`, `{"law":"length-prefix"}` or `{"obligations":[...]}`.
//! A source line `// deepbug-invariant: x >= 1 -> x-1 < x` is an assertion.
//! On an unsigned Rust expression, `// deepbug-ensures: result <= x`
//! immediately above a function substitutes the extracted result expression
//! and adds no-wrap and divisor obligations. Unsupported bodies fail closed.
//! Models are mathematical laws, not whole-program refinement proofs. Only
//! generated syntax reaches Lean. An unsuccessful tactic is not a bug proof.

mod formula;

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use crate::autopilot::sha256_hex;
use crate::bayesian::FormalStatus;
use crate::execution::{self, Scratch};
use crate::json::escape_str as quote;
use crate::proof::{self, ProofLaw, RepoProofReport};
use crate::slicer::{self, SourceFile};
use crate::spec::{self, Value};
use crate::symbolic::{Coverage, lex};

const MODELS: &str = include_str!("lean_bridge/models.lean");
const MAX_OBLIGATIONS: usize = 256;

#[derive(Clone, Debug)]
pub struct Obligation {
    pub origin: String,
    pub claim: String,
    pub(crate) conclusion: FormalStatus,
    body: String,
}

fn section(name: &str) -> Option<&'static str> {
    MODELS
        .split("-- @")
        .skip(1)
        .filter_map(|s| s.split_once('\n'))
        .find_map(|(n, b)| (n.trim() == name).then_some(b.trim()))
}

impl Obligation {
    pub fn formula(origin: &str, expr: &str) -> Result<Self, String> {
        Ok(Self {
            origin: origin.into(),
            claim: expr.into(),
            conclusion: FormalStatus::Discharged,
            body: formula::compile(expr)?,
        })
    }
    pub fn law(origin: &str, law: &str) -> Result<Self, String> {
        let conclusion = match law {
            "collision" | "path-prefix" | "nan-order" | "overwrite" | "domain-emptiness" => {
                FormalStatus::Proven
            }
            "length-prefix" | "bounds" | "idempotence" | "lift" | "pass-at-two" => {
                FormalStatus::Discharged
            }
            _ => return Err(format!("unknown law {law}")),
        };
        let mut body = String::new();
        if matches!(law, "idempotence" | "overwrite") {
            body.push_str(section("state").ok_or("missing state model")?);
            body.push_str("\n\n");
        }
        body.push_str(section(law).ok_or("missing law template")?);
        Ok(Self {
            origin: origin.into(),
            claim: law.into(),
            conclusion,
            body,
        })
    }
    fn spec(origin: &str, v: &Value) -> Result<Self, String> {
        match v {
            Value::Text(expr) => Self::formula(origin, expr),
            _ if v.get("law").is_some() => {
                v.only(&["law"])?;
                Self::law(origin, v.field("law")?)
            }
            _ => {
                v.only(&["invariant"])?;
                Self::formula(origin, v.field("invariant")?)
            }
        }
    }
}

pub fn parse_spec(raw: &str) -> Result<Vec<Obligation>, String> {
    let spec = spec::parse(raw)?;
    let list = if let Some(items) = spec.get("obligations") {
        spec.only(&["obligations"])?;
        items.array()?
    } else if let Value::Array(items) = &spec {
        items
    } else {
        std::slice::from_ref(&spec)
    };
    if list.is_empty() || list.len() > MAX_OBLIGATIONS {
        return Err("expected 1..256 obligations".into());
    }
    list.iter()
        .enumerate()
        .map(|(i, v)| Obligation::spec(&format!("spec[{}]", i + 1), v))
        .collect()
}

/// Build only the model associated with an observed site. Keep the exact
/// source location outside Lean code, even if it contains a newline.
pub fn from_sources(
    files: &[SourceFile],
    report: &RepoProofReport,
) -> Result<Vec<Obligation>, String> {
    let mut out = Vec::new();
    for file in files {
        for (origin, claim) in crate::symbolic::arithmetic_contracts(file)? {
            out.push(Obligation::formula(&origin, &claim).map_err(|e| format!("{origin}: {e}"))?);
        }
        // Only the lexer tells a comment from the same text inside a raw string.
        let source = file.lines.join("\n");
        let marks = ["deepbug-invariant:", "deepbug-law:"];
        for (i, mark, text) in lex::annotations(file.lang, &source, &marks) {
            let at = format!("{}:{}", file.rel_path, i + 1);
            out.push(if mark == marks[0] {
                Obligation::formula(&at, text).map_err(|e| format!("{at}: {e}"))?
            } else {
                Obligation::law(&at, text)?
            });
        }
    }
    for c in &report.certificates {
        let at = format!("{}:{} {}", c.file, c.line, c.symbol);
        let law = match (c.law, c.status) {
            (ProofLaw::InjectivityViolation, FormalStatus::Proven) => "collision",
            (ProofLaw::PathContainmentEscape, FormalStatus::Proven) => "path-prefix",
            (ProofLaw::ComparatorAxiomViolation, FormalStatus::Proven)
                if c.rme_verification.contains("NaN") =>
            {
                "nan-order"
            }
            (ProofLaw::IdempotenceViolation, FormalStatus::Proven) => "overwrite",
            (ProofLaw::IdempotenceViolation, FormalStatus::Discharged) => "idempotence",
            // G3-S10b: Never silently drop any other `Proven` defect certificate!
            (_, FormalStatus::Proven) => "domain-emptiness",
            (ProofLaw::DomainEmptiness, FormalStatus::Discharged)
                if c.discharge_reason.starts_with("Constructor invariant") =>
            {
                let mut values = c
                    .discharge_reason
                    .split(" >= ")
                    .skip(1)
                    .filter_map(|s| s.trim().trim_end_matches('`').parse::<u64>().ok());
                if let (Some(k), Some(n)) = (values.next(), values.next()) {
                    out.push(Obligation::formula(
                        &at,
                        &format!("max(w,{k})-{n}+{n} = max(w,{k})"),
                    )?);
                }
                continue;
            }
            _ => continue,
        };
        out.push(Obligation::law(&at, law)?);
    }
    Ok(out)
}

pub fn synthesize(path: &Path) -> Result<Vec<Obligation>, String> {
    let mut files = Vec::new();
    let mut coverage = Coverage::SingleFile;
    if path.is_dir() {
        slicer::collect_all_sources_pub(path, &mut files);
        coverage = Coverage::Repository;
    } else {
        if path.extension().is_some_and(|e| e == "json") {
            let raw = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
            return parse_spec(&raw);
        }
        // The same view of the file as `deepbug prove FILE`: inline tests are not production code.
        files.push(slicer::read_source_file(path)?);
    }
    let report = proof::analyze(&files, coverage);
    from_sources(&files, &report)
}

pub const ALLOWED_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];
const DEFAULT_MAX_HEARTBEATS: u32 = 200_000;

/// Extract top-level `theorem <name>` declarations outside Lean comments and strings.
fn extract_declared_theorems(body: &str) -> Vec<String> {
    let bytes = body.as_bytes();
    let mut masked = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_str = false;
    while i < bytes.len() {
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                masked.extend_from_slice(b"  ");
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                masked.extend_from_slice(b"  ");
                i += 2;
            } else {
                masked.push(if bytes[i] == b'\n' { b'\n' } else { b' ' });
                i += 1;
            }
        } else if in_str {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                masked.extend_from_slice(b"  ");
                i += 2;
            } else if bytes[i] == b'"' {
                in_str = false;
                masked.push(b' ');
                i += 1;
            } else {
                masked.push(if bytes[i] == b'\n' { b'\n' } else { b' ' });
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                masked.push(b' ');
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            masked.extend_from_slice(b"  ");
            i += 2;
        } else if bytes[i] == b'"' {
            in_str = true;
            masked.push(b' ');
            i += 1;
        } else {
            masked.push(bytes[i]);
            i += 1;
        }
    }
    let clean = String::from_utf8_lossy(&masked);
    let mut out = Vec::new();
    for line in clean.lines() {
        let mut rest = line.trim_start();
        // Strip leading modifiers if any
        loop {
            if let Some(r) = rest
                .strip_prefix("private ")
                .or_else(|| rest.strip_prefix("protected "))
                .or_else(|| rest.strip_prefix("noncomputable "))
            {
                rest = r.trim_start();
            } else if rest.starts_with("@[")
                && let Some(end) = rest.find(']')
            {
                rest = rest[end + 1..].trim_start();
            } else {
                break;
            }
        }
        if let Some(after) = rest
            .strip_prefix("theorem ")
            .or_else(|| rest.strip_prefix("theorem\t"))
        {
            let name: String = after
                .trim_start()
                .chars()
                .take_while(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '\''))
                .collect();
            if !name.is_empty() && !out.contains(&name) {
                out.push(name);
            }
        }
    }
    out
}

fn emit_with_theorems(obligations: &[Obligation]) -> Result<(String, Vec<String>), String> {
    let mut text = format!(
        "-- Generated by deepbug. Lean 4.35.0, implicit Init only.\nset_option autoImplicit false\nset_option maxHeartbeats {DEFAULT_MAX_HEARTBEATS}\n"
    );
    let mut seen = BTreeSet::new();
    let mut unique_count = 0usize;
    let mut expected_theorems = Vec::new();
    for (i, o) in obligations.iter().enumerate() {
        if !seen.insert(o.body.as_str()) {
            continue;
        }
        unique_count += 1;
        if unique_count > MAX_OBLIGATIONS {
            return Err("too many obligations (maximum 256)".into());
        }
        let thms = extract_declared_theorems(&o.body);
        text.push_str(&format!(
            "\nnamespace DeepBug{i}\n{}\nend DeepBug{i}\n",
            o.body
        ));
        for thm in thms {
            let qualified = format!("DeepBug{i}.{thm}");
            text.push_str(&format!("#print axioms {qualified}\n"));
            expected_theorems.push(qualified);
        }
    }
    Ok((text, expected_theorems))
}

pub fn emit(obligations: &[Obligation]) -> Result<String, String> {
    emit_with_theorems(obligations).map(|(src, _)| src)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelState {
    Proven,
    Failed,
    AxiomViolation,
    TimedOut,
    Unavailable,
    NoObligations,
    VersionMismatch,
}
impl KernelState {
    pub fn name(self) -> &'static str {
        match self {
            Self::Proven => "KERNEL_PROVEN",
            Self::Failed => "KERNEL_FAILED",
            Self::AxiomViolation => "AXIOM_VIOLATION",
            Self::TimedOut => "TIMEOUT",
            Self::Unavailable => "LEAN_UNAVAILABLE",
            Self::NoObligations => "NO_OBLIGATIONS",
            Self::VersionMismatch => "VERSION_MISMATCH",
        }
    }
}

#[derive(Debug)]
pub struct Report {
    pub state: KernelState,
    pub exit_code: Option<i32>,
    pub stdout: String,
    pub stderr: String,
    pub version: String,
    pub executable: Option<PathBuf>,
    pub source: String,
    pub obligations: Vec<Obligation>,
    pub axioms: Vec<String>,
}

impl Report {
    pub fn verified(&self) -> bool {
        self.state == KernelState::Proven
            && self.exit_code == Some(0)
            && !self.obligations.is_empty()
    }
    pub fn gate_passed(&self) -> bool {
        self.verified()
            && self
                .obligations
                .iter()
                .all(|o| o.conclusion == FormalStatus::Discharged)
    }
    pub fn formal_status(&self, o: &Obligation) -> FormalStatus {
        if self.verified() {
            o.conclusion
        } else {
            FormalStatus::Neutral
        }
    }
    pub fn json(&self) -> String {
        let rows=self.obligations.iter().map(|o|format!(
            r#"{{"origin":{},"claim":{},"formal_status":{},"scope":"mathematical model","theorem":{}}}"#,
            quote(&o.origin),quote(&o.claim),quote(self.formal_status(o).as_str()),quote(&o.body)
        )).collect::<Vec<_>>().join(",");
        let axioms_json = self
            .axioms
            .iter()
            .map(|a| quote(a))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            r#"{{"kernel_status":{},"exit_code":{},"lean":{},"version":{},"sha256":{},"gate_passed":{},"axioms":[{}],"stdout":{},"stderr":{},"certificates":[{}]}}"#,
            quote(self.state.name()),
            self.exit_code.map_or("null".into(), |c| c.to_string()),
            self.executable
                .as_ref()
                .map_or("null".into(), |p| quote(&p.to_string_lossy())),
            quote(&self.version),
            quote(&sha256_hex(self.source.as_bytes())),
            self.gate_passed(),
            axioms_json,
            quote(&self.stdout),
            quote(&self.stderr),
            rows
        )
    }
    pub fn markdown(&self) -> String {
        let mut out = format!(
            "# {} (exit {:?})\n\n{}\n\nSHA-256 `{}`\n\nMathematical model obligations\n\n",
            self.state.name(),
            self.exit_code,
            self.version,
            sha256_hex(self.source.as_bytes())
        );
        for o in &self.obligations {
            out.push_str(&format!(
                "- **{}** `{}` at `{}`\n",
                self.formal_status(o).as_str(),
                o.claim,
                o.origin
            ));
        }
        out.push_str(&format!(
            "\n```lean\n{}```\n\n```text\n{}{}\n```",
            self.source, self.stdout, self.stderr
        ));
        out
    }
}

fn elan_fallbacks(name: &str) -> Vec<PathBuf> {
    let mut out = Vec::new();
    if let Some(eh) = env::var_os("ELAN_HOME").filter(|v| !v.is_empty()) {
        out.push(PathBuf::from(eh).join("bin").join(name));
    }
    for var in ["HOME", "USERPROFILE"] {
        if let Some(home) = env::var_os(var).filter(|v| !v.is_empty()) {
            out.push(PathBuf::from(home).join(".elan").join("bin").join(name));
        }
    }
    out
}

fn find_lean() -> Option<PathBuf> {
    let name = if cfg!(windows) { "lean.exe" } else { "lean" };
    let paths = env::var_os("PATH").unwrap_or_default();
    env::split_paths(&paths)
        .filter(|p| p.is_absolute())
        .map(|p| p.join(name))
        .chain(elan_fallbacks(name))
        .find(|p| p.is_absolute() && p.is_file())
}

pub fn verify(obligations: Vec<Obligation>, timeout: Duration) -> Result<Report, String> {
    run_kernel(obligations, find_lean(), timeout)
}

/// One batch, one process exit. A failed batch certifies no subgoal. The
/// generated file can be saved and independently replayed by the caller.
fn run_kernel(
    obligations: Vec<Obligation>,
    exe: Option<PathBuf>,
    timeout: Duration,
) -> Result<Report, String> {
    let start = Instant::now();
    let (source, expected_theorems) = emit_with_theorems(&obligations)?;
    let mut r = Report {
        state: KernelState::Unavailable,
        exit_code: None,
        stdout: String::new(),
        stderr: String::new(),
        executable: exe,
        version: String::new(),
        source,
        obligations,
        axioms: Vec::new(),
    };
    if r.obligations.is_empty() {
        r.state = KernelState::NoObligations;
        return Ok(r);
    }
    let Some(exe) = &r.executable else {
        return Ok(r);
    };
    let tmp = Scratch::new()?;
    fs::write(tmp.path().join("Obligations.lean"), &r.source).map_err(|e| e.to_string())?;
    let run = |arg: &str| {
        let mut cmd = Command::new(exe);
        if arg.ends_with(".lean") {
            cmd.arg("-j1")
                .arg(format!("-DmaxHeartbeats={DEFAULT_MAX_HEARTBEATS}"));
        }
        cmd.arg(arg)
            .env_remove("LEAN_PATH")
            .env_remove("LEAN_SRC_PATH");
        execution::run(
            &mut cmd,
            tmp.path(),
            b"",
            timeout.saturating_sub(start.elapsed()),
        )
    };
    let version = run("--version")?;
    r.version = version.stdout.trim().to_owned();
    if !version.success() || !r.version.starts_with("Lean (version 4.35.0,") {
        r.state = if version.timed_out {
            KernelState::TimedOut
        } else {
            KernelState::VersionMismatch
        };
        r.stderr = version.stderr;
        return Ok(r);
    }
    let output = run("Obligations.lean")?;
    let ok = output.success();
    let (observed, disallowed) =
        audit_axioms_output(&output.stdout, &output.stderr, &expected_theorems, true);
    r.axioms = observed;
    r.state = if output.timed_out {
        KernelState::TimedOut
    } else if !ok {
        KernelState::Failed
    } else if !disallowed.is_empty() {
        KernelState::AxiomViolation
    } else {
        KernelState::Proven
    };
    r.exit_code = output.code;
    r.stdout = output.stdout;
    r.stderr = output.stderr;
    if ok && !disallowed.is_empty() {
        if !r.stderr.is_empty() {
            r.stderr.push('\n');
        }
        r.stderr.push_str(&format!(
            "error: disallowed Lean axioms or missing axiom audit: [{}]",
            disallowed.join(", ")
        ));
    }
    Ok(r)
}

#[derive(Debug, Clone)]
#[allow(dead_code)]
pub(crate) struct LeanUnitReport {
    pub state: KernelState,
    pub exit_code: Option<i32>,
    pub stdout: String,
    pub stderr: String,
    pub version: String,
    pub executable: Option<PathBuf>,
    pub axioms: Vec<String>,
    pub disallowed_axioms: Vec<String>,
    pub wall_ms: u64,
}

#[allow(dead_code)]
impl LeanUnitReport {
    pub(crate) fn is_proven(&self) -> bool {
        self.state == KernelState::Proven
            && self.exit_code == Some(0)
            && self.disallowed_axioms.is_empty()
    }
}

/// Run Lean 4.35.0 (`-j1 -DmaxHeartbeats=200000`) on an arbitrary Lean unit,
/// appending `#print axioms <thm>` at EOF so lines `1..=N` never shift.
#[allow(dead_code)]
pub(crate) fn verify_lean_unit(
    source: &str,
    required_theorems: &[String],
    forbid_any_sorry: bool,
    timeout: Duration,
) -> Result<LeanUnitReport, String> {
    let start = Instant::now();
    let exe = find_lean();
    let mut r = LeanUnitReport {
        state: KernelState::Unavailable,
        exit_code: None,
        stdout: String::new(),
        stderr: String::new(),
        version: String::new(),
        executable: exe.clone(),
        axioms: Vec::new(),
        disallowed_axioms: Vec::new(),
        wall_ms: 0,
    };
    if required_theorems.is_empty() {
        r.state = KernelState::NoObligations;
        return Ok(r);
    }
    let Some(exe) = exe else {
        return Ok(r);
    };
    let mut unit_src = source.to_string();
    if !unit_src.ends_with('\n') {
        unit_src.push('\n');
    }
    for thm in required_theorems {
        unit_src.push_str(&format!("#print axioms {thm}\n"));
    }
    let tmp = Scratch::new()?;
    fs::write(tmp.path().join("Unit.lean"), &unit_src).map_err(|e| e.to_string())?;
    let run = |arg: &str| {
        let mut cmd = Command::new(&exe);
        if arg.ends_with(".lean") {
            cmd.arg("-j1")
                .arg(format!("-DmaxHeartbeats={DEFAULT_MAX_HEARTBEATS}"));
        }
        cmd.arg(arg)
            .env_remove("LEAN_PATH")
            .env_remove("LEAN_SRC_PATH");
        execution::run(
            &mut cmd,
            tmp.path(),
            b"",
            timeout.saturating_sub(start.elapsed()),
        )
    };
    let version = run("--version")?;
    r.version = version.stdout.trim().to_owned();
    if !version.success() || !r.version.starts_with("Lean (version 4.35.0,") {
        r.state = if version.timed_out {
            KernelState::TimedOut
        } else {
            KernelState::VersionMismatch
        };
        r.stderr = version.stderr;
        r.wall_ms = start.elapsed().as_millis() as u64;
        return Ok(r);
    }
    let output = run("Unit.lean")?;
    let (observed, disallowed) = audit_axioms_output(
        &output.stdout,
        &output.stderr,
        required_theorems,
        forbid_any_sorry,
    );
    r.axioms = observed;
    r.disallowed_axioms = disallowed;
    r.state = if output.timed_out {
        KernelState::TimedOut
    } else if !output.success() {
        KernelState::Failed
    } else if !r.disallowed_axioms.is_empty() {
        KernelState::AxiomViolation
    } else {
        KernelState::Proven
    };
    r.exit_code = output.code;
    r.stdout = output.stdout;
    r.stderr = output.stderr;
    r.wall_ms = start.elapsed().as_millis() as u64;
    Ok(r)
}

/// Fail-closed axiom auditor: verifies every `required_theorems` entry appears
/// **exactly once** in `#print axioms` output and every axiom is in `ALLOWED_AXIOMS`.
pub(crate) fn audit_axioms_output(
    stdout: &str,
    stderr: &str,
    required_theorems: &[String],
    forbid_any_sorry: bool,
) -> (Vec<String>, Vec<String>) {
    let mut observed = BTreeSet::new();
    let mut disallowed = BTreeSet::new();
    let mut counts: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();

    let lines: Vec<&str> = stdout.lines().collect();
    let mut idx = 0usize;
    while idx < lines.len() {
        let line = lines[idx].trim();
        if let Some(after_q) = line.strip_prefix('\'')
            && let Some((decl, rest)) = after_q.split_once('\'')
        {
            let rest_t = rest.trim_start();
            if rest_t.starts_with("does not depend on any axioms") {
                *counts.entry(decl.to_string()).or_insert(0) += 1;
            } else if let Some((_, after_bracket)) = rest_t.split_once("depends on axioms: [") {
                *counts.entry(decl.to_string()).or_insert(0) += 1;
                let mut buf = after_bracket.to_string();
                while !buf.contains(']') && idx + 1 < lines.len() {
                    idx += 1;
                    buf.push(' ');
                    buf.push_str(lines[idx].trim());
                }
                let inside = buf.split(']').next().unwrap_or(&buf);
                for ax in inside.split(',') {
                    let name = ax.trim();
                    if !name.is_empty() {
                        observed.insert(name.to_string());
                        if !ALLOWED_AXIOMS.contains(&name) {
                            disallowed.insert(name.to_string());
                        }
                    }
                }
            }
        }
        idx += 1;
    }

    for req in required_theorems {
        match counts.get(req).copied().unwrap_or(0) {
            0 => {
                disallowed.insert(format!("missing_axiom_check:{req}"));
            }
            1 => {}
            _ => {
                disallowed.insert(format!("duplicate_axiom_check:{req}"));
            }
        }
    }

    if forbid_any_sorry
        && (stdout.contains("declaration uses 'sorry'")
            || stderr.contains("declaration uses 'sorry'"))
    {
        observed.insert("sorryAx".to_string());
        disallowed.insert("sorryAx".to_string());
    }

    (
        observed.into_iter().collect(),
        disallowed.into_iter().collect(),
    )
}

pub fn cli(args: &[String]) -> Result<(String, bool), String> {
    let mut args = args.iter();
    let mut input: Option<&String> = None;
    let mut json = false;
    let mut save: Option<&String> = None;
    let mut timeout = 300_000u64;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "-h" | "--help" => {
                return Ok((
                    "Usage: deepbug lean-verify <DIR|FILE|SPEC.json|JSON> [--json] [--emit PATH] [--timeout-ms 1..3600000]\n".into(),
                    true,
                ));
            }
            "--json" => json = true,
            "--emit" => {
                let p = args.next().ok_or("expected --emit path")?;
                if p.starts_with("--") || p.is_empty() {
                    return Err(format!("invalid --emit path {p}"));
                }
                save = Some(p);
            }
            "--timeout-ms" => {
                timeout = args
                    .next()
                    .ok_or("expected timeout")?
                    .parse()
                    .map_err(|_| "invalid timeout")?;
                if !(1..=3_600_000).contains(&timeout) {
                    return Err("timeout-ms must be in 1..=3600000".into());
                }
            }
            flag if flag.starts_with('-') => return Err(format!("unknown flag {flag}")),
            _ if input.is_none() => input = Some(arg),
            extra => return Err(format!("unexpected argument {extra}")),
        }
    }
    let input = input.ok_or("lean-verify needs a repository, source, or spec")?;
    let obligations = if input.trim_start().starts_with(['{', '[']) {
        parse_spec(input)?
    } else {
        synthesize(Path::new(input))?
    };
    if let Some(path) = save {
        use std::io::Write;
        let source = emit(&obligations)?;
        fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(path)
            .and_then(|mut f| f.write_all(source.as_bytes()))
            .map_err(|e| format!("emit {path}: {e}"))?;
    }
    let r = verify(obligations, Duration::from_millis(timeout))?;
    // G3-S12: Fail exit status when a proven defect blocks `gate_passed()` (never return exit 0 on `gate_passed: false`).
    let ok = r.gate_passed() || r.state == KernelState::NoObligations;
    Ok((if json { r.json() } else { r.markdown() }, ok))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_binary_and_empty_batches_never_prove() {
        for obs in [vec![], parse_spec(r#"{"invariant":"1 = 1"}"#).unwrap()] {
            let r = run_kernel(obs, None, Duration::from_millis(100)).unwrap();
            assert!(!r.verified() && !r.gate_passed());
            assert_eq!(r.exit_code, None);
            assert!(!r.json().contains("KERNEL_PROVEN"));
            spec::parse(&r.json()).unwrap();
        }
        for bad in [
            r#"{"invariant":"1 = 2","proof":"sorry"}"#,
            r#"{"law":"xyz"}"#,
            "[]",
        ] {
            assert!(parse_spec(bad).is_err());
        }
    }

    #[test]
    fn source_witness_and_guard_have_different_conclusions() {
        let dir = Scratch::new().unwrap();
        let path = dir.path().join("소스 test.rs");
        fs::write(&path,"// deepbug-invariant: max(n,3) >= 3\npub fn key(a:&str,b:&str)->String {format!(\"{a}:{b}\")}").unwrap();
        let obs = synthesize(&path).unwrap();
        assert!(obs.iter().any(|o| o.conclusion == FormalStatus::Proven));
        assert!(obs.iter().any(|o| o.conclusion == FormalStatus::Discharged));
        let s = emit(&obs).unwrap();
        assert!(s.contains("delimiter_concat_non_injective") && !s.contains("소스"));
    }

    #[test]
    fn pass11_only_comments_are_annotations() {
        let claims = |lang: &'static str, source: &str| {
            let file = SourceFile {
                rel_path: "m".into(),
                lang,
                lines: source.lines().map(str::to_owned).collect(),
            };
            let report = proof::analyze(std::slice::from_ref(&file), Coverage::SingleFile);
            let found = from_sources(&[file], &report).unwrap();
            found.into_iter().map(|o| o.claim).collect::<Vec<_>>()
        };
        for (lang, source) in [
            (
                "rust",
                "const A: &str = r#\"\n// deepbug-invariant: 1 = 2\n// deepbug-law: collision\n\"#;\n",
            ),
            (
                "rust",
                "const A: &str = \"\n// deepbug-ensures: result <= x\n\";\n",
            ),
            ("rust", "/*\n// deepbug-invariant: 1 = 2\n*/\n"),
            ("python", "A = '''\n# deepbug-law: collision\n'''\n"),
            ("typescript", "const a = `\n// deepbug-law: collision\n`;\n"),
            (
                "go",
                "package p\nconst A = `\n// deepbug-law: collision\n`\n",
            ),
        ] {
            assert_eq!(claims(lang, source), Vec::<String>::new(), "{source}");
        }
        assert_eq!(
            claims(
                "rust",
                "// deepbug-invariant: 2 = 2\n  //deepbug-law: bounds\n"
            ),
            ["2 = 2", "bounds"]
        );
        assert_eq!(claims("python", "# deepbug-law: bounds\n"), ["bounds"]);
    }

    #[test]
    fn pass11_a_single_file_loses_its_inline_tests_like_in_prove() {
        let dir = Scratch::new().unwrap();
        let path = dir.path().join("m.rs");
        let tests = "#[cfg(test)]\nmod tests {\n    // deepbug-invariant: 1 = 2\n    pub fn key(a: &str, b: &str) -> String { format!(\"{a}:{b}\") }\n}\n";
        fs::write(
            &path,
            format!("// deepbug-invariant: 2 = 2\npub fn id(x: u8) -> u8 {{ x }}\n{tests}"),
        )
        .unwrap();
        let claims: Vec<String> = synthesize(&path)
            .unwrap()
            .into_iter()
            .map(|o| o.claim)
            .collect();
        assert!(claims.contains(&"2 = 2".to_string()), "{claims:?}");
        assert!(
            !claims.iter().any(|c| c == "1 = 2" || c == "collision"),
            "{claims:?}"
        );
        let text = dir.path().join("m.txt");
        fs::write(&text, "x").unwrap();
        assert!(synthesize(&text).is_err());
    }

    #[test]
    fn real_kernel_accepts_models_and_rejects_false_invariant() {
        let exe = find_lean();
        let mut obs =
            parse_spec(r#"["a >= b -> (a-b)+b = a","max(x,4) - 4 + 4 = max(x,4)","2+2=4"]"#)
                .unwrap();
        for law in [
            "collision",
            "length-prefix",
            "bounds",
            "path-prefix",
            "nan-order",
            "idempotence",
            "overwrite",
            "lift",
            "pass-at-two",
        ] {
            obs.push(Obligation::law("model", law).unwrap());
        }
        let pass = run_kernel(obs, exe.clone(), Duration::from_secs(600)).unwrap();
        let fail = run_kernel(
            parse_spec(r#"{"invariant":"1 + 1 = 3"}"#).unwrap(),
            exe.clone(),
            Duration::from_secs(600),
        )
        .unwrap();
        if exe.is_none() {
            assert_eq!(
                (pass.state, fail.state),
                (KernelState::Unavailable, KernelState::Unavailable)
            );
            assert!(!pass.verified() && !fail.verified());
            return;
        }
        println!(
            "lean={exe:?} {} pass={:?} false={:?}\n{}{}",
            pass.version, pass.exit_code, fail.exit_code, fail.stdout, fail.stderr
        );
        assert!(pass.verified(), "{}", pass.markdown());
        assert!(
            !pass.gate_passed(),
            "a proved counterexample must block the fix"
        );
        assert!(pass.json().contains("DISCHARGED") && pass.json().contains("PROVEN"));
        assert_eq!(fail.state, KernelState::Failed, "{}", fail.markdown());
        assert!(fail.exit_code.is_some_and(|c| c != 0));
        assert!(format!("{}{}", fail.stdout, fail.stderr).contains("error"));
        assert_eq!(
            fail.formal_status(&fail.obligations[0]),
            FormalStatus::Neutral
        );
    }

    #[test]
    fn neon_v5_lean_bridge_cli_and_constructor_invariant_regressions() {
        let rep = RepoProofReport {
            files_analyzed: 1,
            proven_count: 0,
            discharged_count: 1,
            certificates: vec![proof::ProofCertificate {
                law: ProofLaw::DomainEmptiness,
                status: FormalStatus::Discharged,
                file: "src/box.rs".into(),
                line: 10,
                symbol: "shrink".into(),
                summary: "L5-unsigned-underflow".into(),
                rme_verification: "BOUNDED".into(),
                discharge_reason: "Constructor invariant guarantees `self.len >= 4 >= 2`".into(),
            }],
        };
        let obs = from_sources(&[], &rep).unwrap();
        assert_eq!(
            obs.len(),
            1,
            "trailing backtick must not drop constructor invariant"
        );
        assert!(obs[0].claim.contains("max(w,4)-2+2 = max(w,4)"));

        let (_, ok_help) = cli(&["--help".into()]).unwrap();
        assert!(ok_help);
        assert!(cli(&["spec.json".into(), "--emit".into(), "--json".into()]).is_err());
        assert!(cli(&["spec.json".into(), "--timeout-ms".into(), "0".into()]).is_err());

        let dup: Vec<Obligation> = (0..300)
            .map(|i| Obligation::law(&format!("site{i}"), "collision").unwrap())
            .collect();
        assert!(emit(&dup).is_ok());
    }
}
