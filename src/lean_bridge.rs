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

const MODELS: &str = include_str!("lean_bridge/models.lean");
const MAX_OBLIGATIONS: usize = 256;

#[derive(Clone, Debug)]
pub struct Obligation {
    pub origin: String,
    pub claim: String,
    conclusion: FormalStatus,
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
            "collision" | "path-prefix" | "nan-order" | "overwrite" => FormalStatus::Proven,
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
        for (i, line) in file.lines.iter().enumerate() {
            let Some(mark) = line
                .trim()
                .strip_prefix("//")
                .or_else(|| line.trim().strip_prefix('#'))
            else {
                continue;
            };
            let at = format!("{}:{}", file.rel_path, i + 1);
            if let Some(expr) = mark.trim().strip_prefix("deepbug-invariant:") {
                out.push(Obligation::formula(&at, expr.trim()).map_err(|e| format!("{at}: {e}"))?);
            }
            if let Some(law) = mark.trim().strip_prefix("deepbug-law:") {
                out.push(Obligation::law(&at, law.trim())?);
            }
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
    if path.is_dir() {
        slicer::collect_all_sources_pub(path, &mut files);
    } else {
        let raw = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        if path.extension().is_some_and(|e| e == "json") {
            return parse_spec(&raw);
        }
        let lang = slicer::detect_lang(path)
            .ok_or("expected repository, JSON or supported source file")?;
        files.push(SourceFile {
            rel_path: path.display().to_string(),
            lang,
            lines: raw.lines().map(str::to_owned).collect(),
        });
    }
    let report = proof::analyze_files(&files);
    from_sources(&files, &report)
}

pub fn emit(obligations: &[Obligation]) -> Result<String, String> {
    let mut text = String::from(
        "-- Generated by deepbug. Lean 4.35.0, implicit Init only.\nset_option autoImplicit false\n",
    );
    let mut seen = BTreeSet::new();
    let mut unique_count = 0usize;
    for (i, o) in obligations.iter().enumerate() {
        if !seen.insert(o.body.as_str()) {
            continue;
        }
        unique_count += 1;
        if unique_count > MAX_OBLIGATIONS {
            return Err("too many obligations (maximum 256)".into());
        }
        text.push_str(&format!(
            "\nnamespace DeepBug{i}\n{}\nend DeepBug{i}\n",
            o.body
        ));
    }
    Ok(text)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelState {
    Proven,
    Failed,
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
        format!(
            r#"{{"kernel_status":{},"exit_code":{},"lean":{},"version":{},"sha256":{},"gate_passed":{},"stdout":{},"stderr":{},"certificates":[{}]}}"#,
            quote(self.state.name()),
            self.exit_code.map_or("null".into(), |c| c.to_string()),
            self.executable
                .as_ref()
                .map_or("null".into(), |p| quote(&p.to_string_lossy())),
            quote(&self.version),
            quote(&sha256_hex(self.source.as_bytes())),
            self.gate_passed(),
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
    let source = emit(&obligations)?;
    let mut r = Report {
        state: KernelState::Unavailable,
        exit_code: None,
        stdout: String::new(),
        stderr: String::new(),
        executable: exe,
        version: String::new(),
        source,
        obligations,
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
            cmd.arg("-j1");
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
    r.state = if output.timed_out {
        KernelState::TimedOut
    } else if output.success() {
        KernelState::Proven
    } else {
        KernelState::Failed
    };
    r.exit_code = output.code;
    r.stdout = output.stdout;
    r.stderr = output.stderr;
    Ok(r)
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
    let ok = matches!(r.state, KernelState::Proven | KernelState::NoObligations);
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
