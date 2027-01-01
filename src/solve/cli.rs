use super::{Backend, Case, Plan, Snapshot, backend, lean_bridge, oracle};
use crate::execution::Scratch;
use crate::provider::ProviderConfig;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const USAGE:&str="deepbug solve [repo|source] --file REL --task TEXT [--candidates 3] [--max-rounds 2]
  --dry-run | --mock FILE | --provider NAME [--base-url URL] [--model ID] [--api-key-env KEY] | --ds-fast EXE
  [--build CMD] [--check CMD] [--run CMD --cases JSON [--domain i64,float,text,path,pair,alias,state] [--oracle CMD]]
  [--lean] [--lean-spec FILE] [--timeout-ms 120000] [--out NEW_FILE] [--json]
  K is 1..8. N is the number of repair rounds after initial synthesis (0..16).
  --run reads exact UTF-8 stdin. Cases are JSON arrays of {input,expected} or
  {input,property,other} where property is equal, distinct or idempotent (no other).
  Only trusted labels, properties and --check supply ground truth.
  With no target or task, --dry-run compiles and executes a built-in Rust magnitude exercise.
  Commands run directly in temporary repository copies. Use an OS sandbox for untrusted code.";

#[derive(Default)]
struct Args {
    input: Option<PathBuf>,
    file: Option<PathBuf>,
    task: Option<String>,
    mock: Option<PathBuf>,
    cases: Option<PathBuf>,
    domain: Option<String>,
    build: Option<String>,
    check: Option<String>,
    run: Option<String>,
    reference: Option<String>,
    lean: bool,
    spec: Option<PathBuf>,
    timeout: Option<u64>,
    k: Option<usize>,
    rounds: Option<usize>,
    dry: bool,
    provider: Option<String>,
    base_url: Option<String>,
    model: Option<String>,
    key: Option<String>,
    ds: Option<PathBuf>,
    json: bool,
    out: Option<PathBuf>,
}

impl Args {
    fn parse(args: &[String]) -> Result<Self, String> {
        let mut v = Args::default();
        let mut iter = args.iter();
        while let Some(s) = iter.next() {
            let mut next = || {
                iter.next()
                    .filter(|x| !x.starts_with("--"))
                    .cloned()
                    .ok_or_else(|| format!("missing value for {s}"))
            };
            match s.as_str() {
                "--file" => v.file = Some(next()?.into()),
                "--task" => v.task = Some(next()?),
                "--candidates" => v.k = Some(next()?.parse().map_err(|_| "invalid K")?),
                "--max-rounds" => {
                    v.rounds = Some(next()?.parse().map_err(|_| "invalid round bound")?)
                }
                "--timeout-ms" => v.timeout = Some(next()?.parse().map_err(|_| "invalid timeout")?),
                "--dry-run" => v.dry = true,
                "--mock" => v.mock = Some(next()?.into()),
                "--provider" => v.provider = Some(next()?),
                "--base-url" => v.base_url = Some(next()?),
                "--model" => v.model = Some(next()?),
                "--api-key-env" => v.key = Some(next()?),
                "--ds-fast" => v.ds = Some(next()?.into()),
                "--lean" | "--lean-verify" => v.lean = true,
                "--lean-spec" => {
                    v.lean = true;
                    v.spec = Some(next()?.into());
                }
                "--cases" => v.cases = Some(next()?.into()),
                "--domain" => v.domain = Some(next()?),
                "--oracle" => v.reference = Some(next()?),
                "--run" => v.run = Some(next()?),
                "--build" => v.build = Some(next()?),
                "--test" | "--test-cmd" | "--check" => v.check = Some(next()?),
                "--json" => v.json = true,
                "--out" => v.out = Some(next()?.into()),
                arg if !arg.starts_with('-') && v.input.is_none() => {
                    v.input = Some(PathBuf::from(arg))
                }
                _ => return Err(format!("unexpected argument {s}")),
            }
        }
        Ok(v)
    }

    fn backend(&self, timeout: Duration, k: usize) -> Result<Backend, String> {
        if let Some(path) = &self.mock {
            return Backend::mock(&read(path)?);
        }
        if self.dry || self.provider.as_deref() == Some("mock") {
            return Ok(Backend::Local);
        }
        if self.ds.is_some() || self.provider.as_deref() == Some("ds-fast") {
            let bin = self
                .ds
                .clone()
                .or_else(|| {
                    std::env::var_os("DEEPBUG_SWARM_BIN")
                        .filter(|v| !v.is_empty())
                        .map(PathBuf::from)
                })
                .unwrap_or_else(|| PathBuf::from("ds-fast"));
            let bin = if bin.components().count() > 1 {
                fs::canonicalize(&bin).map_err(|e| e.to_string())?
            } else {
                bin
            };
            return Ok(Backend::DsFast {
                bin,
                model: self.model.clone().unwrap_or_else(|| "flash".to_string()),
                timeout,
            });
        }
        if self.base_url.is_none() && self.provider.is_none() {
            return Err("select --dry-run, --mock, --ds-fast or an explicit provider".into());
        }
        Ok(Backend::OpenAi(ProviderConfig::from_args(
            self.provider.as_deref().unwrap_or("custom"),
            self.base_url.as_deref(),
            self.model.as_deref(),
            self.key.as_deref(),
            Some(8192),
            Some(k),
            timeout.as_secs().max(1),
        )?))
    }

    fn plan(&self) -> Result<Plan, String> {
        let candidates = self.k.unwrap_or(3);
        let max_rounds = self.rounds.unwrap_or(2);
        let timeout = Duration::from_millis(self.timeout.unwrap_or(120000));
        if !(1..=8).contains(&candidates)
            || max_rounds > 16
            || timeout.is_zero()
            || timeout > Duration::from_secs(3600)
        {
            return Err("require K=1..8, max-rounds=0..16, timeout-ms=1..3600000".into());
        }
        let mut cases = Vec::new();
        let backend = self.backend(timeout, candidates)?;
        let mut build = self.build.clone();
        let mut run = self.run.clone();
        let demo = matches!(backend, Backend::Local)
            && self.file.is_none()
            && self.task.is_none()
            && self.input.as_ref().is_none_or(|x| x.is_dir());
        let pins = self
            .cases
            .iter()
            .chain(&self.spec)
            .chain(&self.mock)
            .cloned()
            .collect::<Vec<_>>();
        let (base, task) = if demo {
            if self.cases.is_some()
                || self.check.is_some()
                || self.domain.is_some()
                || build.is_some()
                || run.is_some()
                || self.reference.is_some()
            {
                return Err("custom commands or cases need a source target".into());
            }
            let dir = Scratch::new()?;
            fs::write(dir.path().join("main.rs"), backend::DEMO).map_err(|e| e.to_string())?;
            let file = Snapshot::load(dir.path(), "main.rs".into(), &pins)?;
            for n in [0i64, 1, -1, 42, -42, i64::MIN, i64::MAX] {
                cases.push(Case::example(&n.to_string(), &n.unsigned_abs().to_string()));
            }
            build =
                Some("rustc --edition=2024 -C overflow-checks=yes main.rs -o program.exe".into());
            run = Some("./program.exe".into());
            (file, "∀ x ∈ i64, f(x) ∈ u64 ∧ f(x) = |x|".to_owned())
        } else {
            let input = self.input.as_deref().unwrap_or_else(|| Path::new("."));
            let (root, target) = if input.is_file() {
                if self.file.is_some() {
                    return Err("source path conflicts with --file".into());
                }
                (
                    input
                        .parent()
                        .filter(|p| !p.as_os_str().is_empty())
                        .unwrap_or_else(|| Path::new(".")),
                    PathBuf::from(input.file_name().ok_or("bad source path")?),
                )
            } else {
                (
                    input,
                    self.file.clone().ok_or("provide --file or a source path")?,
                )
            };
            let snapshot = Snapshot::load(root, target, &pins)?;
            if let Some(path) = &self.cases {
                cases.extend(Case::parse(&read(path)?)?);
            }
            if let Some(domain) = &self.domain {
                cases.extend(oracle::edges(domain)?);
            }
            if (!cases.is_empty() || self.reference.is_some()) && run.is_none() {
                return Err("--cases, --domain and --oracle require --run".into());
            }
            if self.check.is_none() && run.is_none() {
                return Err("at least one executable --check or --run is required".into());
            }
            if self.check.is_none()
                && self.reference.is_none()
                && cases
                    .iter()
                    .all(|c| matches!(c.property, oracle::Property::Probe))
            {
                return Err("unlabelled probes need --oracle, a labelled case or --check".into());
            }
            (
                snapshot,
                self.task.clone().unwrap_or_else(|| {
                    "Repair the target subject to its executable contract.".into()
                }),
            )
        };
        let lean = if self.lean {
            Some(
                self.spec
                    .as_ref()
                    .map(|p| read(p).and_then(|text| lean_bridge::parse_spec(&text)))
                    .transpose()?
                    .unwrap_or_default(),
            )
        } else {
            None
        };
        Ok(Plan {
            base,
            backend,
            task,
            cases,
            build,
            check: self.check.clone(),
            run,
            reference: self.reference.clone(),
            lean,
            timeout,
            candidates,
            max_rounds,
            demo,
        })
    }
}
fn read(p: &Path) -> Result<String, String> {
    fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))
}

pub fn cli(args: &[String]) -> Result<(String, bool), String> {
    if args.is_empty() || args.iter().any(|arg| arg == "--help" || arg == "-h") {
        return Ok((USAGE.into(), true));
    }
    let args = Args::parse(args)?;
    let plan = args.plan()?;
    let solution = plan.solve()?;
    if let (Some(path), Some(i)) = (args.out, solution.winner) {
        fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .and_then(|mut f| f.write_all(solution.trials[i].source.as_bytes()))
            .map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok((
        if args.json {
            solution.json()
        } else {
            solution.markdown()
        },
        solution.winner.is_some(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn invalid_bounds_and_unlabelled_probes_fail_closed() {
        for args in [
            "--candidates 0 --dry-run",
            "--max-rounds 17 --dry-run",
            "--timeout-ms 0 --dry-run",
            "--dry-run --file x.rs --domain text --run program",
        ] {
            let a = Args::parse(
                &args
                    .split_whitespace()
                    .map(String::from)
                    .collect::<Vec<_>>(),
            )
            .unwrap();
            assert!(a.plan().is_err());
        }
    }
}
