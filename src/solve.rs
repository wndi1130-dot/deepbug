//! S* repair over one mutable source file. Supply `--file src/lib.rs` and
//! `--check "cargo test"` or `--build ... --run ... --cases inputs.json`.
//! Each input is exact UTF-8 stdin. Stdout (including newlines) is compared
//! verbatim. `[{"input":"x","expected":"X"},{"input":"a","property":"distinct",
//! "other":"b"},{"input":"x","property":"idempotent"}]`. The trusted runner
//! defines the wire format, including any graph/alias or state protocol.
//!
//! No implicit model calls. `--dry-run` with no task exercises the Rust
//! magnitude example. `--mock FILE` replays `{"rounds":[[{"source":"...",
//! "inputs":["..."]}]]}`. An explicit provider uses the same verifier.
//! Workspaces protect the original from normal edits, not hostile code.
//! Execute untrusted programs only inside an external OS sandbox.
mod anticheat;
mod backend;
mod cli;
mod fold;
mod oracle;
#[cfg(test)]
mod tests;
mod workspace;

use std::collections::{BTreeMap, BTreeSet};
use std::time::Duration;

use crate::autopilot::{output_indicates_zero_tests, sha256_hex};
use crate::bayesian::FormalStatus;
use crate::json::escape_str as q;
use crate::lean_bridge::{self, Obligation};
use crate::slicer::{self, SourceFile};
use crate::{proof, symbolic};
use backend::{Backend, Candidate, Request, STRATEGIES};
use oracle::{Case, Observation, Property};
use workspace::Snapshot;

pub use cli::cli;

struct Plan {
    base: Snapshot,
    backend: Backend,
    task: String,
    cases: Vec<Case>,
    build: Option<String>,
    check: Option<String>,
    run: Option<String>,
    reference: Option<String>,
    lean: Option<Vec<Obligation>>,
    timeout: Duration,
    candidates: usize,
    max_rounds: usize,
    demo: bool,
}

#[derive(Default)]
struct Trial {
    round: usize,
    slot: usize,
    source: String,
    executable: Vec<Observation>,
    passed: usize,
    total: usize,
    proven: Option<usize>,
    formal_ok: bool,
    proof_hash: String,
    kernel: Option<String>,
    consensus: oracle::Consensus,
    error: Option<String>,
    integrity: bool,
}
impl Trial {
    fn fail(&mut self, reason: String) {
        if self.error.as_ref().is_none_or(|s| reason.len() < s.len()) {
            self.error = Some(reason);
        }
    }
    fn success(&self) -> bool {
        self.integrity
            && self.formal_ok
            && self.total > 0
            && self.passed == self.total
            && self.error.is_none()
            && self.consensus.unresolved.is_none()
    }
    fn witness(&self) -> Option<&str> {
        self.error
            .as_deref()
            .or(self.consensus.unresolved.as_deref())
    }
    fn json(&self) -> String {
        format!(
            r#"{{"round":{},"slot":{},"strategy":{},"sha256":{},"integrity":{},"executable_passed":{},"executable_total":{},"proven_count":{},"formal_passed":{},"proof_sha256":{},"lean":{},"distinguishing_inputs":{},"distinguishing_cases":{},"consensus":{},"accepted":{},"witness":{}}}"#,
            self.round,
            self.slot,
            q(STRATEGIES[self.slot]),
            q(&sha256_hex(self.source.as_bytes())),
            self.integrity,
            self.passed,
            self.total,
            self.proven.map_or("null".into(), |n| n.to_string()),
            self.formal_ok,
            q(&self.proof_hash),
            self.kernel.as_deref().unwrap_or("null"),
            self.consensus.distinguishes,
            crate::json::str_array(&self.consensus.inputs),
            self.consensus.agrees,
            self.success(),
            self.witness().map_or("null".into(), q)
        )
    }
}

struct Solution {
    trials: Vec<Trial>,
    winner: Option<usize>,
    contract: String,
    guard: String,
    demo: bool,
}

impl Solution {
    fn json(&self) -> String {
        let selected = self.winner.map(|i| &self.trials[i]);
        let trials = self
            .trials
            .iter()
            .map(Trial::json)
            .collect::<Vec<_>>()
            .join(",");
        format!(
            r#"{{"status":{},"demo":{},"contract":{},"guard_sha256":{},"winner":{},"source":{},"trials":[{}]}}"#,
            q(if selected.is_some() {
                "VERIFIED"
            } else {
                "NO_VERIFIED_CANDIDATE"
            }),
            self.demo,
            q(&self.contract),
            q(&self.guard),
            self.winner.map_or("null".into(), |i| i.to_string()),
            selected.map_or("null".into(), |t| q(&t.source)),
            trials
        )
    }
    fn markdown(&self) -> String {
        let mut out = format!(
            "# {}{}\n\n{}\n\nPinned SHA-256 `{}`\n\n",
            if self.winner.is_some() {
                "VERIFIED"
            } else {
                "NO_VERIFIED_CANDIDATE"
            },
            if self.demo {
                " (offline magnitude demo)"
            } else {
                ""
            },
            self.contract,
            self.guard
        );
        for t in &self.trials {
            out.push_str(&format!(
                "- round {} slot {} — {}/{} executable, formal={}, consensus={}/{} {}\n",
                t.round,
                t.slot,
                t.passed,
                t.total,
                t.formal_ok,
                t.consensus.agrees,
                t.consensus.distinguishes,
                t.witness().unwrap_or("")
            ));
        }
        if let Some(i) = self.winner {
            out.push_str(&format!("\n```\n{}\n```\n", self.trials[i].source));
        }
        out
    }
}

impl Plan {
    fn contract(&self) -> String {
        let f = SourceFile {
            lang: self.base.lang,
            rel_path: self.base.target.to_string_lossy().into_owned(),
            lines: self.base.original.lines().map(str::to_owned).collect(),
        };
        let mut text = format!(
            "Task: {}\nFile: {}\n{}",
            self.task,
            f.rel_path,
            symbolic::math_lift(&f, 1, f.lines.len())
        );
        // Only user-declared equations enter the initial contract. Generated
        // probes are evidence for the verifier, never new expected answers.
        for c in self.cases.iter().take(32) {
            let x = &c.input;
            let equation = match &c.property {
                Property::Expected(y) => format!("f({x:?}) = {y:?}"),
                Property::Equal(y) => format!("f({x:?}) = f({y:?})"),
                Property::Distinct(y) => format!("f({x:?}) ≠ f({y:?})"),
                Property::Idempotent => format!("f(f({x:?})) = f({x:?})"),
                Property::Probe => format!("{x:?} ∈ dom(f)"),
            };
            text.push_str(&format!("\n{equation}"));
        }
        text
    }

    fn synthesize(
        &self,
        round: usize,
        contract: &str,
        previous: &[Trial],
    ) -> Vec<Result<Candidate, String>> {
        std::thread::scope(|scope| {
            let handles = (0..self.candidates)
                .map(|slot| {
                    let last = previous.iter().find(|t| t.slot == slot);
                    let code = last
                        .filter(|t| !t.source.is_empty() && t.integrity)
                        .map_or(self.base.original.as_str(), |t| &t.source);
                    let feedback = last.filter(|t| t.integrity).and_then(Trial::witness);
                    scope.spawn(move || {
                        self.backend.request(Request {
                            spec: contract,
                            code,
                            slot,
                            round,
                            feedback,
                        })
                    })
                })
                .collect::<Vec<_>>();
            handles
                .into_iter()
                .map(|h| {
                    h.join()
                        .unwrap_or_else(|_| Err("provider worker terminated".into()))
                })
                .collect()
        })
    }

    fn tests(
        &self,
        proposals: &[Result<Candidate, String>],
        archive: &mut BTreeSet<String>,
    ) -> Result<Vec<Case>, String> {
        let mut all = self.cases.clone();
        let user_inputs: BTreeSet<String> = self.cases.iter().map(|c| c.input.clone()).collect();
        if self.run.is_some() {
            for draft in proposals.iter().flatten() {
                for inp in &draft.inputs {
                    if all.len() + archive.len() >= 384 {
                        break;
                    }
                    archive.insert(inp.clone());
                }
            }
            for s in archive.iter() {
                if all.len() >= 384 {
                    break;
                }
                all.push(Case::probe(s));
            }
        }
        let labelled: BTreeSet<_> = all
            .iter()
            .filter(|c| c.property != Property::Probe)
            .map(|c| c.input.clone())
            .collect();
        all.retain(|c| c.property != Property::Probe || !labelled.contains(&c.input));
        all.sort_by(|a, b| a.input.len().cmp(&b.input.len()).then(a.cmp(b)));
        all.dedup();
        if all.len() > 384 {
            all.truncate(384);
        }
        if let Some(command) = &self.reference {
            let w = self.base.instantiate(&self.base.original)?;
            let mut filtered = Vec::with_capacity(all.len());
            for mut case in all {
                if case.property == Property::Probe {
                    match oracle::execute(&w, command, &case.input, self.timeout) {
                        Ok(expected) => {
                            case.property = Property::Expected(expected);
                            filtered.push(case);
                        }
                        Err(e) if user_inputs.contains(&case.input) => {
                            return Err(format!("reference oracle: {e}"));
                        }
                        Err(_) => {
                            // Drop out-of-domain candidate-proposed probes rejected by reference oracle
                            archive.remove(&case.input);
                        }
                    }
                } else {
                    filtered.push(case);
                }
            }
            all = filtered;
        }
        Ok(all)
    }

    fn evaluate(&self, t: &mut Trial, cases: &[Case]) -> Result<(), String> {
        self.base.check_edit(&t.source)?;
        let w = self.base.instantiate(&t.source)?;
        t.total = usize::from(self.check.is_some())
            + cases
                .iter()
                .filter(|c| c.property != Property::Probe)
                .count();
        let mut files = Vec::new();
        slicer::collect_all_sources_pub(&w.root, &mut files);
        let rel = self.base.target.to_string_lossy().replace('\\', "/");
        if !files.iter().any(|f| f.rel_path == rel) {
            files.push(slicer::SourceFile {
                rel_path: rel.clone(),
                lang: self.base.lang,
                lines: t.source.lines().map(str::to_owned).collect(),
            });
        }
        let report = proof::analyze_files(&files);
        t.proven = Some(report.proven_count);
        t.proof_hash = sha256_hex(proof::report_to_json(&report).as_bytes());
        t.formal_ok = report.proven_count == 0;
        if let Some(cert) = report
            .certificates
            .iter()
            .filter(|c| c.status == FormalStatus::Proven)
            .min_by_key(|c| c.rme_verification.len())
        {
            t.fail(format!(
                "{}:{} {} {}",
                cert.file,
                cert.line,
                cert.law.as_str(),
                cert.rme_verification
            ));
        }
        if let Some(extra) = &self.lean {
            let mut goals = lean_bridge::from_sources(&files, &report)?;
            goals.extend_from_slice(extra);
            let kernel = lean_bridge::verify(goals, self.timeout)?;
            t.formal_ok &= kernel.gate_passed();
            if !kernel.gate_passed() {
                let message = format!("{}{}", kernel.stdout, kernel.stderr);
                t.fail(if message.trim().is_empty() {
                    kernel.state.name().to_string()
                } else {
                    message.split("\n\n").next().unwrap_or(&message).into()
                });
            }
            t.kernel = Some(kernel.json());
        }
        if let Some(build) = &self.build {
            let out = w.run(build, "", self.timeout)?;
            if !out.success() {
                t.integrity = true;
                t.fail(oracle::diagnostic(&out));
                return Ok(());
            }
        }
        if let Some(check) = &self.check {
            let out = w.run(check, "", self.timeout)?;
            if !out.success() {
                t.fail(oracle::diagnostic(&out));
            } else if output_indicates_zero_tests(&format!("{}\n{}", out.stdout, out.stderr)) {
                t.fail("zero executed tests".into());
            } else {
                t.passed += 1;
            }
        }
        if let Some(command) = &self.run {
            let user_inputs: BTreeSet<&str> = self.cases.iter().map(|c| c.input.as_str()).collect();
            for case in cases {
                let obs = oracle::observe(&w, command, case, self.timeout);
                if let Some(e) = &obs.error {
                    if case.property != Property::Probe || user_inputs.contains(case.input.as_str())
                    {
                        t.fail(e.clone());
                    }
                } else if case.property != Property::Probe {
                    t.passed += 1;
                }
                t.executable.push(obs);
            }
        }
        w.integrity()?;
        t.integrity = true;
        if t.total == 0 {
            t.fail("no trusted executable oracle".into());
        }
        Ok(())
    }

    fn solve(&self) -> Result<Solution, String> {
        let mut solution = Solution {
            trials: Vec::new(),
            winner: None,
            contract: self.contract(),
            guard: self.base.digest.clone(),
            demo: self.demo,
        };
        let mut previous = 0;
        let mut seen = BTreeSet::new();
        let mut archive = BTreeSet::new();
        for round in 0..=self.max_rounds {
            self.base.check_inputs()?;
            let proposals =
                self.synthesize(round, &solution.contract, &solution.trials[previous..]);
            let cases = self.tests(&proposals, &mut archive)?;
            previous = solution.trials.len();
            let mut shapes = BTreeMap::new();
            let mut fresh = false;
            for (slot, proposal) in proposals.into_iter().enumerate() {
                let mut t = Trial {
                    slot,
                    round,
                    ..Trial::default()
                };
                match proposal {
                    Err(e) => t.fail(e),
                    Ok(candidate) => {
                        t.source = candidate.source;
                        let shape = symbolic::shape(self.base.lang, &t.source);
                        if let Some(i) = shapes.get(&shape) {
                            t.fail(format!("duplicate structure of slot {i}"));
                        } else {
                            shapes.insert(shape.clone(), slot);
                            fresh |= seen.insert(shape);
                            if let Err(e) = self.evaluate(&mut t, &cases) {
                                t.fail(e);
                            }
                        }
                    }
                }
                solution.trials.push(t);
            }
            let trials = &mut solution.trials[previous..];
            let rows = trials
                .iter()
                .map(|t| {
                    if t.integrity
                        && t.formal_ok
                        && t.total > 0
                        && t.passed == t.total
                        && t.error.is_none()
                    {
                        t.executable.as_slice()
                    } else {
                        &[]
                    }
                })
                .collect::<Vec<_>>();
            let consensus = oracle::compare(&cases, &rows);
            for (t, stats) in trials.iter_mut().zip(consensus) {
                t.consensus = stats;
                t.executable.clear();
            }
            self.base.check_inputs()?;
            // Strict gates first, then distinguishing agreement, stable slot
            // order for a tie. No model confidence path exists.
            if let Some(best) = trials
                .iter()
                .filter(|t| t.success())
                .max_by_key(|t| (t.consensus.agrees, std::cmp::Reverse(t.slot)))
            {
                solution.winner = Some(previous + best.slot);
                break;
            }
            if !fresh {
                break;
            }
        }
        Ok(solution)
    }
}
