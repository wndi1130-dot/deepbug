//! Stage 3: Automated 8-Gate Adversarial Falsifier (`deepbug falsify`, v3.0).
//!
//! Takes ranked candidates from `consensus.json` (or raw swarm `.jsonl` outputs), executes:
//! 1. Deterministic 0-token pre-gates:
//!    - `G0-PathExists`: strict `canon_root` containment & file existence (kills hallucinated paths)
//!    - `G2-CallerReachability` + `G7-BlameHistory` via Alibi D4 comment-stripped packet
//!    - `G-Variant`: optional sibling-module safeguard signal
//! 2. Optional automated cross-family LLM falsification (`1 NO = KILL`):
//!    - Native OpenAI-compatible `ProviderConfig` (`ollama`, `deepseek`, `glm`, `openrouter`, ...)
//!    - Or `--ds-fast` runner (`ds-fast.exe`)
//!    - Or `--deterministic-only` offline pre-gate mode
//! 3. Appends every verdict to `decision_trail.tsv` and emits `falsified.json`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use crate::autopilot::DecisionTrail;
use crate::bayesian::{
    self, CorrelationMatrix, DetectorSignal, EvoiAction, EvoiPolicy, FormalStatus,
};
use crate::hunt::{self, ConsensusCandidate};
use crate::proof;
use crate::provider::{self, ProviderConfig};
use crate::{json, pipeline, variant};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FalsifyVerdict {
    ConfirmedBug,
    KilledFp,
    NeedsManualReview,
}

impl FalsifyVerdict {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::ConfirmedBug => "CONFIRMED_BUG",
            Self::KilledFp => "KILLED_FP",
            Self::NeedsManualReview => "NEEDS_REVIEW",
        }
    }
}

#[derive(Debug, Clone)]
pub struct FalsifyEntry {
    pub file: String,
    pub line: usize,
    pub symbol: String,
    pub votes: u32,
    pub max_conf: u32,
    pub shard: String,
    pub summary: String,
    pub verdict: FalsifyVerdict,
    pub failed_gate: String,
    pub confidence: u32,
    pub reason: String,
    pub caller_count: usize,
    pub variant_note: String,
    pub formal_status: String,
    pub posterior_prob: f64,
    pub epistemic_entropy_bits: f64,
    pub evoi_action: String,
    pub latency_ms: u64,
}

#[derive(Debug, Clone)]
pub struct FalsifyReport {
    pub verifier_label: String,
    pub candidates_in: usize,
    pub confirmed: usize,
    pub killed_fp: usize,
    pub needs_review: usize,
    pub kills_by_gate: BTreeMap<String, usize>,
    pub entries: Vec<FalsifyEntry>,
}

#[derive(Debug, Clone)]
pub enum FalsifyBackend {
    DeterministicOnly,
    OpenAi(Box<ProviderConfig>),
    DsFast { bin: PathBuf, model: String },
}

pub struct FalsifyOptions {
    pub repo_dir: PathBuf,
    pub max_candidates: usize,
    pub strip_comments: bool,
    pub backend: FalsifyBackend,
    pub trail_path: Option<PathBuf>,
}

/// Extract `(symbol, optional_start_line)` from a consensus detail string like
/// `"[glm54 c=9 EncoderWriter::finish L210-L225] leaves buffer populated"`.
/// Returns `None` for the line number when no explicit `L<num>` marker is present,
/// preventing file-wide wildcard certificate matching.
pub fn parse_candidate_symbol_and_line_opt(summary: &str) -> (String, Option<usize>) {
    let mut symbol = String::new();
    let mut line: Option<usize> = None;
    if let Some(after_c) = summary.split(" c=").nth(1) {
        let header = after_c.split(']').next().unwrap_or(after_c);
        let parts: Vec<&str> = header.split_whitespace().collect();
        // parts[0] = confidence, parts[1] = symbol (or Lxxx), parts[2] = Lxxx
        for part in parts.iter().skip(1) {
            let trimmed = part.trim_matches(|c: char| c == ':' || c == ',');
            if let Some(rest) = trimmed.strip_prefix('L')
                && let Some(first_num) = rest.split('-').next()
                && let Ok(n) = first_num.parse::<usize>()
                && n > 0
            {
                line = Some(n);
                continue;
            }
            if symbol.is_empty() && !trimmed.is_empty() {
                symbol = trimmed.to_string();
            }
        }
    }
    if symbol.is_empty() {
        symbol = "unknown".to_string();
    }
    (symbol, line)
}

/// Extract `(symbol, start_line)` from a consensus detail string (defaulting missing line to `1`).
pub fn parse_candidate_symbol_and_line(summary: &str) -> (String, usize) {
    let (sym, line) = parse_candidate_symbol_and_line_opt(summary);
    (sym, line.unwrap_or(1))
}

fn verify_path_contained(repo_dir: &Path, rel_file: &str) -> Result<(PathBuf, String), String> {
    if rel_file.trim().is_empty() {
        return Err("empty candidate file path".into());
    }
    let rel = Path::new(rel_file);
    if rel.is_absolute()
        || rel
            .components()
            .any(|c| matches!(c, std::path::Component::ParentDir))
    {
        return Err(format!("unsafe candidate path `{rel_file}`"));
    }
    let canon_root =
        fs::canonicalize(repo_dir).map_err(|e| format!("canonicalize repo_dir: {e}"))?;
    let candidate = repo_dir.join(rel);
    let canon_file = fs::canonicalize(&candidate)
        .map_err(|_| format!("hallucinated or missing file `{rel_file}`"))?;
    if !canon_file.starts_with(&canon_root) || !canon_file.is_file() {
        return Err(format!("path escapes repo root: `{rel_file}`"));
    }
    let norm_rel = canon_file
        .strip_prefix(&canon_root)
        .map(|p| proof::normalize_rel_path(&p.to_string_lossy()))
        .unwrap_or_else(|_| proof::normalize_rel_path(rel_file));
    Ok((canon_file, norm_rel))
}

fn parse_llm_falsify_verdict(raw_answer: &str) -> (FalsifyVerdict, String, u32, String) {
    let repaired = provider::repair_open_weight_json(raw_answer);
    let verdict_raw = json::extract_str_field(&repaired, "verdict")
        .unwrap_or_default()
        .to_ascii_uppercase();
    let failed_gate = json::extract_str_field(&repaired, "failed_gate")
        .unwrap_or_else(|| "NONE".into())
        .to_ascii_uppercase();
    let confidence = json::extract_u64_field(&repaired, "confidence")
        .unwrap_or(0)
        .min(10) as u32;
    let reason = json::extract_str_field(&repaired, "reason")
        .unwrap_or_else(|| "no reason returned by verifier".into());

    // Fail-closed 1-NO = KILL: any explicit FALSE_POSITIVE or non-NONE failed_gate kills the candidate.
    if verdict_raw.contains("FALSE")
        || verdict_raw.contains("KILL")
        || (!failed_gate.is_empty() && failed_gate != "NONE")
    {
        let gate = if failed_gate.is_empty() || failed_gate == "NONE" {
            "G6".to_string()
        } else {
            failed_gate
        };
        return (FalsifyVerdict::KilledFp, gate, confidence, reason);
    }
    let verdict_trimmed = verdict_raw.trim();
    if matches!(
        verdict_trimmed,
        "CONFIRMED" | "CONFIRMED_BUG" | "TRUE_POSITIVE" | "REAL_BUG"
    ) {
        return (
            FalsifyVerdict::ConfirmedBug,
            "NONE".to_string(),
            confidence,
            reason,
        );
    }
    (
        FalsifyVerdict::NeedsManualReview,
        "PARSE".to_string(),
        confidence,
        format!(
            "unrecognized verifier verdict: {}",
            repaired.chars().take(160).collect::<String>()
        ),
    )
}

fn invoke_ds_fast_single(
    bin: &Path,
    model: &str,
    repo_dir: &Path,
    prompt: &str,
) -> Result<String, String> {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let pid = std::process::id();
    let work_dir = std::env::temp_dir().join(format!("deepbug-falsify-{pid}-{nanos}"));
    fs::create_dir_all(&work_dir).map_err(|e| format!("create falsify temp dir: {e}"))?;
    let task_file = work_dir.join("task.jsonl");
    let out_file = work_dir.join("out.jsonl");
    let row = format!(
        "{{\"id\":\"f-1\",\"prompt\":{}}}\n",
        json::escape_str(prompt)
    );
    fs::write(&task_file, row).map_err(|e| format!("write falsify task: {e}"))?;
    let root = repo_dir.display().to_string();
    let status = Command::new(bin)
        .args([
            "swarm",
            "--tasks-file",
            &task_file.display().to_string(),
            "--out",
            &out_file.display().to_string(),
            "--cwd",
            &root,
            "--allow-root",
            &root,
            "--model",
            model,
            "--effort",
            "high",
            "--max-tokens",
            "2048",
            "--no-tools",
            "--timeout",
            "180",
        ])
        .output();
    let answer = match status {
        Ok(out) if out.status.success() => fs::read_to_string(&out_file)
            .ok()
            .and_then(|raw| {
                raw.lines().find(|l| !l.trim().is_empty()).and_then(|l| {
                    json::extract_str_field(l, "answer")
                        .or_else(|| json::extract_str_field(l, "result"))
                })
            })
            .ok_or_else(|| "ds-fast falsifier produced empty result".to_string()),
        Ok(out) => Err(format!(
            "ds-fast falsifier failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        )),
        Err(e) => Err(format!("spawn ds-fast falsifier: {e}")),
    };
    let _ = fs::remove_dir_all(&work_dir);
    answer
}

pub fn falsify_candidates(
    candidates: &[ConsensusCandidate],
    opts: &FalsifyOptions,
) -> Result<FalsifyReport, String> {
    let verifier_label = match &opts.backend {
        FalsifyBackend::DeterministicOnly => "deterministic-only".to_string(),
        FalsifyBackend::OpenAi(cfg) => format!("{}:{}", cfg.provider_name, cfg.model),
        FalsifyBackend::DsFast { model, .. } => format!("ds-fast:{model}"),
    };

    let trail = opts.trail_path.as_deref().map(DecisionTrail::new);
    let proof_report = proof::analyze_repo(&opts.repo_dir);
    let corr_matrix = CorrelationMatrix::empirical_default();
    let evoi_policy = EvoiPolicy::default();
    let mut entries = Vec::new();
    let mut confirmed = 0usize;
    let mut killed_fp = 0usize;
    let mut needs_review = 0usize;
    let mut kills_by_gate: BTreeMap<String, usize> = BTreeMap::new();

    for (idx, c) in candidates.iter().take(opts.max_candidates).enumerate() {
        let started = Instant::now();
        let (symbol, line_opt) = parse_candidate_symbol_and_line_opt(&c.summary);
        let line = line_opt.unwrap_or(1);

        // Deterministic Gate G0: File must exist strictly inside repo_dir (returns normalized rel path)
        let norm_file = match verify_path_contained(&opts.repo_dir, &c.file) {
            Ok((_, norm)) => norm,
            Err(err) => {
                killed_fp += 1;
                *kills_by_gate.entry("G0".into()).or_insert(0) += 1;
                let lat = started.elapsed().as_millis() as u64;
                if let Some(ref t) = trail {
                    let _ = t.append(
                        "stage3_falsify",
                        "KILLED_FP",
                        &err,
                        &format!("{}:L{line} ({symbol})", c.file),
                        "G0",
                        lat,
                    );
                }
                entries.push(FalsifyEntry {
                    file: c.file.clone(),
                    line,
                    symbol,
                    votes: c.votes,
                    max_conf: c.max_conf,
                    shard: c.shard.clone(),
                    summary: c.summary.clone(),
                    verdict: FalsifyVerdict::KilledFp,
                    failed_gate: "G0".into(),
                    confidence: 10,
                    reason: err,
                    caller_count: 0,
                    variant_note: String::new(),
                    formal_status: FormalStatus::Discharged.as_str().into(),
                    posterior_prob: 0.0,
                    epistemic_entropy_bits: 0.0,
                    evoi_action: EvoiAction::AutoPruneFp.as_str().into(),
                    latency_ms: lat,
                });
                continue;
            }
        };

        // Formal Proof + Correlated Bayesian EVOI calibration (strict normalized path + symbol/law relevance)
        let matched_cert = proof::match_relevant_certificate(
            &proof_report,
            &norm_file,
            line_opt,
            &symbol,
            &c.summary,
        );
        let fstatus = matched_cert.map_or(FormalStatus::Neutral, |cert| cert.status);
        let mut synth_signals = Vec::new();
        for v_idx in 0..c.votes.clamp(1, 3) {
            let label = match v_idx {
                0 => "glm-5.4",
                1 => "deepseek",
                _ => "vertex-gemini",
            };
            synth_signals.push(DetectorSignal::with_confidence(
                bayesian::default_profile_for_label(label),
                true,
                c.max_conf,
            ));
        }
        let cal = bayesian::calibrate_posterior(&synth_signals, fstatus, &corr_matrix, evoi_policy);

        // Deterministic Gate G-PROOF-DISCHARGE: mathematical negative-control proof kills FP at 0 tokens
        // ONLY when a symbol- and law-relevant Discharged certificate matches the candidate.
        if let Some(cert) = matched_cert
            && cert.status == FormalStatus::Discharged
            && c.votes < 2
        {
            let discharge_msg = format!("{} ({})", cert.summary, cert.discharge_reason);
            killed_fp += 1;
            *kills_by_gate.entry("G-PROOF-DISCHARGE".into()).or_insert(0) += 1;
            let lat = started.elapsed().as_millis() as u64;
            if let Some(ref t) = trail {
                let _ = t.append(
                    "stage3_falsify",
                    "KILLED_FP",
                    &discharge_msg,
                    &format!("{norm_file}:L{line} ({symbol})"),
                    "G-PROOF-DISCHARGE",
                    lat,
                );
            }
            entries.push(FalsifyEntry {
                file: norm_file,
                line,
                symbol,
                votes: c.votes,
                max_conf: c.max_conf,
                shard: c.shard.clone(),
                summary: c.summary.clone(),
                verdict: FalsifyVerdict::KilledFp,
                failed_gate: "G-PROOF-DISCHARGE".into(),
                confidence: 10,
                reason: discharge_msg,
                caller_count: 0,
                variant_note: String::new(),
                formal_status: fstatus.as_str().into(),
                posterior_prob: cal.posterior_prob,
                epistemic_entropy_bits: cal.epistemic_entropy_bits,
                evoi_action: cal.action.as_str().into(),
                latency_ms: lat,
            });
            continue;
        }

        // Build Alibi-D4 8-Gate packet (deterministic caller lookup + git blame note)
        let packet_json = variant::build_falsify_packet(
            &opts.repo_dir,
            &norm_file,
            line,
            &symbol,
            &c.summary,
            opts.strip_comments,
        )?;
        let caller_count =
            json::extract_u64_field(&packet_json, "caller_count").unwrap_or(0) as usize;
        let prompt = json::extract_str_field(&packet_json, "prompt").unwrap_or_default();

        // Lightweight deterministic Stage 2.5 variant signal if symbol is specific
        let leaf_sym = symbol
            .rsplit("::")
            .next()
            .unwrap_or(&symbol)
            .rsplit('.')
            .next()
            .unwrap_or(&symbol);
        let variant_note = if leaf_sym.len() >= 5 && leaf_sym != "unknown" {
            match variant::variant_scan(&opts.repo_dir, None, leaf_sym, None) {
                Ok(vjson) => {
                    let matched = json::extract_u64_field(&vjson, "files_matched").unwrap_or(0);
                    if matched >= 2 {
                        format!("symbol appears in {matched} source files (check sibling variants)")
                    } else {
                        String::new()
                    }
                }
                Err(_) => String::new(),
            }
        } else {
            String::new()
        };

        let (verdict, failed_gate, confidence, reason) = match &opts.backend {
            FalsifyBackend::DeterministicOnly => match matched_cert {
                Some(cert) if cert.status == FormalStatus::Proven => (
                    FalsifyVerdict::ConfirmedBug,
                    "NONE".into(),
                    10,
                    format!("{} | {}", cert.summary, cert.rme_verification),
                ),
                Some(cert) if cert.status == FormalStatus::Discharged => (
                    FalsifyVerdict::KilledFp,
                    "G-PROOF-DISCHARGE".into(),
                    10,
                    format!("{} ({})", cert.summary, cert.discharge_reason),
                ),
                _ => (
                    FalsifyVerdict::NeedsManualReview,
                    "NONE".into(),
                    c.max_conf,
                    format!(
                        "G0 passed (file verified, {caller_count} repo callers found, posterior={:.3}, H={:.3} bits; LLM falsifier skipped in deterministic-only mode)",
                        cal.posterior_prob, cal.epistemic_entropy_bits
                    ),
                ),
            },
            FalsifyBackend::OpenAi(cfg) => match provider::chat_complete(cfg, &prompt, idx) {
                Ok(out) => parse_llm_falsify_verdict(&out.repaired_text),
                Err(e) => (
                    FalsifyVerdict::NeedsManualReview,
                    "TRANSPORT".into(),
                    0,
                    format!("verifier transport error: {e}"),
                ),
            },
            FalsifyBackend::DsFast { bin, model } => {
                match invoke_ds_fast_single(bin, model, &opts.repo_dir, &prompt) {
                    Ok(raw) => parse_llm_falsify_verdict(&raw),
                    Err(e) => (FalsifyVerdict::NeedsManualReview, "TRANSPORT".into(), 0, e),
                }
            }
        };

        match verdict {
            FalsifyVerdict::ConfirmedBug => confirmed += 1,
            FalsifyVerdict::KilledFp => {
                killed_fp += 1;
                *kills_by_gate.entry(failed_gate.clone()).or_insert(0) += 1;
            }
            FalsifyVerdict::NeedsManualReview => needs_review += 1,
        }

        let lat = started.elapsed().as_millis() as u64;
        if let Some(ref t) = trail {
            let _ = t.append(
                "stage3_falsify",
                verdict.as_str(),
                &reason,
                &format!("{}:L{line} ({symbol}) callers={caller_count}", c.file),
                &failed_gate,
                lat,
            );
        }

        entries.push(FalsifyEntry {
            file: norm_file,
            line,
            symbol,
            votes: c.votes,
            max_conf: c.max_conf,
            shard: c.shard.clone(),
            summary: c.summary.clone(),
            verdict,
            failed_gate,
            confidence,
            reason,
            caller_count,
            variant_note,
            formal_status: fstatus.as_str().into(),
            posterior_prob: cal.posterior_prob,
            epistemic_entropy_bits: cal.epistemic_entropy_bits,
            evoi_action: cal.action.as_str().into(),
            latency_ms: lat,
        });
    }

    Ok(FalsifyReport {
        verifier_label,
        candidates_in: entries.len(),
        confirmed,
        killed_fp,
        needs_review,
        kills_by_gate,
        entries,
    })
}

pub fn falsify_from_consensus_json(
    consensus_json: &str,
    opts: &FalsifyOptions,
) -> Result<FalsifyReport, String> {
    let candidates = hunt::parse_top_candidates_pub(consensus_json);
    falsify_candidates(&candidates, opts)
}

pub fn falsify_from_result_files(
    result_paths: &[&Path],
    opts: &FalsifyOptions,
) -> Result<FalsifyReport, String> {
    let consensus_json = pipeline::summarize_consensus(result_paths)?;
    falsify_from_consensus_json(&consensus_json, opts)
}

pub fn report_to_json(rep: &FalsifyReport) -> String {
    let kill_rate = if rep.candidates_in == 0 {
        0.0
    } else {
        (rep.killed_fp as f64 / rep.candidates_in as f64) * 100.0
    };
    let gates: Vec<String> = rep
        .kills_by_gate
        .iter()
        .map(|(k, v)| format!("{}:{}", json::escape_str(k), v))
        .collect();
    let rows: Vec<String> = rep
        .entries
        .iter()
        .map(|e| {
            format!(
                "{{\"file\":{},\"line\":{},\"symbol\":{},\"votes\":{},\"max_conf\":{},\"shard\":{},\"verdict\":{},\"failed_gate\":{},\"confidence\":{},\"caller_count\":{},\"formal_status\":{},\"posterior_prob\":{:.4},\"epistemic_entropy_bits\":{:.4},\"evoi_action\":{},\"latency_ms\":{},\"variant_note\":{},\"reason\":{},\"summary\":{}}}",
                json::escape_str(&e.file),
                e.line,
                json::escape_str(&e.symbol),
                e.votes,
                e.max_conf,
                json::escape_str(&e.shard),
                json::escape_str(e.verdict.as_str()),
                json::escape_str(&e.failed_gate),
                e.confidence,
                e.caller_count,
                json::escape_str(&e.formal_status),
                e.posterior_prob,
                e.epistemic_entropy_bits,
                json::escape_str(&e.evoi_action),
                e.latency_ms,
                json::escape_str(&e.variant_note),
                json::escape_str(&e.reason),
                json::escape_str(&e.summary),
            )
        })
        .collect();
    format!(
        "{{\"verifier\":{},\"candidates_in\":{},\"confirmed\":{},\"killed_fp\":{},\"needs_review\":{},\"kill_rate_pct\":{:.1},\"kills_by_gate\":{{{}}},\"entries\":[{}]}}",
        json::escape_str(&rep.verifier_label),
        rep.candidates_in,
        rep.confirmed,
        rep.killed_fp,
        rep.needs_review,
        kill_rate,
        gates.join(","),
        rows.join(",")
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn parses_symbol_and_line_from_consensus_detail() {
        assert_eq!(
            parse_candidate_symbol_and_line("[glm c=9 Encoder::finish L210-L225] leftover bytes"),
            ("Encoder::finish".into(), 210)
        );
        assert_eq!(
            parse_candidate_symbol_and_line("[ds c=8 L42] bare line"),
            ("unknown".into(), 42)
        );
        // UNCONFIRMED / NOT_CONFIRMED must stay NeedsManualReview, never ConfirmedBug
        let (v1, _, _, _) = parse_llm_falsify_verdict(
            r#"{"verdict":"UNCONFIRMED","failed_gate":"NONE","confidence":3,"reason":"insufficient context"}"#,
        );
        assert_eq!(v1, FalsifyVerdict::NeedsManualReview);
        let (v2, _, _, _) = parse_llm_falsify_verdict(
            r#"{"verdict":"NOT_CONFIRMED","failed_gate":"NONE","confidence":2,"reason":"inconclusive"}"#,
        );
        assert_eq!(v2, FalsifyVerdict::NeedsManualReview);
        let (v3, _, _, _) = parse_llm_falsify_verdict(
            r#"{"verdict":"CONFIRMED_BUG","failed_gate":"NONE","confidence":9,"reason":"real panic"}"#,
        );
        assert_eq!(v3, FalsifyVerdict::ConfirmedBug);
    }

    #[test]
    fn kills_hallucinated_and_traversal_paths_deterministically_and_verifies_via_mock_llm() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let repo = std::env::temp_dir().join(format!("deepbug-falsify-{nanos}"));
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::write(
            repo.join("src/lib.rs"),
            "pub fn parse(s: &str) -> &str {\n    // stale comment\n    &s[..1]\n}\n",
        )
        .unwrap();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let bg = std::thread::spawn(move || {
            let mut served = 0;
            for stream in listener.incoming().flatten() {
                let mut s = stream;
                let _ = s.set_read_timeout(Some(std::time::Duration::from_secs(2)));
                let mut req = Vec::new();
                let mut buf = [0u8; 8192];
                while let Ok(k) = s.read(&mut buf) {
                    if k == 0 {
                        break;
                    }
                    req.extend_from_slice(&buf[..k]);
                    if let Some(pos) = req.windows(4).position(|w| w == b"\r\n\r\n") {
                        let hdr = String::from_utf8_lossy(&req[..pos]);
                        let cl = hdr
                            .lines()
                            .find_map(|l| {
                                l.split_once(':')
                                    .filter(|(k, _)| k.eq_ignore_ascii_case("content-length"))
                                    .and_then(|(_, v)| v.trim().parse::<usize>().ok())
                            })
                            .unwrap_or(0);
                        if req.len() >= pos + 4 + cl {
                            break;
                        }
                    }
                }
                let body = if served == 0 {
                    r#"{"choices":[{"message":{"content":"<think>byte slice on utf8</think>{\"verdict\":\"CONFIRMED_BUG\",\"failed_gate\":\"NONE\",\"confidence\":9,\"reason\":\"byte index 1 panics on multibyte UTF-8\"}"}}]}"#
                } else {
                    r#"{"choices":[{"message":{"content":"{\"verdict\":\"FALSE_POSITIVE\",\"failed_gate\":\"G2\",\"confidence\":8,\"reason\":\"unreachable private helper\"}"}}]}"#
                };
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",
                    body.len()
                );
                let _ = s.write_all(resp.as_bytes());
                let _ = s.flush();
                let _ = s.shutdown(std::net::Shutdown::Both);
                served += 1;
                if served >= 2 {
                    break;
                }
            }
        });

        let cands = vec![
            ConsensusCandidate {
                votes: 2,
                max_conf: 9,
                shard: "s-1".into(),
                file: "../escape.rs".into(),
                summary: "[m c=9 parse L1] path traversal".into(),
            },
            ConsensusCandidate {
                votes: 2,
                max_conf: 9,
                shard: "s-2".into(),
                file: "src/lib.rs".into(),
                summary: "[m c=9 parse L3] utf8 byte panic".into(),
            },
            ConsensusCandidate {
                votes: 1,
                max_conf: 8,
                shard: "s-3".into(),
                file: "src/lib.rs".into(),
                summary: "[m c=8 parse L3] unreachable claim".into(),
            },
        ];

        let trail_path = repo.join("decision_trail.tsv");
        let opts = FalsifyOptions {
            repo_dir: repo.clone(),
            max_candidates: 5,
            strip_comments: true,
            backend: FalsifyBackend::OpenAi(Box::new(ProviderConfig {
                provider_name: "ollama".into(),
                endpoint: format!("http://{addr}/v1/chat/completions"),
                model: "qwen3-coder:30b".into(),
                api_key: None,
                max_tokens: 1024,
                temperature: 0.0,
                timeout_secs: 15,
                concurrency: 1,
                max_retries: 0,
            })),
            trail_path: Some(trail_path.clone()),
        };

        let rep = falsify_candidates(&cands, &opts).unwrap();
        assert_eq!(rep.candidates_in, 3);
        assert_eq!(rep.confirmed, 1);
        assert_eq!(rep.killed_fp, 2);
        assert_eq!(rep.kills_by_gate.get("G0"), Some(&1));
        assert_eq!(rep.kills_by_gate.get("G2"), Some(&1));
        let trail = fs::read_to_string(&trail_path).unwrap();
        assert!(trail.contains("stage3_falsify\tKILLED_FP"));
        assert!(trail.contains("stage3_falsify\tCONFIRMED_BUG"));

        let _ = bg.join();
        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn deterministic_only_requires_symbol_law_match_and_normalizes_paths() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let repo = std::env::temp_dir().join(format!("deepbug-falsify-neon-{nanos}"));
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::write(
            repo.join("src/lib.rs"),
            "pub fn parse(s: &str) -> &str {\n    &s[..1]\n}\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n\n\npub fn safe_slice(s: &str) -> &str {\n    if s.is_char_boundary(1) { &s[..1] } else { s }\n}\n",
        )
        .unwrap();

        let cands = vec![
            // 1. Unrelated claim at same file:line as Proven UTF-8 slice must stay NeedsManualReview
            ConsensusCandidate {
                votes: 1,
                max_conf: 8,
                shard: "s-1".into(),
                file: "./src/lib.rs".into(),
                summary: "[m c=8 parse L2] unreachable claim".into(),
            },
            // 2. Relevant claim with unnormalized `./src/lib.rs` matches Proven UTF-8 certificate
            ConsensusCandidate {
                votes: 1,
                max_conf: 9,
                shard: "s-2".into(),
                file: "./src/lib.rs".into(),
                summary: "[m c=9 parse L2] utf8 byte slice panic".into(),
            },
            // 3. Missing line number with unrelated symbol must NOT wildcard-match file certificates
            ConsensusCandidate {
                votes: 1,
                max_conf: 7,
                shard: "s-3".into(),
                file: "src/lib.rs".into(),
                summary: "[m c=7 other_fn] unrelated missing line claim".into(),
            },
            // 4. Relevant claim against Discharged safe_slice with unnormalized path is killed by G-PROOF-DISCHARGE
            ConsensusCandidate {
                votes: 1,
                max_conf: 8,
                shard: "s-4".into(),
                file: "./src/lib.rs".into(),
                summary: "[m c=8 safe_slice L22] utf8 byte slice panic".into(),
            },
        ];

        let opts = FalsifyOptions {
            repo_dir: repo.clone(),
            max_candidates: 10,
            strip_comments: true,
            backend: FalsifyBackend::DeterministicOnly,
            trail_path: None,
        };
        let rep = falsify_candidates(&cands, &opts).unwrap();
        assert_eq!(rep.entries[0].verdict, FalsifyVerdict::NeedsManualReview);
        assert_eq!(rep.entries[1].verdict, FalsifyVerdict::ConfirmedBug);
        assert_eq!(rep.entries[1].file, "src/lib.rs");
        assert_eq!(rep.entries[2].verdict, FalsifyVerdict::NeedsManualReview);
        assert_eq!(rep.entries[3].verdict, FalsifyVerdict::KilledFp);
        assert_eq!(rep.entries[3].failed_gate, "G-PROOF-DISCHARGE");
        assert_eq!(rep.entries[3].file, "src/lib.rs");

        let _ = fs::remove_dir_all(&repo);
    }
}
