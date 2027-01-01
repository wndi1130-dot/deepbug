//! Stage 6: Open-Weight Telemetry Leaderboard & Blinded Harness Ablation Runner (`deepbug bench` / `deepbug ablate`, v3.0).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::provider::{self, ProviderConfig};
use crate::slicer::{self, SliceOptions};
use crate::{json, pipeline};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BenchFormat {
    Text,
    Markdown,
    Json,
}

#[derive(Debug, Default)]
struct ModelAgg {
    runs: usize,
    shards_ok: u64,
    p50_sum_s: f64,
    p50_count: usize,
    out_tokens: u64,
}

fn normalize_event_kind(line: &str) -> String {
    if let Some(ev) = json::extract_str_field(line, "event") {
        return ev.to_ascii_lowercase();
    }
    if let Some(stage) = json::extract_str_field(line, "stage") {
        return stage.to_ascii_lowercase();
    }
    if json::extract_str_field(line, "pr").is_some() {
        if let Some(st) = json::extract_str_field(line, "status") {
            return format!("pr_{}", st.to_ascii_lowercase());
        }
        return "pr_opened".into();
    }
    "unknown".into()
}

fn extract_nested_model_block(line: &str, key: &str, agg: &mut ModelAgg) {
    let needle = format!("\"{key}\":{{");
    let Some(pos) = line.find(&needle) else {
        return;
    };
    let rest = &line[pos + needle.len()..];
    let Some(end) = rest.find('}') else {
        return;
    };
    let blk = &rest[..end];
    agg.runs += 1;
    if let Some(ok) = json::extract_u64_field(blk, "ok") {
        agg.shards_ok += ok;
    }
    if let Some(p50) = json::extract_f64_field(blk, "p50_s") {
        agg.p50_sum_s += p50;
        agg.p50_count += 1;
    }
    if let Some(tok) = json::extract_u64_field(blk, "out_tok") {
        agg.out_tokens += tok;
    }
}

pub fn summarize_telemetry(path: &Path) -> Result<String, String> {
    summarize_telemetry_formatted(path, BenchFormat::Text)
}

pub fn summarize_telemetry_formatted(path: &Path, fmt: BenchFormat) -> Result<String, String> {
    let raw =
        fs::read_to_string(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let mut total_events = 0usize;
    let mut by_event: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_fp_class: BTreeMap<String, usize> = BTreeMap::new();
    let mut repos: BTreeSet<String> = BTreeSet::new();
    let mut swarm_runs = 0usize;
    let mut total_shards_ok = 0u64;
    let mut prs_opened = 0usize;
    let mut prs_merged = 0usize;
    let mut rediscoveries = 0usize;
    let mut policy_blocked = 0usize;
    let mut models: BTreeMap<String, ModelAgg> = BTreeMap::new();

    for line in raw.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        total_events += 1;
        let ev = normalize_event_kind(t);
        *by_event.entry(ev.clone()).or_insert(0) += 1;

        if ev.contains("swarm") || ev.contains("hunt") {
            swarm_runs += 1;
            if let Some(ok) = json::extract_u64_field(t, "ok_shards")
                .or_else(|| json::extract_u64_field(t, "total_shards"))
                .or_else(|| json::extract_u64_field(t, "shards"))
            {
                total_shards_ok += ok;
            }
        }
        if ev == "pr_opened" || ev == "pr_open" {
            prs_opened += 1;
        } else if ev == "pr_merged" {
            prs_merged += 1;
        } else if ev.contains("rediscover") {
            rediscoveries += 1;
        } else if ev.contains("policy_block") || ev.contains("policy_trap") {
            policy_blocked += 1;
        }

        if let Some(fp) = json::extract_str_field(t, "fp_class") {
            *by_fp_class.entry(fp).or_insert(0) += 1;
        }
        if let Some(repo) = json::extract_str_field(t, "repo") {
            repos.insert(repo);
        }

        for (k, label) in [
            ("glm54_max16k", "GLM-5.4 (max 16k)"),
            ("glm54_max16k_rfcscan", "GLM-5.4 (max 16k + RFCScan)"),
            ("deepseek_high8k", "DeepSeek 1214 (high 8k)"),
            (
                "deepseek_high8k_rfcscan",
                "DeepSeek 1214 (high 8k + RFCScan)",
            ),
        ] {
            if t.contains(&format!("\"{k}\":{{")) {
                let agg = models.entry(label.to_string()).or_default();
                extract_nested_model_block(t, k, agg);
            }
        }
    }

    match fmt {
        BenchFormat::Json => {
            let model_rows: Vec<String> = models
                .iter()
                .map(|(name, a)| {
                    let avg_p50 = if a.p50_count == 0 {
                        0.0
                    } else {
                        a.p50_sum_s / a.p50_count as f64
                    };
                    format!(
                        "{{\"model\":{},\"waves\":{},\"ok_shards\":{},\"avg_p50_s\":{:.1},\"out_tokens\":{}}}",
                        json::escape_str(name),
                        a.runs,
                        a.shards_ok,
                        avg_p50,
                        a.out_tokens
                    )
                })
                .collect();
            let fp_rows: Vec<String> = by_fp_class
                .iter()
                .map(|(k, v)| format!("{}:{}", json::escape_str(k), v))
                .collect();
            Ok(format!(
                "{{\"total_events\":{},\"unique_repos\":{},\"swarm_hunt_events\":{},\"logged_shards\":{},\"prs_opened_events\":{},\"prs_merged_events\":{},\"rediscovery_events\":{},\"policy_blocks\":{},\"open_weight_leaderboard\":[{}],\"fp_classes\":{{{}}}}}",
                total_events,
                repos.len(),
                swarm_runs,
                total_shards_ok,
                prs_opened,
                prs_merged,
                rediscoveries,
                policy_blocked,
                model_rows.join(","),
                fp_rows.join(",")
            ))
        }
        BenchFormat::Markdown => {
            let mut md = vec![
                format!(
                    "# `deepbug` Empirical Telemetry Leaderboard (`{}`)",
                    path.display()
                ),
                String::new(),
                "| Metric | Value |".into(),
                "|---|---:|".into(),
                format!("| Logged Events | {total_events} |"),
                format!("| Unique Repositories | {} |", repos.len()),
                format!("| Swarm / Hunt Events | {swarm_runs} ({total_shards_ok} shards) |"),
                format!("| PR Opened / Merged Events | {prs_opened} / {prs_merged} |"),
                format!("| Zero-Shot PR Rediscoveries | {rediscoveries} |"),
                format!("| Stage-0 Policy Traps Blocked | {policy_blocked} |"),
                String::new(),
            ];
            if !models.is_empty() {
                md.push("## Open-Weight Wave Benchmark Leaderboard".into());
                md.push("| Model Profile | Benchmarked Waves | OK Shards | Avg `p50` (s) | Output Tokens |".into());
                md.push("|---|---:|---:|---:|---:|".into());
                for (name, a) in &models {
                    let avg_p50 = if a.p50_count == 0 {
                        0.0
                    } else {
                        a.p50_sum_s / a.p50_count as f64
                    };
                    md.push(format!(
                        "| {name} | {} | {} | {:.1}s | {} |",
                        a.runs, a.shards_ok, avg_p50, a.out_tokens
                    ));
                }
                md.push(String::new());
            }
            if !by_fp_class.is_empty() {
                md.push("## False-Positive Classes Killed".into());
                md.push("| FP Class | Killed |".into());
                md.push("|---|---:|".into());
                for (k, v) in &by_fp_class {
                    md.push(format!("| `{k}` | {v} |"));
                }
            }
            Ok(md.join("\n"))
        }
        BenchFormat::Text => {
            let mut lines_out = Vec::new();
            lines_out.push(format!(
                "=== DEEPBUG TELEMETRY SUMMARY ({}) ===",
                path.display()
            ));
            lines_out.push(format!(
                "Total logged events: {total_events} | Unique repos tracked: {} | Swarm/hunt events: {swarm_runs} ({total_shards_ok} shards)",
                repos.len()
            ));
            lines_out.push(format!(
                "PR events: {prs_opened} opened, {prs_merged} merged | Rediscoveries: {rediscoveries} | Policy traps blocked: {policy_blocked}"
            ));
            if !models.is_empty() {
                lines_out.push("\nOpen-weight calibrated wave leaderboard:".into());
                for (name, a) in &models {
                    let avg_p50 = if a.p50_count == 0 {
                        0.0
                    } else {
                        a.p50_sum_s / a.p50_count as f64
                    };
                    lines_out.push(format!(
                        "  - {name:<36} waves={} ok_shards={} avg_p50={:.1}s out_tok={}",
                        a.runs, a.shards_ok, avg_p50, a.out_tokens
                    ));
                }
            }
            lines_out.push("\nEvents by category:".into());
            for (k, v) in &by_event {
                lines_out.push(format!("  - {k:<34} : {v}"));
            }
            if !by_fp_class.is_empty() {
                lines_out.push("\nFalse-positive classes killed:".into());
                for (k, v) in &by_fp_class {
                    lines_out.push(format!("  - {k:<34} : {v}"));
                }
            }
            Ok(lines_out.join("\n"))
        }
    }
}

// ---- Blinded Harness Ablation (`deepbug ablate`, @poteto & @bcherny harness diet) ----

pub enum AblateBackend {
    DryRun,
    OpenAi(Box<ProviderConfig>),
    DsFast { bin: PathBuf, model: String },
}

pub struct AblateConfig {
    pub repo_dir: PathBuf,
    pub slug: String,
    pub out_dir: PathBuf,
    pub max_shards: usize,
    pub backend: AblateBackend,
}

#[derive(Debug, Default)]
struct RunMetrics {
    ok: u64,
    empty_clean: u64,
    findings: u64,
    conf_ge_8: u64,
}

fn parse_single_model_metrics(consensus_json: &str) -> RunMetrics {
    RunMetrics {
        ok: json::extract_u64_field(consensus_json, "ok").unwrap_or(0),
        empty_clean: json::extract_u64_field(consensus_json, "empty_clean").unwrap_or(0),
        findings: json::extract_u64_field(consensus_json, "findings").unwrap_or(0),
        conf_ge_8: json::extract_u64_field(consensus_json, "conf_ge_8").unwrap_or(0),
    }
}

/// Runs a side-by-side apples-to-apples ablation on the same target repo:
/// - Arm A (`raw`): naive single-file prompt (no callees, no call-sites, no contracts, no FP rules)
/// - Arm B (`deepbug_v3`): full neuro-symbolic slicing + repo threat model + RFCScan self-critique
pub fn run_ablation(cfg: &AblateConfig) -> Result<String, String> {
    fs::create_dir_all(&cfg.out_dir).map_err(|e| format!("create ablate out_dir: {e}"))?;
    let raw_shards = cfg.out_dir.join("shards_raw.jsonl");
    let v3_shards = cfg.out_dir.join("shards_v3.jsonl");

    let raw_stats = slicer::generate_shards_with_options(
        &cfg.repo_dir,
        &cfg.slug,
        &raw_shards,
        SliceOptions {
            max_shards: cfg.max_shards,
            raw_baseline: true,
            inject_contracts: false,
            math_lift: false,
        },
    )?;
    let v3_stats = slicer::generate_shards_with_options(
        &cfg.repo_dir,
        &cfg.slug,
        &v3_shards,
        SliceOptions {
            max_shards: cfg.max_shards,
            raw_baseline: false,
            inject_contracts: true,
            math_lift: false,
        },
    )?;

    let raw_bytes = fs::metadata(&raw_shards).map(|m| m.len()).unwrap_or(0);
    let v3_bytes = fs::metadata(&v3_shards).map(|m| m.len()).unwrap_or(0);

    if matches!(cfg.backend, AblateBackend::DryRun) {
        return Ok(format!(
            "{{\"status\":\"dry_run_ok\",\"slug\":{},\"shards\":{},\"raw_bytes\":{},\"v3_bytes\":{},\"v3_callees\":{},\"v3_callsites\":{},\"raw_shards\":{},\"v3_shards\":{}}}",
            json::escape_str(&cfg.slug),
            v3_stats.shards_written,
            raw_bytes,
            v3_bytes,
            v3_stats.shards_with_callees,
            v3_stats.shards_with_callsites,
            json::escape_str(&raw_shards.display().to_string()),
            json::escape_str(&v3_shards.display().to_string()),
        ));
    }

    let raw_res = cfg.out_dir.join("results_raw.jsonl");
    let v3_res = cfg.out_dir.join("results_v3.jsonl");
    let model_label = match &cfg.backend {
        AblateBackend::DryRun => unreachable!(),
        AblateBackend::OpenAi(pcfg) => {
            provider::run_openai_swarm(pcfg, &raw_shards, &raw_res, false)?;
            provider::run_openai_swarm(pcfg, &v3_shards, &v3_res, false)?;
            format!("{}:{}", pcfg.provider_name, pcfg.model)
        }
        AblateBackend::DsFast { bin, model } => {
            let root = cfg.repo_dir.display().to_string();
            for (tf, of) in [(&raw_shards, &raw_res), (&v3_shards, &v3_res)] {
                let st = Command::new(bin)
                    .args([
                        "swarm",
                        "--tasks-file",
                        &tf.display().to_string(),
                        "--out",
                        &of.display().to_string(),
                        "--cwd",
                        &root,
                        "--allow-root",
                        &root,
                        "--model",
                        model,
                        "--effort",
                        "high",
                        "--max-tokens",
                        "8192",
                        "--no-tools",
                        "--timeout",
                        "600",
                    ])
                    .status()
                    .map_err(|e| format!("spawn ds-fast ablation: {e}"))?;
                if !st.success() {
                    return Err(format!("ds-fast ablation exited {st}"));
                }
            }
            format!("ds-fast:{model}")
        }
    };

    let raw_cons = pipeline::summarize_consensus(&[raw_res.as_path()])?;
    let v3_cons = pipeline::summarize_consensus(&[v3_res.as_path()])?;
    let m_raw = parse_single_model_metrics(&raw_cons);
    let m_v3 = parse_single_model_metrics(&v3_cons);

    let pct = |num: u64, den: u64| -> f64 {
        if den == 0 {
            0.0
        } else {
            (num as f64 / den as f64) * 100.0
        }
    };
    let clean_raw_pct = pct(m_raw.empty_clean, m_raw.ok);
    let clean_v3_pct = pct(m_v3.empty_clean, m_v3.ok);
    let noise_delta = m_raw.findings as i64 - m_v3.findings as i64;

    let report_json = format!(
        "{{\"status\":\"ok\",\"slug\":{},\"model\":{},\"shards\":{},\"v3_callees\":{},\"v3_callsites\":{},\"raw\":{{\"ok\":{},\"empty_clean\":{},\"clean_pct\":{:.1},\"findings\":{},\"conf_ge_8\":{},\"prompt_bytes\":{}}},\"deepbug_v3\":{{\"ok\":{},\"empty_clean\":{},\"clean_pct\":{:.1},\"findings\":{},\"conf_ge_8\":{},\"prompt_bytes\":{}}},\"finding_reduction\":{}}}",
        json::escape_str(&cfg.slug),
        json::escape_str(&model_label),
        raw_stats.shards_written,
        v3_stats.shards_with_callees,
        v3_stats.shards_with_callsites,
        m_raw.ok,
        m_raw.empty_clean,
        clean_raw_pct,
        m_raw.findings,
        m_raw.conf_ge_8,
        raw_bytes,
        m_v3.ok,
        m_v3.empty_clean,
        clean_v3_pct,
        m_v3.findings,
        m_v3.conf_ge_8,
        v3_bytes,
        noise_delta,
    );
    let json_path = cfg.out_dir.join("ablation.json");
    fs::write(&json_path, format!("{report_json}\n")).map_err(|e| e.to_string())?;

    let md = format!(
        "# `deepbug v{}` Blinded Open-Weight Ablation — {}\n\n\
         - **Model**: `{model_label}` | **Shards**: {} (callees injected: {}, call-sites injected: {})\n\n\
         | Arm | OK Shards | Clean-Empty Shards | Clean-Empty % | Total Findings | High-Conf (`>=8`) | Prompt Bytes |\n\
         |---|---:|---:|---:|---:|---:|---:|\n\
         | Raw Prompt Baseline (`--raw`) | {} | {} | {:.1}% | {} | {} | {} |\n\
         | **`deepbug v3` Neuro-Symbolic** | {} | {} | **{:.1}%** | **{}** | {} | {} |\n\n\
         - **Noise Delta (`raw - v3`)**: `{:+}` findings\n",
        env!("CARGO_PKG_VERSION"),
        cfg.slug,
        raw_stats.shards_written,
        v3_stats.shards_with_callees,
        v3_stats.shards_with_callsites,
        m_raw.ok,
        m_raw.empty_clean,
        clean_raw_pct,
        m_raw.findings,
        m_raw.conf_ge_8,
        raw_bytes,
        m_v3.ok,
        m_v3.empty_clean,
        clean_v3_pct,
        m_v3.findings,
        m_v3.conf_ge_8,
        v3_bytes,
        noise_delta,
    );
    let md_path = cfg.out_dir.join("ablation.md");
    fs::write(&md_path, md).map_err(|e| e.to_string())?;

    Ok(report_json)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn normalizes_event_stage_and_pr_status_schemas() {
        assert_eq!(
            normalize_event_kind(r#"{"event":"pr_opened","repo":"a/b"}"#),
            "pr_opened"
        );
        assert_eq!(
            normalize_event_kind(r#"{"stage":"PR_OPENED","repo":"a/b"}"#),
            "pr_opened"
        );
        assert_eq!(
            normalize_event_kind(r#"{"pr":"https://github.com/a/b/pull/1","status":"OPEN"}"#),
            "pr_open"
        );
        assert_eq!(normalize_event_kind(r#"{"foo":"bar"}"#), "unknown");
    }

    #[test]
    fn renders_markdown_and_json_leaderboards_from_wave_telemetry() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let p = std::env::temp_dir().join(format!("deepbug-bench-{nanos}.jsonl"));
        fs::write(
            &p,
            "{\"stage\":\"WAVE9_SWARM_BENCH\",\"repo\":\"a/b\",\"shards\":35,\"glm54_max16k\":{\"ok\":35,\"p50_s\":50.0,\"out_tok\":100000},\"deepseek_high8k\":{\"ok\":35,\"p50_s\":35.0,\"out_tok\":80000}}\n\
             {\"event\":\"pr_opened\",\"repo\":\"a/b\"}\n\
             {\"pr\":\"https://github.com/a/b/pull/2\",\"status\":\"OPEN\",\"repo\":\"a/b\"}\n\
             {\"event\":\"fp_killed_g1_callee\",\"fp_class\":\"FP-1_Callee\",\"repo\":\"a/b\"}\n",
        )
        .unwrap();
        let md = summarize_telemetry_formatted(&p, BenchFormat::Markdown).unwrap();
        assert!(md.contains("GLM-5.4 (max 16k)"));
        assert!(md.contains("DeepSeek 1214 (high 8k)"));
        assert!(md.contains("FP-1_Callee"));
        let js = summarize_telemetry_formatted(&p, BenchFormat::Json).unwrap();
        assert!(js.contains("\"open_weight_leaderboard\":["));
        assert!(js.contains("\"prs_opened_events\":2"));
        let _ = fs::remove_file(&p);
    }
}
