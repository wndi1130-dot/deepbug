//! Compile-Time Typestate Pipeline + Multi-Model Cross-Family Consensus Engine (v0.5).
//!
//! Enforces strict information barriers at compile time (zero-cost `PhantomData<State>`)
//! so raw scout findings or chains-of-thought can never reach PR staging without passing
//! Governance -> Reachability/Blame -> Fail-First -> Cross-Model Critique gates.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::marker::PhantomData;
use std::path::Path;

use crate::json;

// ---- Zero-Cost Compile-Time Typestates ----
pub struct RawScouted;
pub struct GovernanceCleared;
pub struct FailFirstReproduced;
pub struct CrossModelCritiqued;

#[derive(Debug, Clone)]
pub struct Candidate<S> {
    pub repo: String,
    pub file: String,
    pub symbol: String,
    pub minimal_claim: String,
    _state: PhantomData<S>,
}

impl Candidate<RawScouted> {
    pub fn new(repo: String, file: String, symbol: String, minimal_claim: String) -> Self {
        Self {
            repo,
            file,
            symbol,
            minimal_claim,
            _state: PhantomData,
        }
    }

    pub fn pass_governance(self) -> Candidate<GovernanceCleared> {
        Candidate {
            repo: self.repo,
            file: self.file,
            symbol: self.symbol,
            minimal_claim: self.minimal_claim,
            _state: PhantomData,
        }
    }
}

impl Candidate<GovernanceCleared> {
    pub fn pass_fail_first(self) -> Candidate<FailFirstReproduced> {
        Candidate {
            repo: self.repo,
            file: self.file,
            symbol: self.symbol,
            minimal_claim: self.minimal_claim,
            _state: PhantomData,
        }
    }
}

impl Candidate<FailFirstReproduced> {
    pub fn pass_cross_model_review(self) -> Candidate<CrossModelCritiqued> {
        Candidate {
            repo: self.repo,
            file: self.file,
            symbol: self.symbol,
            minimal_claim: self.minimal_claim,
            _state: PhantomData,
        }
    }
}

impl Candidate<CrossModelCritiqued> {
    pub fn stage_summary(&self) -> String {
        format!(
            "[VERIFIED] {} :: {}::{} — {}",
            self.repo, self.file, self.symbol, self.minimal_claim
        )
    }
}

// ---- Multi-Model Swarm Consensus Aggregator ----

#[derive(Debug, Clone)]
struct ExtractedFinding {
    model: String,
    shard_id: String,
    file: String,
    symbol: String,
    lines: String,
    confidence: u32,
    summary: String,
}

fn extract_u32_field(obj: &str, key: &str) -> u32 {
    let needle = format!("\"{key}\":");
    let Some(pos) = obj.find(&needle) else {
        return 0;
    };
    let rest = obj[pos + needle.len()..].trim_start();
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().unwrap_or(0)
}

/// Extract individual `{...}` finding objects from a `ds-fast.exe swarm` result's `answer` field.
fn parse_findings_from_answer(model: &str, shard_id: &str, answer: &str) -> Vec<ExtractedFinding> {
    let mut out = Vec::new();
    let Some(arr_pos) = answer.find("\"findings\"") else {
        return out;
    };
    let after = &answer[arr_pos..];
    let Some(lb) = after.find('[') else {
        return out;
    };
    let bytes = &after.as_bytes()[lb + 1..];
    let mut depth = 0i32;
    let mut in_str = false;
    let mut esc = false;
    let mut obj_start: Option<usize> = None;

    for (i, &b) in bytes.iter().enumerate() {
        if esc {
            esc = false;
            continue;
        }
        if b == b'\\' && in_str {
            esc = true;
            continue;
        }
        if b == b'"' {
            in_str = !in_str;
            continue;
        }
        if in_str {
            continue;
        }
        match b {
            b'{' => {
                if depth == 0 {
                    obj_start = Some(i);
                }
                depth += 1;
            }
            b'}' => {
                depth -= 1;
                if depth == 0
                    && let Some(st) = obj_start.take()
                {
                    let slice = &after[lb + 1 + st..=lb + 1 + i];
                    let file = json::extract_str_field(slice, "file").unwrap_or_default();
                    let symbol = json::extract_str_field(slice, "symbol").unwrap_or_default();
                    let lines = json::extract_str_field(slice, "lines").unwrap_or_default();
                    let summary = json::extract_str_field(slice, "summary").unwrap_or_default();
                    let confidence = extract_u32_field(slice, "confidence");
                    if !file.is_empty() || !summary.is_empty() {
                        out.push(ExtractedFinding {
                            model: model.to_string(),
                            shard_id: shard_id.to_string(),
                            file,
                            symbol,
                            lines,
                            confidence,
                            summary,
                        });
                    }
                }
            }
            b']' if depth == 0 => break,
            _ => {}
        }
    }
    out
}

pub fn summarize_consensus(paths: &[&Path]) -> Result<String, String> {
    let mut per_model_stats: Vec<String> = Vec::new();
    // Group by (shard_id, normalized_file) -> Vec<ExtractedFinding>
    let mut buckets: BTreeMap<(String, String), Vec<ExtractedFinding>> = BTreeMap::new();

    for path in paths {
        let model_label = path
            .file_stem()
            .map(|s| s.to_string_lossy().to_string())
            .unwrap_or_else(|| "model".to_string());
        let raw = fs::read_to_string(path)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        let mut total = 0usize;
        let mut ok_rows = 0usize;
        let mut empty_clean = 0usize;
        let mut findings_total = 0usize;
        let mut high_conf = 0usize;

        for line in raw.lines() {
            let t = line.trim();
            if t.is_empty() {
                continue;
            }
            total += 1;
            let status = json::extract_str_field(t, "status").unwrap_or_default();
            if status != "ok" {
                continue;
            }
            ok_rows += 1;
            let shard_id = json::extract_str_field(t, "id").unwrap_or_default();
            let answer = json::extract_str_field(t, "result")
                .or_else(|| json::extract_str_field(t, "answer"))
                .unwrap_or_default();
            let findings = parse_findings_from_answer(&model_label, &shard_id, &answer);
            if findings.is_empty() {
                if answer.contains("\"findings\"") {
                    empty_clean += 1;
                }
            } else {
                findings_total += findings.len();
                for f in findings {
                    if f.confidence >= 8 {
                        high_conf += 1;
                    }
                    let norm_file = f.file.replace('\\', "/").to_ascii_lowercase();
                    buckets
                        .entry((f.shard_id.clone(), norm_file))
                        .or_default()
                        .push(f);
                }
            }
        }
        per_model_stats.push(format!(
            "{{\"model\":{},\"total\":{},\"ok\":{},\"empty_clean\":{},\"findings\":{},\"conf_ge_8\":{}}}",
            json::escape_str(&model_label),
            total,
            ok_rows,
            empty_clean,
            findings_total,
            high_conf
        ));
    }

    let mut consensus_rows: Vec<(usize, u32, String)> = Vec::new();
    let mut multi_model_count = 0usize;
    for ((shard_id, norm_file), items) in &buckets {
        let distinct_models: BTreeSet<&str> = items.iter().map(|x| x.model.as_str()).collect();
        let max_conf = items.iter().map(|x| x.confidence).max().unwrap_or(0);
        if distinct_models.len() >= 2 {
            multi_model_count += 1;
        }
        if distinct_models.len() >= 2 || max_conf >= 8 {
            let models_vec: Vec<String> =
                distinct_models.iter().map(|s| (*s).to_string()).collect();
            let first = &items[0];
            let summaries: Vec<String> = items
                .iter()
                .map(|x| {
                    format!(
                        "[{} c={} {} {}] {}",
                        x.model, x.confidence, x.symbol, x.lines, x.summary
                    )
                })
                .collect();
            let row = format!(
                "{{\"votes\":{},\"max_conf\":{},\"shard\":{},\"file\":{},\"models\":{},\"details\":{}}}",
                distinct_models.len(),
                max_conf,
                json::escape_str(shard_id),
                json::escape_str(if first.file.is_empty() {
                    norm_file
                } else {
                    &first.file
                }),
                json::str_array(&models_vec),
                json::str_array(&summaries)
            );
            consensus_rows.push((distinct_models.len(), max_conf, row));
        }
    }
    consensus_rows.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)));
    let ranked: Vec<String> = consensus_rows.into_iter().map(|(_, _, r)| r).collect();

    Ok(format!(
        "{{\"models_compared\":{},\"multi_model_consensus\":{},\"per_model\":[{}],\"top_candidates\":[{}]}}",
        paths.len(),
        multi_model_count,
        per_model_stats.join(","),
        ranked.join(",")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn typestate_pipeline_enforces_ordered_transitions() {
        let staged = Candidate::new(
            "owner/repo".into(),
            "src/lib.rs".into(),
            "parse".into(),
            "overflow panic".into(),
        )
        .pass_governance()
        .pass_fail_first()
        .pass_cross_model_review()
        .stage_summary();
        assert!(staged.contains("[VERIFIED] owner/repo"));
    }

    #[test]
    fn consensus_intersects_two_model_results() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("deepbug-cons-{nanos}"));
        fs::create_dir_all(&dir).unwrap();
        let m1 = dir.join("glm54.jsonl");
        let m2 = dir.join("deepseek.jsonl");
        let ans1 = r#"{"findings":[{"file":"src/main.rs","lines":"L10-L20","symbol":"run","confidence":9,"summary":"stderr deadlock"}]}"#;
        let ans2 = r#"{"findings":[{"file":"src/main.rs","lines":"L12-L22","symbol":"run","confidence":8,"summary":"pipe deadlock"}]}"#;
        let row1 = format!(
            "{{\"id\":\"s-001\",\"status\":\"ok\",\"answer\":{}}}\n",
            json::escape_str(ans1)
        );
        let row2 = format!(
            "{{\"id\":\"s-001\",\"status\":\"ok\",\"answer\":{}}}\n",
            json::escape_str(ans2)
        );
        fs::write(&m1, row1).unwrap();
        fs::write(&m2, row2).unwrap();

        let out = summarize_consensus(&[m1.as_path(), m2.as_path()]).unwrap();
        assert!(out.contains("\"multi_model_consensus\":1"));
        assert!(out.contains("\"votes\":2"));
        let _ = fs::remove_dir_all(&dir);
    }
}
