//! Stage 4: Empirical Telemetry & Benchmark Summary Reporter (v1.2).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use crate::json;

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

pub fn summarize_telemetry(path: &Path) -> Result<String, String> {
    let raw =
        fs::read_to_string(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let mut total_events = 0usize;
    let mut by_event: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_fp_class: BTreeMap<String, usize> = BTreeMap::new();
    let mut repos: BTreeSet<String> = BTreeSet::new();
    let mut lines_out = Vec::new();

    for line in raw.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        total_events += 1;
        let ev = normalize_event_kind(t);
        *by_event.entry(ev).or_insert(0) += 1;
        if let Some(fp) = json::extract_str_field(t, "fp_class") {
            *by_fp_class.entry(fp).or_insert(0) += 1;
        }
        if let Some(repo) = json::extract_str_field(t, "repo") {
            repos.insert(repo);
        }
    }

    lines_out.push(format!(
        "=== DEEPBUG TELEMETRY SUMMARY ({}) ===",
        path.display()
    ));
    lines_out.push(format!(
        "Total logged events: {total_events} | Unique repos tracked: {}",
        repos.len()
    ));
    lines_out.push("Events by category:".into());
    for (k, v) in &by_event {
        lines_out.push(format!("  - {k:<34} : {v}"));
    }
    if !by_fp_class.is_empty() {
        lines_out.push("False-positive classes killed:".into());
        for (k, v) in &by_fp_class {
            lines_out.push(format!("  - {k:<34} : {v}"));
        }
    }
    Ok(lines_out.join("\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
