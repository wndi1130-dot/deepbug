//! Stage 2.5 (Variant Analysis / Sibling-Bug Amplifier) & Stage 3 (6-Gate Falsify Packet Builder).
//!
//! Synthesized from:
//! - Trail of Bits `variant-analysis` (exact match -> peer module safeguard comparison)
//! - Trail of Bits `fp-check` (6 Mandatory Gates + 13 FP Patterns) & `slicing-code-context`
//! - Claude-BugHunter `triage-validation` (1 NO = KILL)

use std::fs;
use std::path::Path;

use crate::json;
use crate::slicer;

/// Scan peer files under `peer_dir` (or whole `repo_dir`) comparing occurrences of a buggy `needle`
/// against an expected `safeguard` (e.g. needle=`commits_url`, safeguard=`urlencoding::encode`).
pub fn variant_scan(
    repo_dir: &Path,
    peer_subpath: Option<&str>,
    needle: &str,
    safeguard: Option<&str>,
) -> Result<String, String> {
    let scan_root = match peer_subpath {
        Some(sub) => repo_dir.join(sub),
        None => repo_dir.to_path_buf(),
    };
    if !scan_root.exists() {
        return Err(format!("scan path does not exist: {}", scan_root.display()));
    }

    let mut hits = Vec::new();
    collect_variant_hits(&scan_root, repo_dir, needle, safeguard, &mut hits);
    hits.sort_by(|a, b| a.0.cmp(&b.0));

    let mut rows = Vec::new();
    let mut guarded_count = 0usize;
    let mut unguarded_count = 0usize;
    for (rel, line_nos, has_guard) in &hits {
        if *has_guard {
            guarded_count += 1;
        } else {
            unguarded_count += 1;
        }
        let lines_str: Vec<String> = line_nos.iter().map(|n| n.to_string()).collect();
        rows.push(format!(
            "{{\"file\":{},\"lines\":[{}],\"has_safeguard\":{}}}",
            json::escape_str(rel),
            lines_str.join(","),
            has_guard
        ));
    }

    Ok(format!(
        "{{\"needle\":{},\"safeguard\":{},\"files_matched\":{},\"guarded\":{},\"unguarded_candidates\":{},\"matches\":[{}]}}",
        json::escape_str(needle),
        json::escape_str(safeguard.unwrap_or("")),
        hits.len(),
        guarded_count,
        unguarded_count,
        rows.join(",")
    ))
}

fn collect_variant_hits(
    dir: &Path,
    root: &Path,
    needle: &str,
    safeguard: Option<&str>,
    out: &mut Vec<(String, Vec<usize>, bool)>,
) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_dir() {
            let name = p
                .file_name()
                .map(|s| s.to_string_lossy().to_ascii_lowercase())
                .unwrap_or_default();
            if matches!(
                name.as_str(),
                ".git" | "target" | "node_modules" | "vendor" | "tests" | "test"
            ) {
                continue;
            }
            collect_variant_hits(&p, root, needle, safeguard, out);
            continue;
        }
        let Some(ext) = p.extension().and_then(|e| e.to_str()) else {
            continue;
        };
        if !matches!(ext, "rs" | "py" | "ts" | "js" | "go") {
            continue;
        }
        let Ok(content) = fs::read_to_string(&p) else {
            continue;
        };
        let lines: Vec<&str> = content.lines().collect();
        let mut line_nos = Vec::new();
        let mut any_unguarded = false;
        let mut any_guarded = false;
        for (idx, line) in lines.iter().enumerate() {
            if line.contains(needle) {
                line_nos.push(idx + 1);
                if let Some(g) = safeguard.filter(|s| !s.is_empty()) {
                    // Window-scoped check (±20 lines around the needle hit) avoids false
                    // "guarded" classification when another function in the same file uses
                    // the safeguard (empirically observed on orhun/git-cliff gitlab.rs:
                    // project_url L204 encoded owner while commits_url L217 did not encode ref_name).
                    let ws = idx.saturating_sub(5);
                    let we = (idx + 20).min(lines.len());
                    let hit_guarded = lines[ws..we].iter().any(|l| l.contains(g));
                    if hit_guarded {
                        any_guarded = true;
                    } else {
                        any_unguarded = true;
                    }
                }
            }
        }
        if !line_nos.is_empty() {
            let has_guard = any_guarded && !any_unguarded;
            let rel = p
                .strip_prefix(root)
                .unwrap_or(&p)
                .to_string_lossy()
                .replace('\\', "/");
            out.push((rel, line_nos, has_guard));
        }
    }
}

/// Alibi Defense D4 (`arXiv:2607.24964`): strip unverifiable natural-language comments while
/// preserving exact line numbering so the falsifier must prove invariants strictly from code.
fn strip_line_comment(line: &str, is_python: bool) -> String {
    let mut in_single = false;
    let mut in_double = false;
    let mut escape = false;
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if escape {
            escape = false;
            i += 1;
            continue;
        }
        if b == b'\\' && (in_single || in_double) {
            escape = true;
            i += 1;
            continue;
        }
        if b == b'"' && !in_single {
            in_double = !in_double;
        } else if b == b'\'' && !in_double && is_python {
            in_single = !in_single;
        } else if !in_single && !in_double {
            if is_python && b == b'#' {
                return line[..i].trim_end().to_string();
            }
            if !is_python && b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                return line[..i].trim_end().to_string();
            }
        }
        i += 1;
    }
    line.to_string()
}

fn blame_history_note(repo_dir: &Path, rel_file: &str) -> String {
    let shallow = std::process::Command::new("git")
        .args(["rev-parse", "--is-shallow-repository"])
        .current_dir(repo_dir)
        .output()
        .ok()
        .map(|o| String::from_utf8_lossy(&o.stdout).trim() == "true")
        .unwrap_or(false);

    let log = std::process::Command::new("git")
        .args(["log", "-n", "5", "--oneline", "--", rel_file])
        .current_dir(repo_dir)
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_default();

    if shallow {
        format!(
            "SHALLOW_CLONE_WARNING: local git history is truncated (--depth 1). MUST run `gh api repos/<owner>/<repo>/commits?path={rel_file}` before patching to verify G7-BlameHistory (Chesterton's Fence / FP-7).\nLocal log:\n{log}"
        )
    } else if log.is_empty() {
        "(no git history available)".to_string()
    } else {
        log
    }
}

/// Build a 7-Gate Adversarial Falsifier JSON packet (Trail of Bits 6-Gate + Alibi D4 + G7-BlameHistory).
pub fn build_falsify_packet(
    repo_dir: &Path,
    rel_file: &str,
    target_line: usize,
    symbol: &str,
    claim: &str,
    strip_comments: bool,
) -> Result<String, String> {
    let target_path = repo_dir.join(rel_file);
    let raw = fs::read_to_string(&target_path)
        .map_err(|e| format!("failed to read {}: {e}", target_path.display()))?;
    let is_python = rel_file.ends_with(".py");
    let all_lines: Vec<String> = raw.lines().map(str::to_string).collect();
    let start = target_line.saturating_sub(25).max(1);
    let end = (target_line + 25).min(all_lines.len());
    let mode_tag = if strip_comments {
        "comments stripped via Alibi D4"
    } else {
        "raw"
    };
    let mut target_snip = vec![format!(
        "=== TARGET ({mode_tag}): {rel_file}:L{start}-L{end} ==="
    )];
    for ln in start..=end {
        if let Some(line) = all_lines.get(ln - 1) {
            let rendered = if strip_comments {
                strip_line_comment(line, is_python)
            } else {
                line.clone()
            };
            target_snip.push(format!("{ln:4}: {rendered}"));
        }
    }
    let history_note = blame_history_note(repo_dir, rel_file);

    // Search entire repo for callers of `symbol` (G2 Reachability & G3 CallerGuard)
    let mut callers = Vec::new();
    let mut files = Vec::new();
    slicer::collect_all_sources_pub(repo_dir, &mut files);
    let call_pat = format!("{symbol}(");
    for f in &files {
        for (idx, line) in f.lines.iter().enumerate() {
            let ln = idx + 1;
            if f.rel_path == rel_file && ln >= start && ln <= end {
                continue;
            }
            if line.contains(&call_pat) {
                let cs = idx.saturating_sub(3);
                let ce = (idx + 3).min(f.lines.len());
                let mut blk = vec![format!("// Caller in {}:L{}", f.rel_path, ln)];
                for (off, l) in f.lines[cs..ce].iter().enumerate() {
                    blk.push(format!("{:4}: {}", cs + 1 + off, l));
                }
                callers.push(blk.join("\n"));
                if callers.len() >= 6 {
                    break;
                }
            }
        }
        if callers.len() >= 6 {
            break;
        }
    }

    let prompt = format!(
        "You are an ADVERSARIAL BUG FALSIFIER (Trail of Bits 6-Gate fp-check + Alibi D4 + G7-BlameHistory + Claude-BugHunter 1-NO=KILL).\n\
         DEFAULT STANCE: FALSE POSITIVE unless ALL 7 gates pass:\n\
         G1-CalleeCheck: No unseen local custom wrapper already handles this.\n\
         G2-Reachability: External/public callers can actually reach the failing input (not hardcoded ASCII private helper).\n\
         G3-CallerGuard: Call sites do not clone/validate/guard against the defect.\n\
         G4-SpecTruth: Code violates authoritative spec/RFC/POSIX (not merely a stale code comment).\n\
         G5-IntentionalContract: Not an intentional explicit overwrite or short-lived CLI lifetime design.\n\
         G6-ConcreteTrigger: Minimal reproducible failing unit test exists.\n\
         G7-BlameHistory: Not an intentional upstream PR/regression fix (Chesterton's Fence, e.g. bat#3336).\n\
         G8-EndToEndUserImpact: Public callers do NOT immediately .unwrap()/discard the changed Result/behavior (e.g. insta#992 where macros/add_redaction still unwrap Selector::parse).\n\
         All required target code, callers, and git history are ALREADY included inline below — do NOT call any tools or emit tool XML.\n\
         Return ONLY raw JSON (no markdown fences, no tool calls): {{\"verdict\":\"CONFIRMED_BUG\"|\"FALSE_POSITIVE\",\"failed_gate\":\"NONE|G1|G2|G3|G4|G5|G6|G7|G8\",\"confidence\":1-10,\"reason\":\"one sentence\"}}\n\n\
         CLAIM: {claim}\n\n{}\n\n=== G7 BLAME HISTORY ===\n{}\n\n=== REPO CALLERS OF `{symbol}` (count={}) ===\n{}",
        target_snip.join("\n"),
        history_note,
        callers.len(),
        if callers.is_empty() {
            "(no external callers found — check if pub API or dead code)".to_string()
        } else {
            callers.join("\n---\n")
        }
    );

    Ok(format!(
        "{{\"file\":{},\"line\":{},\"symbol\":{},\"comments_stripped\":{},\"caller_count\":{},\"prompt\":{}}}",
        json::escape_str(rel_file),
        target_line,
        json::escape_str(symbol),
        strip_comments,
        callers.len(),
        json::escape_str(&prompt)
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn variant_scan_separates_guarded_vs_unguarded_siblings() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root = std::env::temp_dir().join(format!("deepbug-var-{nanos}"));
        let rem = root.join("remote");
        fs::create_dir_all(&rem).unwrap();
        fs::write(
            rem.join("azure.rs"),
            "fn commits_url(r: &str) { urlencoding::encode(r); }\n",
        )
        .unwrap();
        fs::write(
            rem.join("gitlab.rs"),
            "fn commits_url(r: &str) { format!(\"&ref={r}\"); }\n",
        )
        .unwrap();

        let res = variant_scan(
            &root,
            Some("remote"),
            "commits_url",
            Some("urlencoding::encode"),
        )
        .unwrap();
        assert!(res.contains("\"guarded\":1"));
        assert!(res.contains("\"unguarded_candidates\":1"));
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn variant_scan_does_not_credit_safeguard_in_unrelated_function_of_same_file() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root = std::env::temp_dir().join(format!("deepbug-var-win-{nanos}"));
        let rem = root.join("remote");
        fs::create_dir_all(&rem).unwrap();
        let mut src = String::from("fn project_url(o: &str) { urlencoding::encode(o); }\n");
        for _ in 0..10 {
            src.push_str("// filler\n");
        }
        src.push_str("fn commits_url(r: &str) {\n    format!(\"&ref_name={r}\");\n}\n");
        fs::write(rem.join("gitlab.rs"), src).unwrap();

        let res = variant_scan(
            &root,
            Some("remote"),
            "commits_url",
            Some("urlencoding::encode"),
        )
        .unwrap();
        assert!(res.contains("\"guarded\":0"));
        assert!(res.contains("\"unguarded_candidates\":1"));
        let _ = fs::remove_dir_all(&root);
    }
}
