//! Stage 2–4 End-to-End Orchestrator + SARIF 2.1.0 / Markdown Reporter.
//!
//! Wires together:
//! - Stage 0: `policy::audit_repo` (hard-aborts on `HardBlocked` / `HumanDescOnly`)
//! - Stage 1: `slicer::generate_shards` (v0.8 O(1) callsite index + concrete impl priority + RFCScan)
//! - Stage 2: Parallel asymmetric dual-model cloud swarm (`glm-5.4 max 16k` x `flash high 8k`) via `ds-fast.exe`
//! - Stage 3: `pipeline::summarize_consensus` cross-family intersection
//! - Stage 4: Automated `G7-BlameHistory` + open-PR duplicate pre-check (`gh`) + SARIF 2.1.0 & Markdown output

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use crate::autopilot::{self, DecisionTrail};
use crate::falsify::{self, FalsifyBackend, FalsifyOptions, FalsifyVerdict};
use crate::provider::{self, ProviderConfig};
use crate::report::{self, HtmlReportInput};
use crate::slicer::SliceOptions;
use crate::{json, pipeline, policy, slicer};

#[derive(Debug, Clone)]
pub enum HuntBackend {
    DsFast {
        bin: PathBuf,
    },
    OpenAi {
        primary: Box<ProviderConfig>,
        secondary: Option<Box<ProviderConfig>>,
    },
}

#[derive(Debug, Clone)]
pub struct HuntConfig {
    pub repo_dir: PathBuf,
    pub slug: String,
    pub out_dir: PathBuf,
    pub max_shards: usize,
    pub backend: HuntBackend,
    pub dry_run: bool,
    pub check_github: bool,
    pub run_falsifier: bool,
    pub falsifier_model: Option<String>,
    pub emit_html: bool,
    pub raw_baseline: bool,
}

#[derive(Debug, Clone)]
pub struct ConsensusCandidate {
    pub votes: u32,
    pub max_conf: u32,
    pub shard: String,
    pub file: String,
    pub summary: String,
}

pub fn parse_top_candidates_pub(consensus_json: &str) -> Vec<ConsensusCandidate> {
    parse_top_candidates(consensus_json)
}

fn parse_top_candidates(consensus_json: &str) -> Vec<ConsensusCandidate> {
    let mut out = Vec::new();
    let Some(pos) = consensus_json.find("\"top_candidates\":[") else {
        return out;
    };
    let after = &consensus_json[pos + "\"top_candidates\":[".len()..];
    let bytes = after.as_bytes();
    let mut depth = 0i32;
    let mut in_str = false;
    let mut esc = false;
    let mut start: Option<usize> = None;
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
                    start = Some(i);
                }
                depth += 1;
            }
            b'}' => {
                depth -= 1;
                if depth == 0
                    && let Some(st) = start.take()
                {
                    let obj = &after[st..=i];
                    let votes = extract_num(obj, "votes");
                    let max_conf = extract_num(obj, "max_conf");
                    let shard = json::extract_str_field(obj, "shard").unwrap_or_default();
                    let file = json::extract_str_field(obj, "file").unwrap_or_default();
                    let summary = extract_first_detail(obj);
                    out.push(ConsensusCandidate {
                        votes,
                        max_conf,
                        shard,
                        file,
                        summary,
                    });
                }
            }
            b']' if depth == 0 => break,
            _ => {}
        }
    }
    out
}

fn extract_num(obj: &str, key: &str) -> u32 {
    let needle = format!("\"{key}\":");
    let Some(pos) = obj.find(&needle) else {
        return 0;
    };
    let rest = obj[pos + needle.len()..].trim_start();
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().unwrap_or(0)
}

fn extract_first_detail(obj: &str) -> String {
    let Some(pos) = obj.find("\"details\":[") else {
        return String::new();
    };
    let rest = &obj[pos + "\"details\":[".len()..];
    let wrapped = format!("{{\"d\":{rest}");
    json::extract_str_field(&wrapped, "d").unwrap_or_default()
}

/// Convert `pipeline::summarize_consensus` JSON output into a valid SARIF 2.1.0 document.
pub fn consensus_to_sarif(slug: &str, consensus_json: &str) -> String {
    let candidates = parse_top_candidates(consensus_json);
    let mut results = Vec::with_capacity(candidates.len());
    for (idx, c) in candidates.iter().enumerate() {
        let level = if c.votes >= 2 && c.max_conf >= 8 {
            "error"
        } else if c.votes >= 2 || c.max_conf >= 8 {
            "warning"
        } else {
            "note"
        };
        let rule_id = if c.votes >= 2 {
            "DEEPBUG-CONSENSUS"
        } else {
            "DEEPBUG-HIGHCONF"
        };
        let msg = format!(
            "[votes={} max_conf={} shard={}] {}",
            c.votes, c.max_conf, c.shard, c.summary
        );
        results.push(format!(
            "{{\"ruleId\":{},\"level\":{},\"message\":{{\"text\":{}}},\"locations\":[{{\"physicalLocation\":{{\"artifactLocation\":{{\"uri\":{}}}}}}}],\"partialFingerprints\":{{\"primaryLocationLineHash\":{}}}}}",
            json::escape_str(rule_id),
            json::escape_str(level),
            json::escape_str(&msg),
            json::escape_str(&c.file),
            json::escape_str(&format!("{slug}:{}:{idx}", c.file))
        ));
    }
    format!(
        "{{\"$schema\":\"https://json.schemastore.org/sarif-2.1.0.json\",\"version\":\"2.1.0\",\"runs\":[{{\"tool\":{{\"driver\":{{\"name\":\"deepbug\",\"version\":\"{}\",\"informationUri\":\"https://github.com/wndi1130-dot/deepbug\",\"rules\":[{{\"id\":\"DEEPBUG-CONSENSUS\",\"shortDescription\":{{\"text\":\"Cross-family multi-model consensus defect candidate\"}}}},{{\"id\":\"DEEPBUG-HIGHCONF\",\"shortDescription\":{{\"text\":\"Single-family high-confidence defect candidate\"}}}}]}}}},\"results\":[{}]}}]}}",
        env!("CARGO_PKG_VERSION"),
        results.join(",")
    )
}

fn parse_pr_list_json(text: &str) -> Vec<String> {
    let mut titles = Vec::new();
    for part in text.split("{\"number\":") {
        if let Some(t) = json::extract_str_field(part, "title") {
            let num: String = part.chars().take_while(|c| c.is_ascii_digit()).collect();
            if !num.is_empty() {
                if let Some(state) = json::extract_str_field(part, "state") {
                    titles.push(format!("[{state}] #{num}: {t}"));
                } else {
                    titles.push(format!("#{num}: {t}"));
                }
            }
        }
    }
    titles
}

pub fn resolve_canonical_slug(slug: &str) -> String {
    let Ok(out) = Command::new("gh")
        .args([
            "repo",
            "view",
            slug,
            "--json",
            "nameWithOwner",
            "--jq",
            ".nameWithOwner",
        ])
        .output()
    else {
        return slug.to_string();
    };
    if !out.status.success() {
        return slug.to_string();
    }
    let resolved = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if resolved.split('/').count() == 2
        && !resolved.contains(char::is_whitespace)
        && !resolved.starts_with('/')
        && !resolved.ends_with('/')
    {
        resolved
    } else {
        slug.to_string()
    }
}

fn fetch_open_pr_titles(slug: &str) -> Vec<String> {
    let Ok(out) = Command::new("gh")
        .args([
            "pr",
            "list",
            "--repo",
            slug,
            "--state",
            "open",
            "--limit",
            "30",
            "--json",
            "number,title",
        ])
        .output()
    else {
        return Vec::new();
    };
    if !out.status.success() {
        return Vec::new();
    }
    parse_pr_list_json(&String::from_utf8_lossy(&out.stdout))
}

fn is_generic_stem(s: &str) -> bool {
    matches!(
        s.to_ascii_lowercase().as_str(),
        "mod" | "lib" | "main" | "index" | "utils" | "util" | "common" | "types" | "error" | "src"
    )
}

fn is_generic_symbol(s: &str) -> bool {
    let lower = s.to_ascii_lowercase();
    s.len() < 4
        || matches!(
            lower.as_str(),
            "new"
                | "from"
                | "into"
                | "default"
                | "test"
                | "tests"
                | "none"
                | "unknown"
                | "impl"
                | "next"
                | "iter"
                | "get"
                | "set"
                | "add"
                | "put"
                | "del"
                | "delete"
                | "push"
                | "pop"
                | "run"
                | "call"
                | "parse"
                | "read"
                | "write"
                | "send"
                | "recv"
                | "drop"
                | "clone"
                | "close"
                | "open"
                | "init"
                | "build"
                | "check"
                | "len"
                | "fmt"
                | "remove"
                | "insert"
        )
        || (s.starts_with('L') && s[1..].chars().all(|c| c.is_ascii_digit() || c == '-'))
}

fn clean_ident_segment(seg: &str) -> &str {
    let no_generic = seg.split('<').next().unwrap_or(seg);
    no_generic.trim_matches(|c: char| !c.is_alphanumeric() && c != '_')
}

fn extract_candidate_symbol(raw: &str) -> Option<&str> {
    let trimmed = raw.trim_matches(|c: char| !c.is_alphanumeric() && c != '_');
    let (parent, leaf) = if let Some((p, l)) = trimmed.rsplit_once("::") {
        (Some(p.rsplit("::").next().unwrap_or(p)), l)
    } else if let Some((p, l)) = trimmed.rsplit_once('.') {
        (Some(p.rsplit('.').next().unwrap_or(p)), l)
    } else {
        (None, trimmed)
    };
    let leaf = clean_ident_segment(leaf);
    if !is_generic_symbol(leaf) {
        return Some(leaf);
    }
    parent
        .map(clean_ident_segment)
        .filter(|p| !is_generic_symbol(p))
}

fn snake_to_camel(s: &str) -> Option<String> {
    if !s.contains('_') {
        return None;
    }
    let mut out = String::with_capacity(s.len());
    let mut upper_next = false;
    for ch in s.chars() {
        if ch == '_' {
            if !out.is_empty() {
                upper_next = true;
            }
        } else if upper_next {
            out.push(ch.to_ascii_uppercase());
            upper_next = false;
        } else {
            out.push(ch);
        }
    }
    if out.is_empty() || out.eq_ignore_ascii_case(s) {
        None
    } else {
        Some(out)
    }
}

pub fn candidate_dupe_search_query(rel_file: &str, summary: &str) -> Option<String> {
    let path = Path::new(rel_file);
    let is_js_ts = path.extension().and_then(|e| e.to_str()).is_some_and(|e| {
        matches!(
            e.to_ascii_lowercase().as_str(),
            "ts" | "tsx" | "mts" | "cts" | "js" | "jsx" | "mjs" | "cjs"
        )
    });
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !is_generic_stem(s))
        .or_else(|| {
            path.parent()
                .and_then(|p| p.file_name())
                .and_then(|s| s.to_str())
                .filter(|s| !is_generic_stem(s))
        })
        .or_else(|| {
            path.parent()
                .and_then(|p| p.parent())
                .and_then(|p| p.file_name())
                .and_then(|s| s.to_str())
                .filter(|s| !is_generic_stem(s))
        });

    let sym = summary
        .split(" c=")
        .nth(1)
        .and_then(|after| after.split_whitespace().nth(1))
        .and_then(extract_candidate_symbol);

    let mut terms: Vec<String> = Vec::new();
    if let Some(sy) = sym {
        terms.push(sy.to_string());
        if is_js_ts && let Some(camel) = snake_to_camel(sy) {
            terms.push(camel);
        }
    }
    if let Some(st) = stem {
        if !terms.iter().any(|t| t.eq_ignore_ascii_case(st)) {
            terms.push(st.to_string());
        }
        if is_js_ts
            && let Some(camel) = snake_to_camel(st)
            && !is_generic_stem(&camel)
            && !terms.iter().any(|t| t.eq_ignore_ascii_case(&camel))
        {
            terms.push(camel);
        }
    }
    if terms.is_empty() {
        None
    } else {
        Some(terms.join(" OR "))
    }
}

fn fetch_candidate_dupe_prs(slug: &str, query: &str) -> Vec<String> {
    let Ok(out) = Command::new("gh")
        .args([
            "pr",
            "list",
            "--repo",
            slug,
            "--state",
            "all",
            "--limit",
            "8",
            "--search",
            query,
            "--json",
            "number,state,title",
        ])
        .output()
    else {
        return Vec::new();
    };
    if !out.status.success() {
        return Vec::new();
    }
    parse_pr_list_json(&String::from_utf8_lossy(&out.stdout))
}

pub fn fetch_remote_policy_docs(slug: &str, policy_rep: &mut policy::PolicyReport) {
    const REMOTE_CANDIDATES: &[&str] = &[
        "CONTRIBUTING.md",
        "docs/CONTRIBUTING.md",
        "docs/contributing.md",
        "AI_POLICY.md",
        "AGENTS.md",
    ];
    for &rel in REMOTE_CANDIDATES {
        let already_scanned = policy_rep
            .files_scanned
            .iter()
            .any(|f| f.replace('\\', "/").eq_ignore_ascii_case(rel));
        if already_scanned {
            continue;
        }
        let endpoint = format!("repos/{slug}/contents/{rel}");
        let Ok(out) = Command::new("gh")
            .args([
                "api",
                &endpoint,
                "-H",
                "Accept: application/vnd.github.raw+json",
            ])
            .output()
        else {
            continue;
        };
        if !out.status.success() || out.stdout.is_empty() {
            continue;
        }
        let content = String::from_utf8_lossy(&out.stdout);
        policy::audit_remote_doc(policy_rep, &format!("remote:{rel}"), &content);
        if matches!(
            policy_rep.eligibility,
            policy::Eligibility::HardBlocked | policy::Eligibility::HumanDescOnly
        ) {
            break;
        }
    }
}

/// Extract matching policy filenames from a GitHub `/contents` JSON array listing.
fn matching_org_policy_files(listing_json: &str) -> Vec<String> {
    const TARGETS: &[&str] = &[
        "contributing.md",
        "contributing.rst",
        "ai_policy.md",
        "llm_policy.md",
        "ai_usage_policy.md",
        "agents.md",
        "claude.md",
    ];
    let mut found = Vec::new();
    let mut rest = listing_json;
    while let Some(pos) = rest.find("\"name\":") {
        let slice = &rest[pos..];
        if let Some(name) = json::extract_str_field(slice, "name") {
            let lower = name.to_ascii_lowercase();
            if TARGETS.contains(&lower.as_str())
                && !found.iter().any(|f: &String| f.eq_ignore_ascii_case(&name))
            {
                found.push(name);
            }
        }
        rest = &rest[pos + "\"name\":".len()..];
    }
    found
}

/// Inspects organization-level `<owner>/.github` (and `<owner>/organization` when referenced via
/// `check_org_wide_policy_repo`, e.g. `image-rs/image` -> `image-rs/organization/CONTRIBUTING.md`)
/// so repos that inherit org-wide AI policies without a local policy are caught before any swarm runs.
pub fn fetch_org_policy_docs(slug: &str, policy_rep: &mut policy::PolicyReport) {
    let Some((owner, _)) = slug.split_once('/') else {
        return;
    };
    if owner.is_empty()
        || !owner
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
    {
        return;
    }

    let check_org_repo = policy_rep
        .test_hints
        .iter()
        .any(|h| h == "check_org_wide_policy_repo");
    let mut org_repos: Vec<(&str, &[&str])> = vec![(".github", &["", ".github/"])];
    if check_org_repo {
        org_repos.push(("organization", &[""]));
    }

    for (org_repo, prefixes) in org_repos {
        for &dir_prefix in prefixes {
            let list_ep = if dir_prefix.is_empty() {
                format!("repos/{owner}/{org_repo}/contents")
            } else {
                format!("repos/{owner}/{org_repo}/contents/.github")
            };
            let Ok(list_out) = Command::new("gh").args(["api", &list_ep]).output() else {
                return;
            };
            if !list_out.status.success() || list_out.stdout.is_empty() {
                if dir_prefix.is_empty() {
                    break;
                }
                continue;
            }
            let listing = String::from_utf8_lossy(&list_out.stdout);
            for fname in matching_org_policy_files(&listing) {
                let rel = format!("{dir_prefix}{fname}");
                let ep = format!("repos/{owner}/{org_repo}/contents/{rel}");
                let Ok(out) = Command::new("gh")
                    .args(["api", &ep, "-H", "Accept: application/vnd.github.raw+json"])
                    .output()
                else {
                    continue;
                };
                if !out.status.success() || out.stdout.is_empty() {
                    continue;
                }
                let content = String::from_utf8_lossy(&out.stdout);
                policy::audit_remote_doc(
                    policy_rep,
                    &format!("org:{owner}/{org_repo}/{rel}"),
                    &content,
                );
                if matches!(
                    policy_rep.eligibility,
                    policy::Eligibility::HardBlocked | policy::Eligibility::HumanDescOnly
                ) {
                    return;
                }
            }
        }
    }
}

/// Count `(open_sampled, external_open)` from `gh api repos/<slug>/pulls?state=open&per_page=10 --jq "[.[] | {author_association}]"`.
pub fn parse_pr_openness_json(raw: &str) -> (usize, usize) {
    let mut sampled = 0usize;
    let mut external = 0usize;
    for key in ["author_association", "authorAssociation"] {
        let needle = format!("\"{key}\":");
        let mut rest = raw;
        while let Some(pos) = rest.find(&needle) {
            let slice = &rest[pos..];
            if let Some(assoc) = json::extract_str_field(slice, key) {
                sampled += 1;
                if matches!(
                    assoc.as_str(),
                    "NONE" | "FIRST_TIME_CONTRIBUTOR" | "CONTRIBUTOR" | "FIRST_TIMER"
                ) {
                    external += 1;
                }
            }
            rest = &rest[pos + needle.len()..];
        }
        if sampled > 0 {
            break;
        }
    }
    (sampled, external)
}

/// Checks whether the repository currently has open external PRs and records a non-blocking advisory hint
/// when 0 open PRs or only maintainer/member PRs exist (e.g. repos with `CreatePullRequest` restrictions).
pub fn check_pr_openness(slug: &str, policy_rep: &mut policy::PolicyReport) {
    let endpoint = format!("repos/{slug}/pulls?state=open&per_page=10");
    let Ok(out) = Command::new("gh")
        .args(["api", &endpoint, "--jq", "[.[] | {author_association}]"])
        .output()
    else {
        return;
    };
    if !out.status.success() {
        return;
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let trimmed = text.trim();
    if !trimmed.starts_with('[') {
        return;
    }
    let (sampled, external) = parse_pr_openness_json(trimmed);
    let hint = if sampled == 0 {
        Some("no_open_prs_check_pr_restrictions")
    } else if external == 0 {
        Some("no_external_open_prs_check_pr_restrictions")
    } else {
        None
    };
    if let Some(h) = hint
        && !policy_rep.test_hints.iter().any(|x| x == h)
    {
        policy_rep.test_hints.push(h.to_string());
    }
}

fn is_autoclose_anti_automation_label(label: &str) -> bool {
    matches!(
        label.trim().to_ascii_lowercase().as_str(),
        "auto-closed"
            | "ai-slop"
            | "maybe-automated"
            | "maybe automated"
            | "maybe-ai"
            | "bot-closed"
            | "automated-pr"
            | "slop"
    )
}

/// Count unmerged closed PRs carrying an anti-automation auto-close label from
/// `gh api repos/<slug>/pulls?state=closed&per_page=10 --jq "[.[] | select(.merged_at == null) | {labels: [.labels[].name]}]"`.
pub fn count_autoclose_labeled_prs(raw: &str) -> usize {
    let mut hits = 0usize;
    let needle = "\"labels\":[";
    let mut rest = raw;
    while let Some(pos) = rest.find(needle) {
        let after = &rest[pos + needle.len()..];
        let bytes = after.as_bytes();
        let mut i = 0usize;
        let mut pr_matched = false;
        while i < bytes.len() {
            match bytes[i] {
                b']' => {
                    i += 1;
                    break;
                }
                b'"' => {
                    i += 1;
                    let mut val = String::new();
                    let mut esc = false;
                    while i < bytes.len() {
                        let b = bytes[i];
                        i += 1;
                        if esc {
                            val.push(b as char);
                            esc = false;
                        } else if b == b'\\' {
                            esc = true;
                        } else if b == b'"' {
                            break;
                        } else {
                            val.push(b as char);
                        }
                    }
                    if is_autoclose_anti_automation_label(&val) {
                        pr_matched = true;
                    }
                }
                _ => i += 1,
            }
        }
        if pr_matched {
            hits += 1;
        }
        rest = &after[i..];
    }
    hits
}

/// Detects undocumented anti-automation auto-close bots (e.g. repos that label closed external PRs
/// `auto-closed` / `ai-slop` without stating a ban in `CONTRIBUTING.md` or `AGENTS.md`).
pub fn check_autoclose_bot(slug: &str, policy_rep: &mut policy::PolicyReport) {
    let endpoint = format!("repos/{slug}/pulls?state=closed&per_page=10");
    let Ok(out) = Command::new("gh")
        .args([
            "api",
            &endpoint,
            "--jq",
            "[.[] | select(.merged_at == null) | {labels: [.labels[].name]}]",
        ])
        .output()
    else {
        return;
    };
    if !out.status.success() {
        return;
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let trimmed = text.trim();
    if !trimmed.starts_with('[') {
        return;
    }
    let hits = count_autoclose_labeled_prs(trimmed);
    if hits >= 2 {
        if !policy_rep
            .test_hints
            .iter()
            .any(|x| x == "autoclose_bot_detected")
        {
            policy_rep.test_hints.push("autoclose_bot_detected".into());
        }
        policy_rep.matched_rules.push(format!(
            "HARD_BLOCK [github:closed_prs] {hits} recent unmerged PRs carry auto-close/anti-automation labels"
        ));
        policy_rep.eligibility = policy::Eligibility::HardBlocked;
    }
}

fn fetch_g7_file_commits(slug: &str, rel_file: &str) -> Vec<String> {
    let endpoint = format!("repos/{slug}/commits?path={rel_file}&per_page=4");
    let Ok(out) = Command::new("gh").args(["api", &endpoint]).output() else {
        return Vec::new();
    };
    if !out.status.success() {
        return Vec::new();
    }
    let text = String::from_utf8_lossy(&out.stdout);
    let mut commits = Vec::new();
    for chunk in text.split("\"sha\":\"").skip(1) {
        let sha: String = chunk.chars().take(8).collect();
        let msg = json::extract_str_field(chunk, "message")
            .unwrap_or_default()
            .lines()
            .next()
            .unwrap_or("")
            .to_string();
        if !sha.is_empty() && !msg.is_empty() {
            commits.push(format!("{sha} {msg}"));
        }
        if commits.len() >= 4 {
            break;
        }
    }
    commits
}

/// Convert falsified candidates into zero-noise SARIF 2.1.0 (dropping `KILLED_FP` while
/// preserving any un-falsified tail candidates beyond `max_candidates` as `DEEPBUG-CONSENSUS`).
pub fn falsified_to_sarif(
    slug: &str,
    rep: &falsify::FalsifyReport,
    all_candidates: &[ConsensusCandidate],
) -> String {
    let mut results = Vec::new();
    for (idx, e) in rep.entries.iter().enumerate() {
        if e.verdict == FalsifyVerdict::KilledFp {
            continue;
        }
        let (rule_id, level) = match e.verdict {
            FalsifyVerdict::ConfirmedBug => ("DEEPBUG-CONFIRMED", "error"),
            FalsifyVerdict::NeedsManualReview => ("DEEPBUG-CONSENSUS", "warning"),
            FalsifyVerdict::KilledFp => continue,
        };
        let msg = format!(
            "[{} votes={} conf={} falsifier_conf={} shard={}] {} | Falsifier: {}",
            e.verdict.as_str(),
            e.votes,
            e.max_conf,
            e.confidence,
            e.shard,
            e.summary,
            e.reason
        );
        results.push(format!(
            "{{\"ruleId\":{},\"level\":{},\"message\":{{\"text\":{}}},\"locations\":[{{\"physicalLocation\":{{\"artifactLocation\":{{\"uri\":{}}},\"region\":{{\"startLine\":{}}}}}}}],\"partialFingerprints\":{{\"primaryLocationLineHash\":{}}}}}",
            json::escape_str(rule_id),
            json::escape_str(level),
            json::escape_str(&msg),
            json::escape_str(&e.file),
            e.line.max(1),
            json::escape_str(&format!("{slug}:{}:{}:{idx}", e.file, e.line))
        ));
    }
    for (offset, c) in all_candidates.iter().skip(rep.entries.len()).enumerate() {
        let idx = rep.entries.len() + offset;
        let msg = format!(
            "[UNFALSIFIED_CAP votes={} max_conf={} shard={}] {}",
            c.votes, c.max_conf, c.shard, c.summary
        );
        results.push(format!(
            "{{\"ruleId\":\"DEEPBUG-CONSENSUS\",\"level\":\"warning\",\"message\":{{\"text\":{}}},\"locations\":[{{\"physicalLocation\":{{\"artifactLocation\":{{\"uri\":{}}}}}}}],\"partialFingerprints\":{{\"primaryLocationLineHash\":{}}}}}",
            json::escape_str(&msg),
            json::escape_str(&c.file),
            json::escape_str(&format!("{slug}:{}:{idx}", c.file))
        ));
    }
    format!(
        "{{\"$schema\":\"https://json.schemastore.org/sarif-2.1.0.json\",\"version\":\"2.1.0\",\"runs\":[{{\"tool\":{{\"driver\":{{\"name\":\"deepbug\",\"version\":\"{}\",\"informationUri\":\"https://github.com/wndi1130-dot/deepbug\",\"rules\":[{{\"id\":\"DEEPBUG-CONFIRMED\",\"shortDescription\":{{\"text\":\"8-Gate Alibi-D4 confirmed defect candidate\"}}}},{{\"id\":\"DEEPBUG-CONSENSUS\",\"shortDescription\":{{\"text\":\"Cross-family multi-model consensus defect candidate\"}}}}]}}}},\"results\":[{}]}}]}}",
        env!("CARGO_PKG_VERSION"),
        results.join(",")
    )
}

fn sanitize_model_filename(label: &str) -> String {
    let s: String = label
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                c.to_ascii_lowercase()
            } else {
                '_'
            }
        })
        .collect();
    let trimmed = s.trim_matches('_');
    if trimmed.is_empty() {
        "model".to_string()
    } else {
        trimmed.chars().take(48).collect()
    }
}

pub fn run_hunt(cfg: &HuntConfig) -> Result<String, String> {
    fs::create_dir_all(&cfg.out_dir).map_err(|e| format!("create out_dir: {e}"))?;
    let trail_path = cfg.out_dir.join("decision_trail.tsv");
    let trail = DecisionTrail::new(&trail_path);

    let effective_slug = if cfg.check_github {
        resolve_canonical_slug(&cfg.slug)
    } else {
        cfg.slug.clone()
    };

    // Stage 0: Policy & Anti-Slop Eligibility Gate
    let t0 = Instant::now();
    let mut policy_rep = policy::audit_repo(&cfg.repo_dir);
    if cfg.check_github
        && !matches!(
            policy_rep.eligibility,
            policy::Eligibility::HardBlocked | policy::Eligibility::HumanDescOnly
        )
    {
        if policy_rep.is_sparse_checkout {
            fetch_remote_policy_docs(&effective_slug, &mut policy_rep);
        }
        if !matches!(
            policy_rep.eligibility,
            policy::Eligibility::HardBlocked | policy::Eligibility::HumanDescOnly
        ) {
            fetch_org_policy_docs(&effective_slug, &mut policy_rep);
        }
        if !matches!(
            policy_rep.eligibility,
            policy::Eligibility::HardBlocked | policy::Eligibility::HumanDescOnly
        ) {
            check_pr_openness(&effective_slug, &mut policy_rep);
            check_autoclose_bot(&effective_slug, &mut policy_rep);
        }
    }
    let policy_json = policy::report_to_json(&policy_rep);
    let policy_path = cfg.out_dir.join("policy.json");
    fs::write(&policy_path, format!("{policy_json}\n")).map_err(|e| e.to_string())?;
    let _ = trail.append(
        "stage0_policy",
        policy_rep.eligibility.as_str(),
        policy_rep
            .matched_rules
            .first()
            .map(String::as_str)
            .unwrap_or("no blocking policy rules matched"),
        &effective_slug,
        if matches!(
            policy_rep.eligibility,
            policy::Eligibility::HardBlocked | policy::Eligibility::HumanDescOnly
        ) {
            "ABORT"
        } else {
            "PASS"
        },
        t0.elapsed().as_millis() as u64,
    );

    if matches!(
        policy_rep.eligibility,
        policy::Eligibility::HardBlocked | policy::Eligibility::HumanDescOnly
    ) {
        return Ok(format!(
            "{{\"status\":\"aborted_by_policy\",\"slug\":{},\"eligibility\":{},\"policy_file\":{},\"decision_trail\":{}}}",
            json::escape_str(&effective_slug),
            json::escape_str(policy_rep.eligibility.as_str()),
            json::escape_str(&policy_path.display().to_string()),
            json::escape_str(&trail_path.display().to_string()),
        ));
    }

    // Stage 1: Neuro-Symbolic Context-Enriched Slicing
    let t1 = Instant::now();
    let shards_path = cfg.out_dir.join("shards.jsonl");
    let stats = slicer::generate_shards_with_options(
        &cfg.repo_dir,
        &effective_slug,
        &shards_path,
        SliceOptions {
            max_shards: cfg.max_shards,
            raw_baseline: cfg.raw_baseline,
            inject_contracts: !cfg.raw_baseline,
            math_lift: false,
        },
    )?;
    let _ = trail.append(
        "stage1_slice",
        if cfg.raw_baseline {
            "RAW_SLICE"
        } else {
            "NEURO_SYMBOLIC"
        },
        &format!(
            "files={} symbols={} callees={} callsites={}",
            stats.files_indexed,
            stats.symbols_indexed,
            stats.shards_with_callees,
            stats.shards_with_callsites
        ),
        &shards_path.display().to_string(),
        if stats.shards_written > 0 {
            "OK"
        } else {
            "EMPTY"
        },
        t1.elapsed().as_millis() as u64,
    );
    if stats.shards_written == 0 {
        return Err(format!(
            "0 shards generated for {} (indexed {} files, {} symbols); verify repository checkout or supported source extensions",
            effective_slug, stats.files_indexed, stats.symbols_indexed
        ));
    }

    if cfg.dry_run {
        return Ok(format!(
            "{{\"status\":\"dry_run_ok\",\"slug\":{},\"eligibility\":{},\"files_indexed\":{},\"symbols_indexed\":{},\"shards_written\":{},\"shards_with_callees\":{},\"shards_with_callsites\":{},\"shards_file\":{},\"decision_trail\":{}}}",
            json::escape_str(&effective_slug),
            json::escape_str(policy_rep.eligibility.as_str()),
            stats.files_indexed,
            stats.symbols_indexed,
            stats.shards_written,
            stats.shards_with_callees,
            stats.shards_with_callsites,
            json::escape_str(&shards_path.display().to_string()),
            json::escape_str(&trail_path.display().to_string()),
        ));
    }

    // Stage 2: Parallel Open-Weight Swarm Execution (Native OpenAI-compatible OR `ds-fast`)
    let t2 = Instant::now();
    let mut result_files: Vec<PathBuf> = Vec::new();
    let mut models_used: Vec<String> = Vec::new();

    match &cfg.backend {
        HuntBackend::DsFast { bin } => {
            let glm_out = cfg.out_dir.join("glm54_results.jsonl");
            let ds_out = cfg.out_dir.join("deepseek_results.jsonl");
            let root_str = cfg.repo_dir.display().to_string();

            let mut glm_child = Command::new(bin)
                .args([
                    "swarm",
                    "--tasks-file",
                    &shards_path.display().to_string(),
                    "--out",
                    &glm_out.display().to_string(),
                    "--cwd",
                    &root_str,
                    "--allow-root",
                    &root_str,
                    "--model",
                    "glm-5.4",
                    "--effort",
                    "max",
                    "--max-tokens",
                    "16384",
                    "--no-tools",
                    "--timeout",
                    "600",
                    "--resume",
                ])
                .spawn()
                .map_err(|e| format!("failed to spawn glm-5.4 swarm: {e}"))?;

            let mut ds_child = Command::new(bin)
                .args([
                    "swarm",
                    "--tasks-file",
                    &shards_path.display().to_string(),
                    "--out",
                    &ds_out.display().to_string(),
                    "--cwd",
                    &root_str,
                    "--allow-root",
                    &root_str,
                    "--model",
                    "flash",
                    "--effort",
                    "high",
                    "--max-tokens",
                    "8192",
                    "--no-tools",
                    "--timeout",
                    "600",
                    "--resume",
                ])
                .spawn()
                .map_err(|e| format!("failed to spawn deepseek swarm: {e}"))?;

            let glm_status = glm_child.wait().map_err(|e| e.to_string())?;
            let ds_status = ds_child.wait().map_err(|e| e.to_string())?;
            if !glm_status.success() || !ds_status.success() {
                return Err(format!(
                    "swarm exited non-zero: glm={glm_status}, deepseek={ds_status}"
                ));
            }
            result_files.push(glm_out);
            result_files.push(ds_out);
            models_used.push("glm-5.4 (max 16k)".into());
            models_used.push("deepseek-1214 (high 8k)".into());
        }
        HuntBackend::OpenAi { primary, secondary } => {
            let p_out = cfg.out_dir.join(format!(
                "{}_results.jsonl",
                sanitize_model_filename(&primary.model)
            ));
            models_used.push(format!("{}:{}", primary.provider_name, primary.model));

            if let Some(sec) = secondary {
                let s_name = {
                    let base = sanitize_model_filename(&sec.model);
                    if base == sanitize_model_filename(&primary.model) {
                        format!("{base}_b")
                    } else {
                        base
                    }
                };
                let s_out = cfg.out_dir.join(format!("{s_name}_results.jsonl"));
                models_used.push(format!("{}:{}", sec.provider_name, sec.model));

                let (r1, r2) = std::thread::scope(|s| {
                    let h1 =
                        s.spawn(|| provider::run_openai_swarm(primary, &shards_path, &p_out, true));
                    let h2 =
                        s.spawn(|| provider::run_openai_swarm(sec, &shards_path, &s_out, true));
                    (
                        h1.join()
                            .unwrap_or_else(|_| Err("primary swarm thread panicked".into())),
                        h2.join()
                            .unwrap_or_else(|_| Err("secondary swarm thread panicked".into())),
                    )
                });
                let st1 = r1?;
                let st2 = r2?;
                if st1.ok == 0 && st2.ok == 0 {
                    return Err("all open-weight swarm shards failed on both models".into());
                }
                result_files.push(p_out);
                result_files.push(s_out);
            } else {
                let st = provider::run_openai_swarm(primary, &shards_path, &p_out, true)?;
                if st.ok == 0 {
                    return Err(format!(
                        "all {} shards failed on {}:{}",
                        st.total, primary.provider_name, primary.model
                    ));
                }
                result_files.push(p_out);
            }
        }
    }
    let _ = trail.append(
        "stage2_swarm",
        "COMPLETED",
        &format!("models={}", models_used.join(" x ")),
        &format!("shards={}", stats.shards_written),
        "OK",
        t2.elapsed().as_millis() as u64,
    );

    // Stage 3A: Cross-Family Consensus
    let t3 = Instant::now();
    let result_refs: Vec<&Path> = result_files.iter().map(PathBuf::as_path).collect();
    let consensus_json = pipeline::summarize_consensus(&result_refs)?;
    let consensus_path = cfg.out_dir.join("consensus.json");
    fs::write(&consensus_path, format!("{consensus_json}\n")).map_err(|e| e.to_string())?;
    let candidates = parse_top_candidates(&consensus_json);
    let both_count = candidates.iter().filter(|c| c.votes >= 2).count();
    let _ = trail.append(
        "stage3_consensus",
        "RANKED",
        &format!(
            "candidates={} multi_model_both={both_count}",
            candidates.len()
        ),
        &consensus_path.display().to_string(),
        "OK",
        t3.elapsed().as_millis() as u64,
    );

    // Stage 3B: Optional Automated 8-Gate Alibi-D4 Falsifier
    let mut falsify_report: Option<falsify::FalsifyReport> = None;
    let mut falsified_path_str = String::new();
    if cfg.run_falsifier && !candidates.is_empty() {
        let f_backend = match &cfg.backend {
            HuntBackend::DsFast { bin } => FalsifyBackend::DsFast {
                bin: bin.clone(),
                model: cfg
                    .falsifier_model
                    .clone()
                    .unwrap_or_else(|| "flash".to_string()),
            },
            HuntBackend::OpenAi { primary, secondary } => {
                let mut fcfg = secondary
                    .as_deref()
                    .cloned()
                    .unwrap_or_else(|| (**primary).clone());
                if let Some(ref fm) = cfg.falsifier_model {
                    fcfg.model = fm.clone();
                }
                fcfg.max_tokens = fcfg.max_tokens.min(2048);
                FalsifyBackend::OpenAi(Box::new(fcfg))
            }
        };
        let fopts = FalsifyOptions {
            repo_dir: cfg.repo_dir.clone(),
            max_candidates: 10,
            strip_comments: true,
            backend: f_backend,
            trail_path: Some(trail_path.clone()),
        };
        let frep = falsify::falsify_candidates(&candidates, &fopts)?;
        let fpath = cfg.out_dir.join("falsified.json");
        fs::write(&fpath, format!("{}\n", falsify::report_to_json(&frep)))
            .map_err(|e| e.to_string())?;
        falsified_path_str = fpath.display().to_string();
        falsify_report = Some(frep);
    }

    // Stage 5: SARIF 2.1.0 + Markdown + Self-Contained HTML Dashboard
    let sarif_json = match &falsify_report {
        Some(frep) => falsified_to_sarif(&effective_slug, frep, &candidates),
        None => consensus_to_sarif(&effective_slug, &consensus_json),
    };
    let sarif_path = cfg.out_dir.join("report.sarif");
    fs::write(&sarif_path, format!("{sarif_json}\n")).map_err(|e| e.to_string())?;

    let hints_line = if policy_rep.test_hints.is_empty() {
        String::new()
    } else {
        format!(
            "- **Policy / PR Hints**: `{}`\n",
            policy_rep.test_hints.join("`, `")
        )
    };
    let falsify_line = match &falsify_report {
        Some(frep) => format!(
            "- **Stage 3 8-Gate Falsifier ({})**: `{}` confirmed, `{}` FP killed, `{}` needs review\n",
            frep.verifier_label, frep.confirmed, frep.killed_fp, frep.needs_review
        ),
        None => String::new(),
    };
    let mut md = format!(
        "# deepbug v{} Hunt Report — {}\n\n\
         - **Policy Eligibility**: `{}`\n\
         - **Models**: `{}`\n\
         {}\
         {}\
         - **Indexed**: {} files, {} symbols -> {} shards (callees: {}, call-sites: {})\n\
         - **Top Candidates**: {}\n\n",
        env!("CARGO_PKG_VERSION"),
        effective_slug,
        policy_rep.eligibility.as_str(),
        models_used.join(" x "),
        hints_line,
        falsify_line,
        stats.files_indexed,
        stats.symbols_indexed,
        stats.shards_written,
        stats.shards_with_callees,
        stats.shards_with_callsites,
        candidates.len()
    );

    if cfg.check_github {
        let open_prs = fetch_open_pr_titles(&effective_slug);
        md.push_str(&format!(
            "## Open Upstream PRs (Dupe-PR Gate, {})\n",
            open_prs.len()
        ));
        for pr in open_prs.iter().take(15) {
            md.push_str(&format!("- {pr}\n"));
        }
        md.push('\n');
    }

    md.push_str("## Ranked Candidates\n\n");
    for (i, c) in candidates.iter().enumerate() {
        md.push_str(&format!(
            "### {}. `{}` (votes={}, max_conf={}, shard=`{}`)\n{}\n",
            i + 1,
            c.file,
            c.votes,
            c.max_conf,
            c.shard,
            c.summary
        ));
        if let Some(ref frep) = falsify_report
            && let Some(fe) = frep.entries.get(i)
        {
            md.push_str(&format!(
                "- **8-Gate Alibi D4 Verdict**: `{}` (failed_gate=`{}`, conf={}) — {}\n",
                fe.verdict.as_str(),
                fe.failed_gate,
                fe.confidence,
                fe.reason
            ));
        }
        if cfg.check_github && !c.file.is_empty() && i < 8 {
            if let Some(q) = candidate_dupe_search_query(&c.file, &c.summary) {
                let matches = fetch_candidate_dupe_prs(&effective_slug, &q);
                if matches.is_empty() {
                    md.push_str(&format!("- **Dupe-PR Search (`{q}`)**: 0 matching PRs\n"));
                } else {
                    md.push_str(&format!(
                        "- **Dupe-PR Search (`{q}`) — CHECK BEFORE FIXING**:\n"
                    ));
                    for pr in matches.iter().take(5) {
                        md.push_str(&format!("  - {pr}\n"));
                    }
                }
            }
            if i < 6 {
                let commits = fetch_g7_file_commits(&effective_slug, &c.file);
                if !commits.is_empty() {
                    md.push_str("- **G7 Recent File Commits**:\n");
                    for cm in commits {
                        md.push_str(&format!("  - `{cm}`\n"));
                    }
                }
            }
        }
        md.push('\n');
    }

    let md_path = cfg.out_dir.join("report.md");
    fs::write(&md_path, md).map_err(|e| e.to_string())?;

    let mut html_path_str = String::new();
    if cfg.emit_html {
        let html_path = cfg.out_dir.join("report.html");
        let trail_rows = autopilot::load_trail_rows(&trail_path);
        let repro_cmd = format!(
            "deepbug hunt <repo_dir> --slug {effective_slug} --max-shards {}",
            cfg.max_shards
        );
        report::write_html_report(
            &html_path,
            &HtmlReportInput {
                slug: &effective_slug,
                eligibility: policy_rep.eligibility.as_str(),
                files_indexed: stats.files_indexed,
                symbols_indexed: stats.symbols_indexed,
                shards_written: stats.shards_written,
                shards_with_callees: stats.shards_with_callees,
                shards_with_callsites: stats.shards_with_callsites,
                models_used: &models_used,
                candidates: &candidates,
                falsify: falsify_report.as_ref(),
                trail_rows: &trail_rows,
                repro_command: &repro_cmd,
            },
        )?;
        html_path_str = html_path.display().to_string();
    }

    let _ = trail.append(
        "stage5_report",
        "EMITTED",
        &format!("sarif+md+html(={})", cfg.emit_html),
        &sarif_path.display().to_string(),
        "OK",
        0,
    );

    Ok(format!(
        "{{\"status\":\"ok\",\"slug\":{},\"eligibility\":{},\"models\":{},\"candidates\":{},\"falsified_confirmed\":{},\"falsified_killed\":{},\"consensus_file\":{},\"falsified_file\":{},\"sarif_file\":{},\"report_md\":{},\"report_html\":{},\"decision_trail\":{}}}",
        json::escape_str(&effective_slug),
        json::escape_str(policy_rep.eligibility.as_str()),
        json::str_array(&models_used),
        candidates.len(),
        falsify_report.as_ref().map_or(0, |f| f.confirmed),
        falsify_report.as_ref().map_or(0, |f| f.killed_fp),
        json::escape_str(&consensus_path.display().to_string()),
        json::escape_str(&falsified_path_str),
        json::escape_str(&sarif_path.display().to_string()),
        json::escape_str(&md_path.display().to_string()),
        json::escape_str(&html_path_str),
        json::escape_str(&trail_path.display().to_string()),
    ))
}

pub fn export_sarif_from_results(
    slug: &str,
    result_paths: &[&Path],
    out_sarif: &Path,
) -> Result<String, String> {
    let consensus = pipeline::summarize_consensus(result_paths)?;
    let sarif = consensus_to_sarif(slug, &consensus);
    if let Some(parent) = out_sarif.parent() {
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    fs::write(out_sarif, format!("{sarif}\n")).map_err(|e| e.to_string())?;
    Ok(format!(
        "{{\"status\":\"ok\",\"slug\":{},\"sarif_file\":{}}}",
        json::escape_str(slug),
        json::escape_str(&out_sarif.display().to_string())
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn tmp_dir(tag: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let d = std::env::temp_dir().join(format!("deepbug-hunt-{tag}-{nanos}"));
        fs::create_dir_all(&d).unwrap();
        d
    }

    #[test]
    fn hunt_aborts_immediately_on_hard_blocked_repo() {
        let repo = tmp_dir("blocked-repo");
        let out = tmp_dir("blocked-out");
        fs::write(
            repo.join("AGENTS.md"),
            "Never create issues, PRs, or comments.\n",
        )
        .unwrap();
        let cfg = HuntConfig {
            repo_dir: repo.clone(),
            slug: "org/blocked".into(),
            out_dir: out.clone(),
            max_shards: 5,
            backend: HuntBackend::DsFast {
                bin: PathBuf::from("ds-fast.exe"),
            },
            dry_run: true,
            check_github: false,
            run_falsifier: false,
            falsifier_model: None,
            emit_html: true,
            raw_baseline: false,
        };
        let res = run_hunt(&cfg).unwrap();
        assert!(res.contains("\"status\":\"aborted_by_policy\""));
        assert!(!out.join("shards.jsonl").exists());
        let _ = fs::remove_dir_all(&repo);
        let _ = fs::remove_dir_all(&out);
    }

    #[test]
    fn sarif_export_emits_valid_2_1_0_structure() {
        let consensus = r#"{"models_compared":2,"multi_model_consensus":1,"per_model":[],"top_candidates":[{"votes":2,"max_conf":9,"shard":"s-001","file":"src/main.rs","models":["glm","ds"],"details":["[glm c=9 run L10] stderr pipe deadlock"]}]}"#;
        let sarif = consensus_to_sarif("dandavison/delta", consensus);
        assert!(sarif.contains("\"version\":\"2.1.0\""));
        assert!(sarif.contains("\"ruleId\":\"DEEPBUG-CONSENSUS\""));
        assert!(sarif.contains("\"level\":\"error\""));
        assert!(sarif.contains("\"uri\":\"src/main.rs\""));
    }

    #[test]
    fn dupe_search_query_combines_symbol_and_non_generic_stem() {
        assert_eq!(
            candidate_dupe_search_query(
                "helix-core/src/editor_config.rs",
                "[glm54_results c=8 is_glob_relative L266-L268] offset bug"
            ),
            Some("is_glob_relative OR editor_config".into())
        );
        assert_eq!(
            candidate_dupe_search_query(
                "crates/lsp/src/lib.rs",
                "[glm54_results c=8 Backend::do_hover L263] range excludes start"
            ),
            Some("do_hover OR lsp".into())
        );
        assert_eq!(
            candidate_dupe_search_query(
                "src/decorations.rs",
                "[glm54_results c=9 LineNumberDecoration::generate L64] width capped"
            ),
            Some("generate OR decorations".into())
        );
    }

    #[test]
    fn parse_pr_list_preserves_state_badges_for_closed_wontfix_prs() {
        let raw = r#"[{"number":24449,"state":"CLOSED","title":"fix(license): handle non-string license"},{"number":21050,"state":"OPEN","title":"reject OpenMetrics overflow"}]"#;
        let parsed = parse_pr_list_json(raw);
        assert_eq!(
            parsed,
            vec![
                "[CLOSED] #24449: fix(license): handle non-string license",
                "[OPEN] #21050: reject OpenMetrics overflow",
            ]
        );
    }

    #[test]
    fn remote_policy_doc_upgrades_sparse_wide_open_to_hard_blocked() {
        let repo = tmp_dir("sparse-remote");
        let mut rep = policy::audit_repo(&repo);
        assert_eq!(rep.eligibility, policy::Eligibility::WideOpen);
        policy::audit_remote_doc(
            &mut rep,
            "remote:docs/CONTRIBUTING.md",
            "## Issues instead of Pull Requests\nPull requests are limited to maintainers.\n",
        );
        assert_eq!(rep.eligibility, policy::Eligibility::HardBlocked);
        assert!(
            rep.files_scanned
                .iter()
                .any(|f| f == "remote:docs/CONTRIBUTING.md")
        );
        let _ = fs::remove_dir_all(&repo);
    }

    #[test]
    fn dupe_search_expands_snake_to_camel_for_ts() {
        assert_eq!(
            candidate_dupe_search_query(
                "packages/to-json-schema/src/converters/convertAction/convertAction.ts",
                "[glm54_results c=9 multiple_of L724] invalid requirement"
            ),
            Some("multiple_of OR multipleOf OR convertAction".into())
        );
        // Also expands snake_case file stems and .mts/.cts extensions
        assert_eq!(
            candidate_dupe_search_query(
                "packages/to-json-schema/src/converters/multiple_of.mts",
                "[glm54_results c=9 convert L724] invalid requirement"
            ),
            Some("convert OR multiple_of OR multipleOf".into())
        );
    }

    #[test]
    fn hunt_fails_fast_when_zero_shards_generated() {
        let repo = tmp_dir("empty-repo");
        let out = tmp_dir("empty-out");
        let cfg = HuntConfig {
            repo_dir: repo.clone(),
            slug: "example/empty".into(),
            out_dir: out.clone(),
            max_shards: 5,
            backend: HuntBackend::DsFast {
                bin: PathBuf::from("ds-fast.exe"),
            },
            dry_run: true,
            check_github: false,
            run_falsifier: false,
            falsifier_model: None,
            emit_html: true,
            raw_baseline: false,
        };
        let err = run_hunt(&cfg).unwrap_err();
        assert!(err.contains("0 shards generated"));
        let _ = fs::remove_dir_all(&repo);
        let _ = fs::remove_dir_all(&out);
    }

    #[test]
    fn org_policy_listing_parser_filters_case_insensitively_and_dedups() {
        let listing = r#"[{"name":"CODE_OF_CONDUCT.md"},{"name":"CONTRIBUTING.md"},{"name":"contributing.md"},{"name":"AI_POLICY.md"},{"name":"FUNDING.yml"},{"name":"AGENTS.md"}]"#;
        let files = matching_org_policy_files(listing);
        assert_eq!(files, vec!["CONTRIBUTING.md", "AI_POLICY.md", "AGENTS.md"]);
    }

    #[test]
    fn dupe_search_keeps_receiver_when_method_name_is_generic() {
        assert_eq!(
            candidate_dupe_search_query(
                "crossbeam-queue/src/seg_queue.rs",
                "[glm54_results c=8 IntoIter::next L843-L846] oob read"
            ),
            Some("IntoIter OR seg_queue".into())
        );
        assert_eq!(
            candidate_dupe_search_query(
                "src/execution/AsyncWorkTracker.ts",
                "[glm54_results c=9 AsyncWorkTracker.add L19] sync thenable"
            ),
            Some("AsyncWorkTracker".into())
        );
        // Go pointer receivers, Rust generic receivers, and trailing-colon line numbers
        assert_eq!(
            candidate_dupe_search_query(
                "pkg/client.go",
                "[glm54_results c=8 (*Client).Read L42] bug"
            ),
            Some("Client".into())
        );
        assert_eq!(
            candidate_dupe_search_query(
                "crossbeam-queue/src/seg_queue.rs",
                "[glm54_results c=8 SegQueue<T>::push L42] bug"
            ),
            Some("SegQueue OR seg_queue".into())
        );
        assert_eq!(
            candidate_dupe_search_query("src/tz.py", "[glm54_results c=8 L123:] bug"),
            Some("tz".into())
        );
        assert_eq!(
            candidate_dupe_search_query(
                "src/dateutil/rrule.py",
                "[glm54_results c=9 rrulebase.__getitem__ L164] stop 0"
            ),
            Some("__getitem__ OR rrule".into())
        );
    }

    #[test]
    fn pr_openness_parser_counts_sampled_and_external_associations() {
        assert_eq!(parse_pr_openness_json("[]"), (0, 0));
        assert_eq!(
            parse_pr_openness_json(
                r#"[{"author_association":"MEMBER"},{"author_association":"OWNER"}]"#
            ),
            (2, 0)
        );
        assert_eq!(
            parse_pr_openness_json(
                r#"[{"author_association":"MEMBER"},{"author_association":"NONE"},{"author_association":"CONTRIBUTOR"}]"#
            ),
            (3, 2)
        );
    }

    #[test]
    fn autoclose_label_counter_detects_anti_automation_bots() {
        assert_eq!(count_autoclose_labeled_prs("[]"), 0);
        assert_eq!(
            count_autoclose_labeled_prs(r#"[{"labels":["bug","stale"]},{"labels":["duplicate"]}]"#),
            0
        );
        assert_eq!(
            count_autoclose_labeled_prs(
                r#"[{"labels":["bug","auto-closed"]},{"labels":["auto-closed","ai-slop"]},{"labels":[]}]"#
            ),
            2
        );
    }

    #[test]
    fn full_v3_hunt_end_to_end_with_native_open_weight_falsify_html_and_trail() {
        use std::io::{Read, Write};
        use std::net::TcpListener;

        let repo = tmp_dir("e2e-repo");
        let out = tmp_dir("e2e-out");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::write(
            repo.join("src/app.py"),
            "def slice_head(s: str) -> str:\n    return helper(s)\ndef helper(x: str) -> str:\n    return x[0]\n",
        )
        .unwrap();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let bg = std::thread::spawn(move || {
            let mut count = 0;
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
                let body = if count == 0 {
                    // Stage 2 scout finding
                    r#"{"choices":[{"message":{"content":"{\"findings\":[{\"file\":\"src/app.py\",\"lines\":\"L4\",\"symbol\":\"helper\",\"confidence\":9,\"summary\":\"IndexError on empty string\"}]}"}}]}"#
                } else {
                    // Stage 3 8-Gate falsifier confirmation
                    r#"{"choices":[{"message":{"content":"{\"verdict\":\"CONFIRMED_BUG\",\"failed_gate\":\"NONE\",\"confidence\":9,\"reason\":\"slice_head('') raises IndexError at x[0]\"}"}}]}"#
                };
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",
                    body.len()
                );
                let _ = s.write_all(resp.as_bytes());
                let _ = s.flush();
                let _ = s.shutdown(std::net::Shutdown::Both);
                count += 1;
                if count >= 2 {
                    break;
                }
            }
        });

        let pcfg = ProviderConfig {
            provider_name: "ollama".into(),
            endpoint: format!("http://{addr}/v1/chat/completions"),
            model: "qwen3-coder:30b".into(),
            api_key: None,
            max_tokens: 2048,
            temperature: 0.0,
            timeout_secs: 15,
            concurrency: 1,
            max_retries: 0,
        };
        let cfg = HuntConfig {
            repo_dir: repo.clone(),
            slug: "org/e2e".into(),
            out_dir: out.clone(),
            max_shards: 5,
            backend: HuntBackend::OpenAi {
                primary: Box::new(pcfg),
                secondary: None,
            },
            dry_run: false,
            check_github: false,
            run_falsifier: true,
            falsifier_model: None,
            emit_html: true,
            raw_baseline: false,
        };

        let summary = run_hunt(&cfg).unwrap();
        assert!(summary.contains("\"status\":\"ok\""));
        assert!(summary.contains("\"falsified_confirmed\":1"));
        assert!(out.join("policy.json").is_file());
        assert!(out.join("shards.jsonl").is_file());
        assert!(out.join("consensus.json").is_file());
        assert!(out.join("falsified.json").is_file());
        assert!(out.join("report.sarif").is_file());
        assert!(out.join("report.md").is_file());
        assert!(out.join("report.html").is_file());
        assert!(out.join("decision_trail.tsv").is_file());
        let sarif = fs::read_to_string(out.join("report.sarif")).unwrap();
        assert!(sarif.contains("DEEPBUG-CONFIRMED"));
        let html = fs::read_to_string(out.join("report.html")).unwrap();
        assert!(html.contains("CONFIRMED BUG"));
        assert!(html.contains("decision_trail.tsv"));

        // Verify tail candidates beyond `frep.entries.len()` are preserved in SARIF
        let empty_frep = falsify::FalsifyReport {
            verifier_label: "mock".into(),
            candidates_in: 0,
            confirmed: 0,
            killed_fp: 0,
            needs_review: 0,
            kills_by_gate: std::collections::BTreeMap::new(),
            entries: Vec::new(),
        };
        let tail_sarif = falsified_to_sarif(
            "org/e2e",
            &empty_frep,
            &[ConsensusCandidate {
                votes: 2,
                max_conf: 9,
                shard: "s-11".into(),
                file: "src/tail.rs".into(),
                summary: "tail candidate beyond cap".into(),
            }],
        );
        assert!(tail_sarif.contains("src/tail.rs"));
        assert!(tail_sarif.contains("UNFALSIFIED_CAP"));

        let _ = bg.join();
        let _ = fs::remove_dir_all(&repo);
        let _ = fs::remove_dir_all(&out);
    }
}
