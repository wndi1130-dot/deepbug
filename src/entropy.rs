//! Dual-Entropy Structural & Peer-Safeguard Divergence Hotspot Engine (v4.0).
//!
//! Zero-unsafe, zero-dependency (`std`-only) information-theoretic analyzer that replaces
//! uniform shard sampling with principled dual-entropy prioritization:
//!
//! 1. **Structural Hazard Shannon Entropy** `H_struct(file)`:
//!    Measures diversity across 8 universal defect-bearing operation classes
//!    (`mut_state`, `lock_sync`, `fallible_io`, `index_slice`, `arith_div_sub`,
//!    `path_fs`, `regex_parse`, `key_encode`), weighted by state-transition density.
//! 2. **Peer-Safeguard Jensen-Shannon Divergence** `D_JS(file || peer_dir_mean)`:
//!    Computes symmetric JSD across 6 universal defensive safeguard families
//!    (`bounds_check`, `nil_null_check`, `path_containment`, `finite_checked_math`,
//!    `null_proto_own_prop`, `lock_or_cleanup_guard`) among sibling files in the same
//!    directory/language family, surfacing files that omit safeguards held by their peers.
//!
//! CLI: `deepbug entropy <repo_dir> [--top N] [--json]`

use std::collections::BTreeMap;
use std::path::Path;

use crate::json;
use crate::slicer::{self, SourceFile};

/// 8 universal semantic hazard operation classes.
pub const HAZARD_LABELS: [&str; 8] = [
    "mut_state",
    "lock_sync",
    "fallible_io",
    "index_slice",
    "arith_div_sub",
    "path_fs",
    "regex_parse",
    "key_encode",
];

/// 6 universal defensive safeguard families for peer divergence analysis.
pub const GUARD_LABELS: [&str; 6] = [
    "bounds_check",
    "nil_null_check",
    "path_containment",
    "finite_checked_math",
    "null_proto_own_prop",
    "lock_or_cleanup_guard",
];

#[derive(Debug, Clone)]
pub struct FileEntropyScore {
    pub rel_path: String,
    pub lang: &'static str,
    pub code_lines: usize,
    pub hazard_counts: [usize; 8],
    pub guard_flags: [bool; 6],
    /// Structural Shannon entropy `H_struct` in `[0.0, 3.0]` bits (log2(8) = 3.0).
    pub structural_entropy_bits: f64,
    /// State-transition & hazard density per code line.
    pub transition_density: f64,
    /// Symmetric Jensen-Shannon divergence `D_JS` vs sibling directory peers in `[0.0, 1.0]` bits.
    pub peer_jsd_bits: f64,
    /// Safeguards present in >=60% of sibling peers (with >=2 peers) but omitted in this file.
    pub missing_peer_guards: Vec<&'static str>,
    /// Combined dual-entropy priority score used by `deepbug slice` and `deepbug entropy`.
    pub dual_entropy_score: f64,
}

#[derive(Debug, Clone)]
pub struct RepoEntropyReport {
    pub files_analyzed: usize,
    pub mean_structural_entropy: f64,
    pub max_dual_entropy: f64,
    pub peer_anomalies: usize,
    pub files: Vec<FileEntropyScore>,
}

fn is_comment_or_blank(trimmed: &str, lang: &str) -> bool {
    trimmed.is_empty()
        || trimmed.starts_with("//")
        || trimmed.starts_with("/*")
        || trimmed.starts_with('*')
        || (lang == "python" && trimmed.starts_with('#'))
}

/// Shannon entropy `H(c) = -sum p_i log2(p_i)` over a non-negative count histogram.
pub fn discrete_shannon_entropy(counts: &[usize]) -> f64 {
    let total: usize = counts.iter().sum();
    if total == 0 {
        return 0.0;
    }
    let denom = total as f64;
    let mut h = 0.0_f64;
    for &c in counts {
        if c > 0 {
            let p = c as f64 / denom;
            h -= p * p.log2();
        }
    }
    h
}

/// Symmetric Jensen-Shannon Divergence `JSD(P || Q)` in `[0.0, 1.0]` bits using base-2 log.
pub fn jensen_shannon_divergence(p: &[f64], q: &[f64]) -> f64 {
    if p.len() != q.len() || p.is_empty() {
        return 0.0;
    }
    // W3-S7: Reject non-finite weights (`Inf`/`NaN`) and normalize by per-vector finite max
    // before summing so large finite distributions like `[1e308, 1e308, 0.0]` never overflow.
    if p.iter().any(|x| !x.is_finite()) || q.iter().any(|x| !x.is_finite()) {
        return 0.0;
    }
    let max_p = p.iter().copied().fold(0.0_f64, f64::max);
    let max_q = q.iter().copied().fold(0.0_f64, f64::max);
    if max_p <= 0.0 || max_q <= 0.0 {
        return 0.0;
    }
    let sum_p: f64 = p
        .iter()
        .copied()
        .filter(|x| *x > 0.0)
        .map(|x| x / max_p)
        .sum();
    let sum_q: f64 = q
        .iter()
        .copied()
        .filter(|x| *x > 0.0)
        .map(|x| x / max_q)
        .sum();
    if !sum_p.is_finite() || !sum_q.is_finite() || sum_p <= 0.0 || sum_q <= 0.0 {
        return 0.0;
    }
    let mut kl_pm = 0.0_f64;
    let mut kl_qm = 0.0_f64;
    for (&pi_raw, &qi_raw) in p.iter().zip(q.iter()) {
        let pi = if pi_raw > 0.0 {
            (pi_raw / max_p) / sum_p
        } else {
            0.0
        };
        let qi = if qi_raw > 0.0 {
            (qi_raw / max_q) / sum_q
        } else {
            0.0
        };
        let mi = 0.5 * (pi + qi);
        if mi > 0.0 {
            if pi > 0.0 {
                kl_pm += pi * (pi / mi).log2();
            }
            if qi > 0.0 {
                kl_qm += qi * (qi / mi).log2();
            }
        }
    }
    let jsd = 0.5 * (kl_pm + kl_qm);
    if !jsd.is_finite() {
        0.0
    } else {
        jsd.clamp(0.0, 1.0)
    }
}

fn scan_window_features(lines: &[String], lang: &str) -> (usize, [usize; 8], [bool; 6], usize) {
    let mut code_lines = 0usize;
    let mut hazards = [0usize; 8];
    let mut guards = [false; 6];
    let mut transitions = 0usize;

    for raw in lines {
        let t = raw.trim();
        if is_comment_or_blank(t, lang) {
            continue;
        }
        code_lines += 1;

        // Branch / error-exit transition count
        if t.starts_with("if ")
            || t.starts_with("else")
            || t.starts_with("match ")
            || t.starts_with("for ")
            || t.starts_with("while ")
            || t.starts_with("return")
            || t.contains("? ")
            || t.ends_with("?;")
        {
            transitions += 1;
        }

        // [0] mut_state: field/global mutation, backup/restore, map/collection write
        if t.contains("self.") && t.contains(" = ")
            || t.contains("this.") && t.contains(" = ")
            || t.starts_with("global ")
            || t.contains(".clear(")
            || t.contains(".push(")
            || t.contains(".insert(")
            || t.contains(".append(")
            || t.contains(" = &mut ")
            || (t.contains('[') && t.contains("] = "))
        {
            hazards[0] += 1;
        }

        // [1] lock_sync: mutex, lock, rwlock, channel, goroutine, atomic
        if t.contains("Lock(")
            || t.contains(".lock(")
            || t.contains("_lock")
            || t.contains("Mutex")
            || t.contains("RwLock")
            || t.contains("sync.")
            || t.contains("go func")
            || t.contains("threading.")
        {
            hazards[1] += 1;
        }

        // [2] fallible_io: ?, write/flush/read, await, err != nil
        if t.ends_with("?;")
            || t.contains(")?")
            || t.contains(".write(")
            || t.contains(".write_all(")
            || t.contains(".flush(")
            || t.contains("await ")
            || t.contains("err != nil")
        {
            hazards[2] += 1;
        }

        // [3] index_slice: byte/array indexing & slicing
        if t.contains("[..")
            || t.contains("..]")
            || (t.contains('[') && t.contains(']') && !t.starts_with("#["))
            || t.contains(".slice(")
            || t.contains(".split_at(")
        {
            hazards[3] += 1;
        }

        // [4] arith_div_sub: division, modulo, float clamp/cmp, subtraction
        if t.contains(" / ")
            || t.contains(" % ")
            || t.contains(".clamp(")
            || t.contains("partial_cmp(")
            || (t.contains(" - ") && !t.contains("->"))
        {
            hazards[4] += 1;
        }

        // [5] path_fs: path join, resolve, startswith, fs operations
        if t.contains("Path")
            || t.contains("filepath.")
            || t.contains("path.")
            || t.contains("fs::")
            || t.contains("os.path")
            || t.contains("starts_with(")
            || t.contains("startswith(")
            || t.contains("startsWith(")
            || t.contains("HasPrefix(")
        {
            hazards[5] += 1;
        }

        // [6] regex_parse: regex, compile, parser, pattern matching
        if t.contains("Regex")
            || t.contains("RegExp")
            || t.contains("re.compile")
            || t.contains("regexp.")
            || (t.contains('^') && t.contains('$') && t.contains('|'))
        {
            hazards[6] += 1;
        }

        // [7] key_encode: format/template concatenation, cache keys, URL/HTML/JSON encoding
        if t.contains("format!(")
            || t.contains("Sprintf(")
            || t.contains("f\"")
            || t.contains("f'")
            || (t.contains('`') && t.contains("${"))
            || t.contains("encode")
            || t.contains("escape")
        {
            hazards[7] += 1;
        }

        // ---- Defensive Safeguard Flags ----
        // [0] bounds_check
        if t.contains("is_char_boundary")
            || t.contains("is_ascii(")
            || t.contains("char_indices")
            || t.contains(".is_empty()")
            || t.contains("<= 0")
            || t.contains("== 0")
            || t.contains("len(")
            || t.contains(".length")
        {
            guards[0] = true;
        }
        // [1] nil_null_check
        if t.contains("== nil")
            || t.contains("!= nil")
            || t.contains("is None")
            || t.contains("is not None")
            || t.contains("?.")
            || t.contains("??")
            || t.contains("if let Some")
        {
            guards[1] = true;
        }
        // [2] path_containment
        if t.contains("is_relative_to")
            || t.contains("commonpath")
            || t.contains("filepath.Rel")
            || t.contains("canonicalize")
            || t.contains("os.sep")
            || t.contains("path.sep")
        {
            guards[2] = true;
        }
        // [3] finite_checked_math
        if t.contains("is_finite(")
            || t.contains("is_nan(")
            || t.contains("checked_")
            || t.contains("saturating_")
            || t.contains("total_cmp(")
            || t.contains("Number.isFinite")
        {
            guards[3] = true;
        }
        // [4] null_proto_own_prop
        if t.contains("Object.create(null)")
            || t.contains("Object.hasOwn(")
            || t.contains("hasOwnProperty")
            || t.contains("new Map(")
        {
            guards[4] = true;
        }
        // [5] lock_or_cleanup_guard
        if t.contains("RLock")
            || t.contains("defer ")
            || t.contains("finally:")
            || t.contains("mem::take(")
            || t.contains("sync.Once")
        {
            guards[5] = true;
        }
    }

    (code_lines, hazards, guards, transitions)
}

/// Score a single slice window (used directly by `slicer.rs` for dual-entropy shard ranking).
pub fn score_window_entropy(lines: &[String], lang: &str) -> f64 {
    let (code_lines, hazards, _guards, transitions) = scan_window_features(lines, lang);
    if code_lines == 0 {
        return 0.0;
    }
    let h_struct = discrete_shannon_entropy(&hazards);
    let total_hazards: usize = hazards.iter().sum();
    let hazard_density = (total_hazards as f64 / code_lines as f64).min(2.0);
    let trans_density = (transitions as f64 / code_lines as f64).min(1.0);
    // Prioritize multi-class semantic complexity (H_struct) + hazard/transition density.
    h_struct * (0.65 + 0.50 * hazard_density + 0.25 * trans_density)
        + 0.35 * (total_hazards as f64).ln_1p()
}

fn parent_dir_key(rel_path: &str, lang: &str) -> (String, &'static str) {
    let dir = rel_path
        .rsplit_once('/')
        .map(|(d, _)| d.to_string())
        .unwrap_or_default();
    let fam: &'static str = match lang {
        "typescript" | "javascript" => "web",
        "rust" => "rust",
        "python" => "python",
        "go" => "go",
        _ => "other",
    };
    (dir, fam)
}

struct RawFileFeatures {
    code_lines: usize,
    hazards: [usize; 8],
    guards: [bool; 6],
    h_struct: f64,
    trans_density: f64,
}

/// Analyze an entire repository's source files and rank them by Dual-Entropy score
/// (structural Shannon entropy + peer-safeguard JSD divergence).
pub fn analyze_files(files: &[SourceFile]) -> RepoEntropyReport {
    let mut raw_entries: Vec<RawFileFeatures> = Vec::with_capacity(files.len());
    let mut dir_groups: BTreeMap<(String, &'static str), Vec<usize>> = BTreeMap::new();

    for (idx, f) in files.iter().enumerate() {
        let (code_lines, hazards, guards, transitions) = scan_window_features(&f.lines, f.lang);
        let h_struct = discrete_shannon_entropy(&hazards);
        let trans_density = if code_lines > 0 {
            transitions as f64 / code_lines as f64
        } else {
            0.0
        };
        raw_entries.push(RawFileFeatures {
            code_lines,
            hazards,
            guards,
            h_struct,
            trans_density,
        });
        if code_lines > 0 {
            dir_groups
                .entry(parent_dir_key(&f.rel_path, f.lang))
                .or_default()
                .push(idx);
        }
    }

    let mut scored = Vec::with_capacity(files.len());
    for (idx, f) in files.iter().enumerate() {
        let RawFileFeatures {
            code_lines,
            hazards,
            guards,
            h_struct,
            trans_density,
        } = raw_entries[idx];
        let key = parent_dir_key(&f.rel_path, f.lang);

        let mut peer_jsd_bits = 0.0_f64;
        let mut missing_peer_guards = Vec::new();
        if code_lines > 0
            && let Some(group) = dir_groups.get(&key)
            && group.len() >= 2
        {
            // Compute peer average guard vector excluding self (leave-one-out).
            let mut peer_counts = [0usize; 6];
            let peer_n = (group.len() - 1) as f64;
            for &other_idx in group {
                if other_idx == idx {
                    continue;
                }
                let other_g = raw_entries[other_idx].guards;
                for k in 0..6 {
                    if other_g[k] {
                        peer_counts[k] += 1;
                    }
                }
            }
            // Mean per-guard 2-state Bernoulli Jensen-Shannon divergence in [0.0, 1.0] bits:
            // identical guard profiles yield exactly 0.0; 0-vs-6 guard absence yields exactly 1.0.
            let mut jsd_sum = 0.0_f64;
            for k in 0..6 {
                let g_k = if guards[k] { 1.0 } else { 0.0 };
                let r_k = (peer_counts[k] as f64 / peer_n).clamp(0.0, 1.0);
                jsd_sum += jensen_shannon_divergence(&[g_k, 1.0 - g_k], &[r_k, 1.0 - r_k]);
            }
            peer_jsd_bits = (jsd_sum / 6.0).clamp(0.0, 1.0);

            if group.len() >= 3 {
                for (k, &cnt) in peer_counts.iter().enumerate() {
                    let ratio = cnt as f64 / peer_n;
                    if ratio >= 0.60 && !guards[k] {
                        missing_peer_guards.push(GUARD_LABELS[k]);
                    }
                }
            }
        }

        let total_hazards: usize = hazards.iter().sum();
        let hazard_density = if code_lines > 0 {
            (total_hazards as f64 / code_lines as f64).min(2.0)
        } else {
            0.0
        };
        let peer_bonus = peer_jsd_bits * 2.5 + (missing_peer_guards.len() as f64) * 0.75;
        let dual_entropy_score = if code_lines == 0 {
            0.0
        } else {
            h_struct * (0.65 + 0.50 * hazard_density + 0.25 * trans_density)
                + 0.35 * (total_hazards as f64).ln_1p()
                + peer_bonus
        };

        scored.push(FileEntropyScore {
            rel_path: f.rel_path.clone(),
            lang: f.lang,
            code_lines,
            hazard_counts: hazards,
            guard_flags: guards,
            structural_entropy_bits: h_struct,
            transition_density: trans_density,
            peer_jsd_bits,
            missing_peer_guards,
            dual_entropy_score,
        });
    }

    scored.sort_by(|a, b| {
        b.dual_entropy_score
            .total_cmp(&a.dual_entropy_score)
            .then_with(|| a.rel_path.cmp(&b.rel_path))
    });

    let mean_structural_entropy = if scored.is_empty() {
        0.0
    } else {
        scored
            .iter()
            .map(|s| s.structural_entropy_bits)
            .sum::<f64>()
            / scored.len() as f64
    };
    let max_dual_entropy = scored.first().map(|s| s.dual_entropy_score).unwrap_or(0.0);
    let peer_anomalies = scored
        .iter()
        .filter(|s| !s.missing_peer_guards.is_empty())
        .count();

    RepoEntropyReport {
        files_analyzed: scored.len(),
        mean_structural_entropy,
        max_dual_entropy,
        peer_anomalies,
        files: scored,
    }
}

/// Analyze a repository directory on disk for dual-entropy hotspots.
pub fn analyze_repo(repo_dir: &Path) -> RepoEntropyReport {
    let mut files = Vec::new();
    slicer::collect_all_sources_pub(repo_dir, &mut files);
    analyze_files(&files)
}

/// Render a `RepoEntropyReport` as JSON.
pub fn report_to_json(rep: &RepoEntropyReport, top_n: usize) -> String {
    let limit = if top_n == 0 {
        rep.files.len()
    } else {
        top_n.min(rep.files.len())
    };
    let items: Vec<String> = rep
        .files
        .iter()
        .take(limit)
        .map(|f| {
            let missing: Vec<String> = f
                .missing_peer_guards
                .iter()
                .map(|g| json::escape_str(g))
                .collect();
            let hz: Vec<String> = HAZARD_LABELS
                .iter()
                .enumerate()
                .filter(|&(i, _)| f.hazard_counts[i] > 0)
                .map(|(i, lbl)| format!("{}:{}", json::escape_str(lbl), f.hazard_counts[i]))
                .collect();
            format!(
                "{{\"file\":{},\"lang\":{},\"code_lines\":{},\"structural_entropy_bits\":{:.4},\"transition_density\":{:.4},\"peer_jsd_bits\":{:.4},\"dual_entropy_score\":{:.4},\"missing_peer_guards\":[{}],\"hazards\":{{{}}}}}",
                json::escape_str(&f.rel_path),
                json::escape_str(f.lang),
                f.code_lines,
                f.structural_entropy_bits,
                f.transition_density,
                f.peer_jsd_bits,
                f.dual_entropy_score,
                missing.join(","),
                hz.join(",")
            )
        })
        .collect();
    format!(
        "{{\"files_analyzed\":{},\"mean_structural_entropy\":{:.4},\"max_dual_entropy\":{:.4},\"peer_anomalies\":{},\"top_files\":[{}]}}",
        rep.files_analyzed,
        rep.mean_structural_entropy,
        rep.max_dual_entropy,
        rep.peer_anomalies,
        items.join(",")
    )
}

/// Render a concise human-readable Markdown table of top dual-entropy hotspots.
pub fn report_to_markdown(rep: &RepoEntropyReport, top_n: usize) -> String {
    let limit = if top_n == 0 {
        rep.files.len()
    } else {
        top_n.min(rep.files.len())
    };
    let mut out = format!(
        "deepbug Dual-Entropy Hotspot Report — {} files | mean H_struct={:.3} bits | max Dual-Entropy={:.3} | peer anomalies={}\n\n\
         | Rank | File | Lang | H_struct | Trans/L | Peer JSD | Dual-Entropy | Missing Peer Guards |\n\
         |---:|---|---|---:|---:|---:|---:|---|\n",
        rep.files_analyzed, rep.mean_structural_entropy, rep.max_dual_entropy, rep.peer_anomalies
    );
    for (i, f) in rep.files.iter().take(limit).enumerate() {
        let missing = if f.missing_peer_guards.is_empty() {
            "-".to_string()
        } else {
            f.missing_peer_guards.join(", ")
        };
        out.push_str(&format!(
            "| {} | `{}` | {} | {:.3} | {:.2} | {:.3} | **{:.3}** | {} |\n",
            i + 1,
            f.rel_path,
            f.lang,
            f.structural_entropy_bits,
            f.transition_density,
            f.peer_jsd_bits,
            f.dual_entropy_score,
            missing
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shannon_entropy_and_jsd_match_analytic_identities() {
        // Uniform over 4 classes -> exactly 2.0 bits
        assert!((discrete_shannon_entropy(&[2, 2, 2, 2]) - 2.0).abs() < 1e-12);
        // Single class -> 0.0 bits
        assert_eq!(discrete_shannon_entropy(&[10, 0, 0]), 0.0);
        // Identical distributions -> JSD = 0.0
        assert!(jensen_shannon_divergence(&[1.0, 2.0, 3.0], &[1.0, 2.0, 3.0]).abs() < 1e-12);
        // Disjoint distributions -> JSD = 1.0 bit
        assert!((jensen_shannon_divergence(&[1.0, 0.0], &[0.0, 1.0]) - 1.0).abs() < 1e-12);
    }

    #[test]
    fn dual_entropy_ranks_complex_stateful_peer_outlier_above_boilerplate() {
        let files = vec![
            SourceFile {
                rel_path: "src/constants.rs".into(),
                lang: "rust",
                lines: vec![
                    "pub const A: usize = 1;".into(),
                    "pub const B: usize = 2;".into(),
                    "pub const C: usize = 3;".into(),
                ],
            },
            SourceFile {
                rel_path: "src/h1.rs".into(),
                lang: "rust",
                lines: vec![
                    "pub fn h1(p: &std::path::Path) -> bool { p.canonicalize().is_ok() && !p.as_os_str().is_empty() }".into(),
                ],
            },
            SourceFile {
                rel_path: "src/h2.rs".into(),
                lang: "rust",
                lines: vec![
                    "pub fn h2(p: &std::path::Path) -> bool { p.canonicalize().is_ok() && !p.as_os_str().is_empty() }".into(),
                ],
            },
            SourceFile {
                rel_path: "src/engine.rs".into(),
                lang: "rust",
                lines: vec![
                    "pub fn flush(&mut self, key: &str, path: &str) -> std::io::Result<()> {".into(),
                    "    let _g = self.mu.lock();".into(),
                    "    let k = format!(\"{}:{}\", key, path);".into(),
                    "    let prefix = &k[..8];".into(),
                    "    self.writer.write_all(prefix.as_bytes())?;".into(),
                    "    self.pending_len = 0;".into(),
                    "    Ok(())".into(),
                    "}".into(),
                ],
            },
        ];

        let rep = analyze_files(&files);
        assert_eq!(rep.files_analyzed, 4);
        assert_eq!(
            rep.files[0].rel_path, "src/engine.rs",
            "stateful multi-hazard file omitting peer guards must rank #1"
        );
        assert!(rep.files[0].structural_entropy_bits > 1.5);
        assert!(
            rep.files[0]
                .missing_peer_guards
                .contains(&"path_containment"),
            "missing peer guard should be flagged: {:?}",
            rep.files[0].missing_peer_guards
        );
        assert!(rep.files[0].dual_entropy_score > rep.files.last().unwrap().dual_entropy_score);
    }

    #[test]
    fn bernoulli_peer_jsd_is_zero_when_identical_and_one_on_total_absence() {
        let all_six = vec![
            "pub fn f(p: &std::path::Path, x: f64) {".into(),
            "    if p.canonicalize().is_ok() && x.is_finite() && !p.as_os_str().is_empty() {"
                .into(),
            "        if let Some(_) = Some(1) { let _ = Object.create(null); defer x; }".into(),
            "    }".into(),
            "}".into(),
        ];
        let files = vec![
            SourceFile {
                rel_path: "src/p1.rs".into(),
                lang: "rust",
                lines: all_six.clone(),
            },
            SourceFile {
                rel_path: "src/p2.rs".into(),
                lang: "rust",
                lines: all_six,
            },
            SourceFile {
                rel_path: "src/naked.rs".into(),
                lang: "rust",
                lines: vec!["pub fn f() { let y = 1; }".into()],
            },
        ];
        let rep = analyze_files(&files);
        let naked = rep
            .files
            .iter()
            .find(|f| f.rel_path == "src/naked.rs")
            .unwrap();
        assert!(
            (naked.peer_jsd_bits - 1.0).abs() < 1e-9,
            "0 vs 6 guards must yield peer_jsd_bits == 1.0, got {}",
            naked.peer_jsd_bits
        );

        let same_files = vec![
            SourceFile {
                rel_path: "src/a.rs".into(),
                lang: "rust",
                lines: vec!["pub fn f(s: &str) { if s.is_ascii() {} }".into()],
            },
            SourceFile {
                rel_path: "src/b.rs".into(),
                lang: "rust",
                lines: vec!["pub fn f(s: &str) { if s.is_ascii() {} }".into()],
            },
        ];
        let same_rep = analyze_files(&same_files);
        assert!(same_rep.files[0].peer_jsd_bits.abs() < 1e-12);

        // Neon Pass-2 P2: empty/comment-only file (`code_lines == 0`) must NOT distort peers or rank #1
        let with_empty = vec![
            SourceFile {
                rel_path: "pkg/a.py".into(),
                lang: "python",
                lines: vec![
                    "def f(p):".into(),
                    "    if p.is_relative_to('/'):".into(),
                    "        return 1".into(),
                ],
            },
            SourceFile {
                rel_path: "pkg/b.py".into(),
                lang: "python",
                lines: vec![
                    "def g(p):".into(),
                    "    if p.is_relative_to('/'):".into(),
                    "        return 2".into(),
                ],
            },
            SourceFile {
                rel_path: "pkg/__init__.py".into(),
                lang: "python",
                lines: vec!["# empty package marker".into()],
            },
        ];
        let empty_rep = analyze_files(&with_empty);
        let init_entry = empty_rep
            .files
            .iter()
            .find(|f| f.rel_path == "pkg/__init__.py")
            .unwrap();
        assert_eq!(init_entry.code_lines, 0);
        assert_eq!(init_entry.peer_jsd_bits, 0.0);
        assert_eq!(init_entry.dual_entropy_score, 0.0);
        assert!(init_entry.missing_peer_guards.is_empty());
        assert_eq!(empty_rep.peer_anomalies, 0);
    }
}
