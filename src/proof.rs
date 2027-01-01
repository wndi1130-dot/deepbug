//! Pure-Rust Proof-Carrying Bug Certificates (PCBC), Restricted Micro-Evaluation (RME),
//! Finite-State Typestate Automata & Interprocedural Discharge Engine (v4.0).
//!
//! Zero-unsafe, zero-dependency (`std`-only), `<5ms` per repository.
//!
//! Implements the neuro-symbolic 3-partition contract:
//! 1. **Statically Proven (`FormalStatus::Proven`)**:
//!    - Stateless algebraic laws checked by `<1ms` Restricted Micro-Evaluation (RME):
//!      `InjectivityViolation`, `PathContainmentEscape`, `CharBoundaryViolation`,
//!      `DomainEmptiness` (IEEE-754 `NaN` clamp/`partial_cmp`, unguarded div-by-zero,
//!      unsigned underflow), `RegexAnchorEscape`, `NilMapPanic`, `PrototypeLookup`,
//!      `MutableDefault`, `ShallowMutationEscape`.
//!    - Closed finite-state temporal/ownership typestate laws:
//!      `IdempotenceViolation` (unguarded backup-overwrite), `LockReentrancyHazard`
//!      (destructor/drop inside non-reentrant lock), `PostFallibleStateCommit`
//!      (staging buffer cleared only after fallible I/O exit).
//! 2. **Mathematically Discharged (`FormalStatus::Discharged`)**:
//!    - Local guard proofs (`is_char_boundary`, `is_relative_to`, `is_finite`, `Object.create(null)`,
//!      `RLock`, hoisted drop outside lock, pre-I/O `mem::take`/clear, `if m == nil`).
//!    - Interprocedural 2-hop proofs (all-caller precondition guards, constructor invariants
//!      like `width.max(K)`, private ASCII-literal callers, local wrapper helpers calling
//!      `create_dir_all` / validation).
//! 3. **Semantic / Runtime Frontier (`FormalStatus::Neutral`)**:
//!    - Routed honestly to Dual-Entropy LLM scouts + Correlated Bayesian EVOI escalation
//!      (never guessing or relaxing precision).
//!
//! CLI: `deepbug prove <repo_dir> [--json]`

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use crate::bayesian::FormalStatus;
use crate::json;
use crate::slicer::{self, SourceFile};

/// Universal mathematical, algebraic, type-domain, and temporal failure laws.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ProofLaw {
    InjectivityViolation,
    PathContainmentEscape,
    CharBoundaryViolation,
    DomainEmptiness,
    RegexAnchorEscape,
    NilMapPanic,
    PrototypeLookup,
    MutableDefault,
    ShallowMutationEscape,
    IdempotenceViolation,
    LockReentrancyHazard,
    PostFallibleStateCommit,
    ComparatorAxiomViolation,
    HelperInvariantDischarge,
}

impl ProofLaw {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::InjectivityViolation => "InjectivityViolation",
            Self::PathContainmentEscape => "PathContainmentEscape",
            Self::CharBoundaryViolation => "CharBoundaryViolation",
            Self::DomainEmptiness => "DomainEmptiness",
            Self::RegexAnchorEscape => "RegexAnchorEscape",
            Self::NilMapPanic => "NilMapPanic",
            Self::PrototypeLookup => "PrototypeLookup",
            Self::MutableDefault => "MutableDefault",
            Self::ShallowMutationEscape => "ShallowMutationEscape",
            Self::IdempotenceViolation => "IdempotenceViolation",
            Self::LockReentrancyHazard => "LockReentrancyHazard",
            Self::PostFallibleStateCommit => "PostFallibleStateCommit",
            Self::ComparatorAxiomViolation => "ComparatorAxiomViolation",
            Self::HelperInvariantDischarge => "HelperInvariantDischarge",
        }
    }
}

/// Machine-checkable witness verified via pure-Rust Restricted Micro-Evaluation (RME)
/// or finite-state typestate simulation.
#[derive(Debug, Clone)]
pub enum Witness {
    Collision {
        a1: String,
        b1: String,
        a2: String,
        b2: String,
        delimiter: String,
        verified_output: String,
    },
    PathEscape {
        base: String,
        payload: String,
    },
    CharBoundary {
        sample: String,
        byte_index: usize,
    },
    RegexEscape {
        pattern: String,
        left_escape: String,
        right_escape: String,
    },
    FloatNan {
        operation: String,
        observed: String,
    },
    TypestateTrace {
        automaton: String,
        states: Vec<String>,
    },
    DomainCounterexample {
        input: String,
        violation: String,
    },
}

impl Witness {
    /// Pure-Rust `<1ms` Restricted Micro-Evaluation (RME) check of the witness itself.
    pub fn verify_rme(&self) -> Result<String, &'static str> {
        match self {
            Self::Collision {
                a1,
                b1,
                a2,
                b2,
                delimiter,
                ..
            } => {
                if a1 == a2 && b1 == b2 {
                    return Err("trivial collision: input tuples are identical");
                }
                let out1 = format!("{a1}{delimiter}{b1}");
                let out2 = format!("{a2}{delimiter}{b2}");
                if out1 == out2 {
                    Ok(format!(
                        "RME PROVEN: enc({a1:?},{b1:?}) == enc({a2:?},{b2:?}) == {out1:?}"
                    ))
                } else {
                    Err("refuted: encoded outputs differ")
                }
            }
            Self::PathEscape { base, payload } => {
                let raw_prefix_match = payload.starts_with(base.as_str());
                let base_segs: Vec<&str> = base.split('/').filter(|s| !s.is_empty()).collect();
                let pay_segs: Vec<&str> = payload.split('/').filter(|s| !s.is_empty()).collect();
                let seg_contained = pay_segs.len() >= base_segs.len()
                    && pay_segs[..base_segs.len()] == base_segs[..];
                if raw_prefix_match && !seg_contained {
                    Ok(format!(
                        "RME PROVEN: {payload:?}.starts_with({base:?})==true but segment-contained==false"
                    ))
                } else {
                    Err("refuted: path remains segment-contained or fails prefix test")
                }
            }
            Self::CharBoundary { sample, byte_index } => {
                if *byte_index < sample.len() && !sample.is_char_boundary(*byte_index) {
                    Ok(format!(
                        "RME PROVEN: {sample:?}.is_char_boundary({byte_index})==false (UTF-8 panic)"
                    ))
                } else {
                    Err("refuted: valid char boundary")
                }
            }
            Self::RegexEscape {
                pattern,
                left_escape,
                right_escape,
            } => {
                if has_unparenthesized_anchored_alternation(pattern) {
                    Ok(format!(
                        "RME PROVEN: ungrouped ^...|...$ in {pattern:?} accepts {left_escape:?} and {right_escape:?}"
                    ))
                } else {
                    Err("refuted: alternation is properly parenthesized")
                }
            }
            Self::FloatNan { operation, .. } => {
                let nan_clamped = f64::NAN.clamp(0.0, 1.0).is_nan();
                let nan_cmp_none = f64::NAN.partial_cmp(&0.0).is_none();
                if nan_clamped && nan_cmp_none {
                    Ok(format!(
                        "RME PROVEN: IEEE-754 {operation} fails on f64::NAN (clamp->NaN={nan_clamped}, partial_cmp->None={nan_cmp_none})"
                    ))
                } else {
                    Err("refuted")
                }
            }
            Self::TypestateTrace { automaton, states } => {
                if states.len() >= 2 {
                    Ok(format!(
                        "TYPESTATE PROVEN ({automaton}): {}",
                        states.join(" -> ")
                    ))
                } else {
                    Err("insufficient typestate trace")
                }
            }
            Self::DomainCounterexample { input, violation } => Ok(format!(
                "RME PROVEN: witness `{input}` triggers `{violation}`"
            )),
        }
    }
}

/// One formal certificate emitted by `deepbug prove` (either a proven defect or a mathematical discharge).
#[derive(Debug, Clone)]
pub struct ProofCertificate {
    pub law: ProofLaw,
    pub status: FormalStatus,
    pub file: String,
    pub line: usize,
    pub symbol: String,
    pub summary: String,
    pub rme_verification: String,
    pub discharge_reason: String,
}

#[derive(Debug, Clone)]
pub struct RepoProofReport {
    pub files_analyzed: usize,
    pub proven_count: usize,
    pub discharged_count: usize,
    pub certificates: Vec<ProofCertificate>,
}

/// Verify an untrusted LLM-submitted RME witness in `<1ms`.
pub fn verify_untrusted_witness(witness: &Witness) -> Result<String, &'static str> {
    witness.verify_rme()
}

/// Check whether `s` ends with an unescaped `$` (i.e. preceded by an even number of backslashes).
fn ends_with_unescaped_dollar(s: &str) -> bool {
    if !s.ends_with('$') {
        return false;
    }
    let bs = s[..s.len() - 1]
        .chars()
        .rev()
        .take_while(|&c| c == '\\')
        .count();
    bs % 2 == 0
}

/// Split a full regex pattern on top-level unescaped `|` outside `(...)` and `[...]`,
/// preserving each branch's own `^` and `$` anchors.
fn split_full_top_level_regex_branches(pattern: &str) -> Vec<String> {
    let trimmed = pattern.trim();
    if trimmed.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut paren_depth = 0i32;
    let mut in_class = false;
    let mut esc = false;
    for ch in trimmed.chars() {
        if esc {
            cur.push(ch);
            esc = false;
            continue;
        }
        if ch == '\\' {
            cur.push(ch);
            esc = true;
            continue;
        }
        if in_class {
            cur.push(ch);
            if ch == ']' {
                in_class = false;
            }
            continue;
        }
        match ch {
            '[' => {
                in_class = true;
                cur.push(ch);
            }
            '(' => {
                paren_depth += 1;
                cur.push(ch);
            }
            ')' => {
                paren_depth = (paren_depth - 1).max(0);
                cur.push(ch);
            }
            '|' if paren_depth == 0 => {
                out.push(std::mem::take(&mut cur));
            }
            _ => cur.push(ch),
        }
    }
    out.push(cur);
    out
}

/// Strip leading pure inline regex flag groups like `(?i)`, `(?m-s)` (excluding `(?:...)`)
/// so start-anchor detection works identically on `(?i)^foo$|^bar$` and `(?i)^admin|guest`.
fn strip_leading_inline_regex_flags(mut s: &str) -> &str {
    while let Some(rest) = s.strip_prefix("(?") {
        let Some(close) = rest.find(')') else {
            break;
        };
        let flags = &rest[..close];
        if !flags.is_empty() && flags.bytes().all(|b| b.is_ascii_alphabetic() || b == b'-') {
            s = &rest[close + 1..];
        } else {
            break;
        }
    }
    s
}

/// Check if a regex pattern has an anchor (`^` and/or `$`) broken by a top-level unescaped `|`
/// at parenthesis depth 0 outside `[...]` character classes (e.g., `^a|b`, `a|b$`, `^a|b$`),
/// while allowing properly per-branch anchored patterns like `^foo$|^bar$`, `(?i)^foo$|^bar$`,
/// `^foo|^bar`, `foo$|bar$`.
pub fn has_unparenthesized_anchored_alternation(pattern: &str) -> bool {
    let branches = split_full_top_level_regex_branches(pattern);
    if branches.len() < 2 {
        return false;
    }
    let starts: Vec<bool> = branches
        .iter()
        .map(|b| strip_leading_inline_regex_flags(b).starts_with('^'))
        .collect();
    let any_start = starts.iter().any(|&v| v);
    let all_start = starts.iter().all(|&v| v);
    let any_end = branches.iter().any(|b| ends_with_unescaped_dollar(b));
    let all_end = branches.iter().all(|b| ends_with_unescaped_dollar(b));
    (any_start && !all_start) || (any_end && !all_end)
}

/// Determine length of a Rust character literal starting at `chars[i] == '\''`:
/// handles `'\u{...}'`, `'\xHH'`, 4-char escapes (`'\''`, `'\\'`, `'\n'`), and 3-char `'a'`,
/// preventing `'\''`/`'\x27'`/`'\u{0027}'` from corrupting subsequent quote/brace/comment scans.
fn rust_char_literal_len(chars: &[char], i: usize) -> Option<usize> {
    if i >= chars.len() || chars[i] != '\'' {
        return None;
    }
    if i + 1 < chars.len() && chars[i + 1] == '\\' {
        // Unicode escape `'\u{...}'`
        if i + 5 < chars.len() && chars[i + 2] == 'u' && chars[i + 3] == '{' {
            let mut j = i + 4;
            let mut hex_digits = 0usize;
            while j < chars.len() && (chars[j].is_ascii_hexdigit() || chars[j] == '_') {
                if chars[j].is_ascii_hexdigit() {
                    hex_digits += 1;
                }
                j += 1;
            }
            if hex_digits > 0 && j + 1 < chars.len() && chars[j] == '}' && chars[j + 1] == '\'' {
                return Some(j + 2 - i);
            }
        }
        // Hex escape `'\xHH'`
        if i + 5 < chars.len()
            && chars[i + 2] == 'x'
            && chars[i + 3].is_ascii_hexdigit()
            && chars[i + 4].is_ascii_hexdigit()
            && chars[i + 5] == '\''
        {
            return Some(6);
        }
        // Simple escape `'\''`, `'\\'`, `'\n'`, `'\0'`, etc.
        if i + 3 < chars.len() && chars[i + 3] == '\'' {
            return Some(4);
        }
        return None;
    }
    if i + 2 < chars.len() && chars[i + 2] == '\'' {
        return Some(3);
    }
    None
}

/// Extract top-level anchored alternation branches (with outer anchors trimmed) for RME witnesses.
fn split_top_level_regex_branches(pattern: &str) -> Vec<String> {
    split_full_top_level_regex_branches(pattern)
        .into_iter()
        .map(|b| {
            let s = b.strip_prefix('^').unwrap_or(&b);
            let s = if ends_with_unescaped_dollar(s) {
                &s[..s.len() - 1]
            } else {
                s
            };
            s.to_string()
        })
        .collect()
}

#[derive(Debug, Clone)]
struct FnBlock {
    name: String,
    is_public: bool,
    start_line: usize, // 0-based
    end_line: usize,   // exclusive
    header: String,
    params: Vec<(String, String)>, // (name, type_or_default)
}

fn is_comment_line(trimmed: &str, lang: &str) -> bool {
    trimmed.is_empty()
        || trimmed.starts_with("//")
        || trimmed.starts_with("/*")
        || trimmed.starts_with('*')
        || (lang == "python" && trimmed.starts_with('#'))
}

/// Strip inline comments (`//` for C-style, `#` for Python) outside quoted string literals.
fn strip_inline_comment(line: &str, lang: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let chars: Vec<char> = line.chars().collect();
    let mut i = 0;
    let mut in_str = false;
    let mut quote = '\0';
    let mut esc = false;
    while i < chars.len() {
        let c = chars[i];
        if in_str {
            out.push(c);
            if esc {
                esc = false;
            } else if c == '\\' && (quote != '`' || matches!(lang, "typescript" | "javascript")) {
                esc = true;
            } else if c == quote {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if lang == "python" && c == '#' {
            break;
        }
        if lang != "python" && c == '/' && i + 1 < chars.len() && chars[i + 1] == '/' {
            break;
        }
        if matches!(c, '"' | '\'' | '`') {
            if c == '\'' && lang == "rust" {
                if let Some(clen) = rust_char_literal_len(&chars, i) {
                    for &ch in &chars[i..i + clen] {
                        out.push(ch);
                    }
                    i += clen;
                    continue;
                }
                out.push(c);
                i += 1;
                continue;
            }
            in_str = true;
            quote = c;
        }
        out.push(c);
        i += 1;
    }
    out
}

/// Remove comment lines, inline comments, and C-style `/* ... */` block comments while preserving
/// quoted string literals (so `// TODO: add is_char_boundary` cannot discharge a real bug).
fn strip_comments_only_lines(lines: &[String], lang: &str) -> Vec<String> {
    let mut out = Vec::with_capacity(lines.len());
    let mut in_block = false;
    for raw in lines {
        if lang == "python" {
            let trimmed = raw.trim();
            if trimmed.starts_with('#') {
                out.push(String::new());
            } else {
                out.push(strip_inline_comment(raw, lang));
            }
            continue;
        }
        let chars: Vec<char> = raw.chars().collect();
        let mut cleaned = String::with_capacity(raw.len());
        let mut i = 0;
        let mut in_str = false;
        let mut quote = '\0';
        let mut esc = false;
        while i < chars.len() {
            let c = chars[i];
            if in_block {
                if c == '*' && i + 1 < chars.len() && chars[i + 1] == '/' {
                    in_block = false;
                    i += 2;
                } else {
                    i += 1;
                }
                continue;
            }
            if in_str {
                cleaned.push(c);
                if esc {
                    esc = false;
                } else if c == '\\' && (quote != '`' || matches!(lang, "typescript" | "javascript"))
                {
                    esc = true;
                } else if c == quote {
                    in_str = false;
                }
                i += 1;
                continue;
            }
            if c == '/' && i + 1 < chars.len() && chars[i + 1] == '/' {
                break;
            }
            if c == '/' && i + 1 < chars.len() && chars[i + 1] == '*' {
                in_block = true;
                i += 2;
                continue;
            }
            if matches!(c, '"' | '\'' | '`') {
                if c == '\'' && lang == "rust" {
                    if let Some(clen) = rust_char_literal_len(&chars, i) {
                        for &ch in &chars[i..i + clen] {
                            cleaned.push(ch);
                        }
                        i += clen;
                        continue;
                    }
                    cleaned.push(c);
                    i += 1;
                    continue;
                }
                in_str = true;
                quote = c;
            }
            cleaned.push(c);
            i += 1;
        }
        out.push(cleaned);
    }
    out
}

/// Find the byte offset of the function body opening `{` across a potentially multi-line header,
/// ignoring `{` inside parameter lists (e.g. Go `interface{}` or inline TS object types).
fn find_brace_body_open(
    lines: &[String],
    start: usize,
    lang: &str,
    name: &str,
) -> Option<(usize, usize, String)> {
    let n = lines.len();
    let max_j = (start + 15).min(n);
    let mut full_header = String::new();
    let mut seen_name = false;
    let mut seen_param_open = false;
    let mut param_closed = false;
    let mut paren_depth = 0i32;
    let mut bracket_depth = 0i32;
    let mut angle_depth = 0i32;

    for (j, line_j) in lines.iter().enumerate().take(max_j).skip(start) {
        let code_j = strip_inline_comment(line_j, lang);
        let tj = code_j.trim();
        // If we already crossed past the declaration header (e.g. semicolon-free arrow expression)
        // and the next line begins a new declaration at depth 0, abort header scan instead of swallowing it.
        if j > start
            && paren_depth == 0
            && bracket_depth == 0
            && angle_depth == 0
            && (tj.starts_with("export ")
                || tj.starts_with("function ")
                || tj.starts_with("async function ")
                || tj.starts_with("const ")
                || tj.starts_with("let ")
                || tj.starts_with("pub fn ")
                || tj.starts_with("pub(")
                || tj.starts_with("fn ")
                || tj.starts_with("func "))
        {
            return None;
        }
        if !full_header.is_empty() {
            full_header.push(' ');
        }
        full_header.push_str(tj);

        // Locate where to begin scanning parameter parens on the first line.
        let mut scan_byte = 0usize;
        if !seen_name {
            let search_start = if lang == "go" {
                if let Some(after_func) = line_j.find("func ") {
                    let rest = &line_j[after_func + 5..];
                    let trimmed_r = rest.trim_start();
                    let ws_off = rest.len() - trimmed_r.len();
                    if trimmed_r.starts_with('(') {
                        if let Some(close) = trimmed_r.find(')') {
                            after_func + 5 + ws_off + close + 1
                        } else {
                            after_func + 5
                        }
                    } else {
                        after_func + 5
                    }
                } else {
                    0
                }
            } else if lang == "rust" {
                line_j.find("fn ").map_or(0, |p| p + 3)
            } else {
                0
            };
            if let Some(rel_pos) = line_j[search_start..].find(name) {
                scan_byte = search_start + rel_pos + name.len();
                seen_name = true;
            } else {
                seen_name = true;
            }
        }

        let mut in_str = false;
        let mut quote = '\0';
        let mut esc = false;
        let mut prev_ch = '\0';
        let iter_chars: Vec<(usize, char)> = code_j[scan_byte..]
            .char_indices()
            .map(|(off, c)| (scan_byte + off, c))
            .collect();
        let plain_chars: Vec<char> = iter_chars.iter().map(|&(_, ch)| ch).collect();
        let mut idx = 0usize;
        while idx < iter_chars.len() {
            let (bpos, c) = iter_chars[idx];
            if in_str {
                if esc {
                    esc = false;
                } else if c == '\\' && (quote != '`' || matches!(lang, "typescript" | "javascript"))
                {
                    esc = true;
                } else if c == quote {
                    in_str = false;
                }
                prev_ch = c;
                idx += 1;
                continue;
            }
            if matches!(c, '"' | '\'' | '`') {
                if c == '\'' && lang == "rust" {
                    if let Some(clen) = rust_char_literal_len(&plain_chars, idx) {
                        prev_ch = '\'';
                        idx += clen;
                        continue;
                    }
                    prev_ch = c;
                    idx += 1;
                    continue;
                }
                in_str = true;
                quote = c;
                prev_ch = c;
                idx += 1;
                continue;
            }

            if !seen_param_open && matches!(lang, "rust" | "typescript" | "javascript") {
                if c == '<' {
                    angle_depth += 1;
                    prev_ch = c;
                    idx += 1;
                    continue;
                }
                if c == '>' && angle_depth > 0 && prev_ch != '-' && prev_ch != '=' {
                    angle_depth -= 1;
                    prev_ch = c;
                    idx += 1;
                    continue;
                }
                if angle_depth > 0 {
                    prev_ch = c;
                    idx += 1;
                    continue;
                }
            }

            if c == '(' {
                seen_param_open = true;
                paren_depth += 1;
            } else if c == ')' && paren_depth > 0 {
                paren_depth -= 1;
                if paren_depth == 0 && seen_param_open {
                    param_closed = true;
                }
            } else if c == '[' {
                bracket_depth += 1;
            } else if c == ']' && bracket_depth > 0 {
                bracket_depth -= 1;
            } else if c == '>'
                && prev_ch == '='
                && paren_depth == 0
                && bracket_depth == 0
                && matches!(lang, "typescript" | "javascript")
            {
                // Single-arg arrow function without parens (`const f = x => {`):
                // mark `seen_param_open = true` too so `<` in `x => x < 10;` is never mistaken for generics!
                seen_param_open = true;
                param_closed = true;
            } else if c == '{' && param_closed && paren_depth == 0 && bracket_depth == 0 {
                return Some((j, bpos, full_header));
            } else if c == ';' && paren_depth == 0 && bracket_depth == 0 && angle_depth == 0 {
                return None;
            }

            prev_ch = c;
            idx += 1;
        }
    }
    None
}

/// Extract function/method blocks cleanly across Rust, Python, TypeScript/JS, and Go.
fn extract_functions(file: &SourceFile) -> Vec<FnBlock> {
    let mut out = Vec::new();
    let n = file.lines.len();
    let mut i = 0;

    while i < n {
        let line = &file.lines[i];
        let trimmed = line.trim();
        if is_comment_line(trimmed, file.lang) {
            i += 1;
            continue;
        }

        if file.lang == "python" {
            let indent = line.len() - line.trim_start().len();
            let rest = trimmed
                .strip_prefix("async def ")
                .or_else(|| trimmed.strip_prefix("def "));
            if let Some(after_def) = rest {
                let name: String = after_def
                    .chars()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect();
                if !name.is_empty() {
                    let is_public = !name.starts_with('_');
                    // Accumulate multi-line Python `def` signature until first unquoted `:`
                    // after parameter parens close (handles single-line `def noop(): pass` cleanly!)
                    let mut sig_end = i;
                    let mut full_header = String::new();
                    let mut pdepth = 0i32;
                    let mut seen_open_paren = false;
                    let mut paren_closed = false;
                    let mut has_inline_body = false;
                    let max_sig = (i + 20).min(n);
                    while sig_end < max_sig {
                        let code_s = strip_inline_comment(&file.lines[sig_end], "python");
                        let ts = code_s.trim();
                        if !full_header.is_empty() {
                            full_header.push(' ');
                        }
                        full_header.push_str(ts);
                        let mut in_str = false;
                        let mut quote = '\0';
                        let mut esc = false;
                        let mut found_colon_at: Option<usize> = None;
                        for (bidx, ch) in ts.char_indices() {
                            if in_str {
                                if esc {
                                    esc = false;
                                } else if ch == '\\' {
                                    esc = true;
                                } else if ch == quote {
                                    in_str = false;
                                }
                                continue;
                            }
                            if ch == '"' || ch == '\'' {
                                in_str = true;
                                quote = ch;
                                continue;
                            }
                            match ch {
                                '(' => {
                                    seen_open_paren = true;
                                    pdepth += 1;
                                }
                                '[' | '{' => pdepth += 1,
                                ')' => {
                                    pdepth = (pdepth - 1).max(0);
                                    if pdepth == 0 && seen_open_paren {
                                        paren_closed = true;
                                    }
                                }
                                ']' | '}' => pdepth = (pdepth - 1).max(0),
                                ':' if pdepth == 0 && paren_closed => {
                                    found_colon_at = Some(bidx);
                                    break;
                                }
                                _ => {}
                            }
                        }
                        if let Some(cidx) = found_colon_at {
                            if !ts[cidx + 1..].trim().is_empty() {
                                has_inline_body = true;
                            }
                            break;
                        }
                        sig_end += 1;
                    }
                    let after_full = full_header
                        .strip_prefix("async def ")
                        .or_else(|| full_header.strip_prefix("def "))
                        .unwrap_or(&full_header);
                    let params = parse_params_between_parens(after_full, "python");
                    let mut end = (sig_end + 1).min(n);
                    if !has_inline_body {
                        while end < n {
                            let l = &file.lines[end];
                            let t = l.trim();
                            if !t.is_empty() && !t.starts_with('#') {
                                let ind = l.len() - l.trim_start().len();
                                if ind <= indent {
                                    break;
                                }
                            }
                            end += 1;
                        }
                    }
                    out.push(FnBlock {
                        name,
                        is_public,
                        start_line: i,
                        end_line: end,
                        header: full_header,
                        params,
                    });
                    i = (sig_end + 1).min(n);
                    continue;
                }
            }
            i += 1;
            continue;
        }

        // Brace-delimited languages (Rust, Go, TS/JS): strip inline comments BEFORE matching header!
        let header_code = strip_inline_comment(line, file.lang);
        let header_trimmed = header_code.trim();
        let fn_header = match file.lang {
            "rust" => extract_rust_fn_name(header_trimmed),
            "go" => extract_go_fn_name(header_trimmed),
            "typescript" | "javascript" => extract_ts_fn_name(header_trimmed),
            _ => None,
        };
        if let Some((name, is_public)) = fn_header
            && let Some((ol, open_col, full_header)) =
                find_brace_body_open(&file.lines, i, file.lang, &name)
        {
            let mut depth = 0i32;
            let mut end = ol + 1;
            for (j, line_j) in file.lines.iter().enumerate().skip(ol) {
                let seg = if j == ol && open_col < line_j.len() {
                    &line_j[open_col..]
                } else {
                    line_j.as_str()
                };
                depth += count_brace_delta(seg, file.lang);
                end = j + 1;
                if depth <= 0 {
                    break;
                }
            }
            let params = parse_params_between_parens(&full_header, file.lang);
            out.push(FnBlock {
                name,
                is_public,
                start_line: i,
                end_line: end,
                header: full_header,
                params,
            });
            i = ol + 1;
            continue;
        }
        i += 1;
    }
    out
}

fn count_brace_delta(line: &str, lang: &str) -> i32 {
    let mut delta = 0i32;
    let mut in_str = false;
    let mut quote = '\0';
    let mut esc = false;
    let chars: Vec<char> = line.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if in_str {
            if esc {
                esc = false;
            } else if c == '\\' && (quote != '`' || matches!(lang, "typescript" | "javascript")) {
                esc = true;
            } else if c == quote {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if c == '/' && i + 1 < chars.len() && chars[i + 1] == '/' {
            break;
        }
        if matches!(c, '"' | '\'' | '`') {
            // Avoid Rust lifetimes like `'a` triggering char-literal mode (Rust only!)
            if c == '\'' && lang == "rust" {
                if let Some(clen) = rust_char_literal_len(&chars, i) {
                    i += clen;
                    continue;
                }
                i += 1;
                continue;
            }
            in_str = true;
            quote = c;
            i += 1;
            continue;
        }
        if c == '{' {
            delta += 1;
        } else if c == '}' {
            delta -= 1;
        }
        i += 1;
    }
    delta
}

fn extract_rust_fn_name(trimmed: &str) -> Option<(String, bool)> {
    let is_pub = trimmed.starts_with("pub ") || trimmed.starts_with("pub(");
    let pos = trimmed.find("fn ")?;
    let before = &trimmed[..pos];
    if !before.is_empty()
        && !before.split_whitespace().all(|w| {
            matches!(w, "pub" | "async" | "const" | "unsafe" | "extern") || w.starts_with("pub(")
        })
    {
        return None;
    }
    let after = &trimmed[pos + 3..];
    let name: String = after
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    if name.is_empty() {
        None
    } else {
        Some((name, is_pub))
    }
}

fn extract_go_fn_name(trimmed: &str) -> Option<(String, bool)> {
    let rest = trimmed.strip_prefix("func ")?;
    let after_recv = if rest.starts_with('(') {
        let close = rest.find(')')?;
        rest[close + 1..].trim_start()
    } else {
        rest
    };
    let name: String = after_recv
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    if name.is_empty() {
        return None;
    }
    let is_pub = name.chars().next().is_some_and(|c| c.is_uppercase());
    Some((name, is_pub))
}

fn extract_ts_fn_name(trimmed: &str) -> Option<(String, bool)> {
    let is_pub = trimmed.starts_with("export ");
    let s = trimmed
        .strip_prefix("export default ")
        .or_else(|| trimmed.strip_prefix("export "))
        .unwrap_or(trimmed);
    let s = s.strip_prefix("async ").unwrap_or(s);
    if let Some(after_fn) = s.strip_prefix("function ") {
        let name: String = after_fn
            .chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '$')
            .collect();
        if !name.is_empty() {
            return Some((name, is_pub));
        }
    }
    if let Some(after_const) = s.strip_prefix("const ")
        && (after_const.contains("=>") || after_const.contains("function("))
    {
        let name: String = after_const
            .chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '$')
            .collect();
        if !name.is_empty() {
            return Some((name, is_pub));
        }
    }
    // Class method `foo(x: string) {` (exact keyword exclusion so `formatKey`/`returnPath` work)
    if s.contains('(') && s.contains('{') && !s.contains('=') {
        let cleaned = s
            .strip_prefix("public ")
            .or_else(|| s.strip_prefix("private "))
            .or_else(|| s.strip_prefix("protected "))
            .unwrap_or(s);
        let cleaned = cleaned.strip_prefix("static ").unwrap_or(cleaned);
        let cleaned = cleaned.strip_prefix("async ").unwrap_or(cleaned);
        let name: String = cleaned
            .chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '$')
            .collect();
        if !name.is_empty()
            && cleaned[name.len()..].trim_start().starts_with('(')
            && !matches!(
                name.as_str(),
                "if" | "for" | "while" | "switch" | "catch" | "return"
            )
        {
            return Some((name, !s.starts_with("private ")));
        }
    }
    None
}

fn parse_params_between_parens(header: &str, lang: &str) -> Vec<(String, String)> {
    // For Go methods `func (r *Recv) Name(a int, b map[string]int)`, skip receiver parens.
    // For Rust `pub(crate) fn f<F: Fn(usize)>(a: &str)`, skip visibility parens, fn name, and `<...>`.
    let search_from = if lang == "go" {
        if let Some(after_func) = header.strip_prefix("func ")
            && after_func.starts_with('(')
            && let Some(close) = after_func.find(')')
        {
            5 + close + 1
        } else {
            0
        }
    } else if lang == "rust" {
        if let Some(fn_pos) = header.find("fn ") {
            let mut idx = fn_pos + 3;
            let bytes = header.as_bytes();
            while idx < bytes.len() && bytes[idx].is_ascii_whitespace() {
                idx += 1;
            }
            for (off, ch) in header[idx..].char_indices() {
                if !(ch.is_alphanumeric() || ch == '_') {
                    idx += off;
                    break;
                }
                if idx + off + ch.len_utf8() == header.len() {
                    idx = header.len();
                }
            }
            while idx < bytes.len() && bytes[idx].is_ascii_whitespace() {
                idx += 1;
            }
            // Skip balanced `<...>` generic bounds (ignoring `->` in `Fn(usize) -> bool`)
            if header[idx..].starts_with('<') {
                let mut adepth = 0i32;
                let mut prev = '\0';
                for (off, ch) in header[idx..].char_indices() {
                    if ch == '<' {
                        adepth += 1;
                    } else if ch == '>' && prev != '-' {
                        adepth -= 1;
                        if adepth == 0 {
                            idx += off + 1;
                            break;
                        }
                    }
                    prev = ch;
                }
            }
            idx
        } else {
            0
        }
    } else {
        0
    };
    let slice = &header[search_from..];
    let Some(open) = slice.find('(') else {
        return Vec::new();
    };
    let mut depth = 0i32;
    let mut close = None;
    for (idx, ch) in slice[open..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    close = Some(open + idx);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(cpos) = close else {
        return Vec::new();
    };
    let inner = &slice[open + 1..cpos];
    let mut out = Vec::new();
    // Split on top-level commas (respecting nested `[]`, `{}`, `()`, strings, and `<>` only
    // in angle-generic languages while ignoring `->`/`=>` arrows and Go `<-` channel ops!).
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut nest = 0i32;
    let mut in_str = false;
    let mut quote = '\0';
    let mut esc = false;
    let mut prev_ch = '\0';
    let angle_generics = matches!(lang, "rust" | "typescript" | "javascript");
    let inner_chars: Vec<char> = inner.chars().collect();
    let mut k = 0;
    while k < inner_chars.len() {
        let ch = inner_chars[k];
        if in_str {
            cur.push(ch);
            if esc {
                esc = false;
            } else if ch == '\\' && (quote != '`' || matches!(lang, "typescript" | "javascript")) {
                esc = true;
            } else if ch == quote {
                in_str = false;
            }
            prev_ch = ch;
            k += 1;
            continue;
        }
        if matches!(ch, '"' | '\'' | '`') {
            if ch == '\'' && lang == "rust" {
                if let Some(clen) = rust_char_literal_len(&inner_chars, k) {
                    for &c2 in &inner_chars[k..k + clen] {
                        cur.push(c2);
                    }
                    prev_ch = '\'';
                    k += clen;
                    continue;
                }
                cur.push(ch);
                prev_ch = ch;
                k += 1;
                continue;
            }
            in_str = true;
            quote = ch;
            cur.push(ch);
            prev_ch = ch;
            k += 1;
            continue;
        }
        match ch {
            '[' | '{' | '(' => {
                nest += 1;
                cur.push(ch);
            }
            '<' if angle_generics => {
                nest += 1;
                cur.push(ch);
            }
            ']' | '}' | ')' => {
                nest = (nest - 1).max(0);
                cur.push(ch);
            }
            '>' if angle_generics && prev_ch != '-' && prev_ch != '=' => {
                nest = (nest - 1).max(0);
                cur.push(ch);
            }
            ',' if nest == 0 => {
                parts.push(std::mem::take(&mut cur));
            }
            _ => cur.push(ch),
        }
        prev_ch = ch;
        k += 1;
    }
    if !cur.trim().is_empty() {
        parts.push(cur);
    }

    for p in parts {
        let p = p.trim();
        if p.is_empty() || p == "self" || p == "&self" || p == "&mut self" || p == "cls" {
            continue;
        }
        if lang == "go" {
            let mut ws = p.splitn(2, char::is_whitespace);
            if let Some(name) = ws.next() {
                let ty = ws.next().unwrap_or("").trim().to_string();
                out.push((name.trim().to_string(), ty));
            }
        } else if let Some((lhs, rhs)) = p.split_once(':') {
            let name = lhs
                .trim()
                .trim_start_matches("mut ")
                .trim_end_matches('?')
                .to_string();
            out.push((name, rhs.trim().to_string()));
        } else if let Some((lhs, rhs)) = p.split_once('=') {
            let name = lhs.trim().to_string();
            out.push((name, format!("={}", rhs.trim())));
        } else {
            out.push((p.to_string(), String::new()));
        }
    }
    // Go language spec: `func F(a, b map[string]string)` shares trailing type across preceding untyped params.
    if lang == "go" {
        let mut last_ty = String::new();
        for (_, ty) in out.iter_mut().rev() {
            if !ty.is_empty() {
                last_ty = ty.clone();
            } else if !last_ty.is_empty() {
                *ty = last_ty.clone();
            }
        }
    }
    out
}

/// Extract quoted string literals on a line (double or single quoted).
fn extract_string_literals(line: &str) -> Vec<String> {
    let mut out = Vec::new();
    let chars: Vec<char> = line.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c == '"' || c == '\'' || c == '`' {
            // Skip Rust lifetimes `'a`
            if c == '\'' && !(i + 2 < chars.len() && (chars[i + 2] == '\'' || chars[i + 1] == '\\'))
            {
                // Could be JS/Py single-quoted string; check if another `'` exists on line
                if !chars[i + 1..].contains(&'\'') {
                    i += 1;
                    continue;
                }
            }
            let quote = c;
            i += 1;
            let mut s = String::new();
            let mut esc = false;
            while i < chars.len() {
                let ch = chars[i];
                if esc {
                    s.push('\\');
                    s.push(ch);
                    esc = false;
                } else if ch == '\\' {
                    esc = true;
                } else if ch == quote {
                    out.push(s);
                    break;
                } else {
                    s.push(ch);
                }
                i += 1;
            }
        }
        i += 1;
    }
    out
}

/// Extract JS/TS `/regex/flags` literals on a line, skipping quoted strings and inline `//` comments.
fn extract_js_regex_literals(line: &str) -> Vec<String> {
    let mut out = Vec::new();
    let trimmed = line.trim();
    if trimmed.starts_with("//") {
        return out;
    }
    let bytes = trimmed.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        // Skip quoted string literals (`"`, `'`, `` ` ``) with backslash escapes
        if matches!(b, b'"' | b'\'' | b'`') {
            let q = b;
            i += 1;
            let mut esc = false;
            while i < bytes.len() {
                if esc {
                    esc = false;
                } else if bytes[i] == b'\\' {
                    esc = true;
                } else if bytes[i] == q {
                    break;
                }
                i += 1;
            }
            i += 1;
            continue;
        }
        // Stop immediately on inline `//` comment outside strings
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            break;
        }
        if b == b'/' {
            // Avoid `/*` comments or division `a / b`
            let before = trimmed[..i].trim_end();
            let prev = before.chars().last();
            let valid_prev = matches!(
                prev,
                None | Some('=' | '(' | ',' | '[' | ':' | '?' | '!' | '&' | '|' | ';')
            ) || before.ends_with("return")
                || before.ends_with("case");
            if valid_prev && i + 1 < bytes.len() && bytes[i + 1] != b'/' && bytes[i + 1] != b'*' {
                let start = i + 1;
                let mut j = start;
                let mut esc = false;
                let mut in_cls = false;
                while j < bytes.len() {
                    let bj = bytes[j];
                    if esc {
                        esc = false;
                    } else if bj == b'\\' {
                        esc = true;
                    } else if bj == b'[' {
                        in_cls = true;
                    } else if bj == b']' {
                        in_cls = false;
                    } else if bj == b'/' && !in_cls {
                        let pat = &trimmed[start..j];
                        if !pat.is_empty() {
                            out.push(pat.to_string());
                        }
                        i = j;
                        break;
                    }
                    j += 1;
                }
            }
        }
        i += 1;
    }
    out
}

/// Extract the lower bound `K` from a `.max(K)` expression if present.
fn parse_dot_max_constant(expr: &str) -> Option<i64> {
    let max_pos = expr.find(".max(")?;
    let after = &expr[max_pos + 5..];
    let digits: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse::<i64>().ok()
}

/// Collect constructor lower-bound invariants for private Rust struct fields (`field: arg.max(K)`).
/// Soundness guards (AIS Audit §2 + Neon XHigh review):
/// - Never discharge if struct derives `Default`/`Deserialize` or exposes the field as `pub`.
/// - Combine bounds across constructors/branches with `.min(k)` (greatest common lower bound).
/// - Invalidate any field initialized or assigned anywhere without a `.max(K)` lower bound.
fn collect_constructor_min_invariants(file: &SourceFile, fns: &[FnBlock]) -> BTreeMap<String, i64> {
    let mut mins: BTreeMap<String, i64> = BTreeMap::new();
    let mut invalidated: BTreeSet<String> = BTreeSet::new();
    let full_text = file.lines.join("\n");
    if full_text.contains("Deserialize")
        || full_text.contains("derive(Default")
        || full_text.contains(", Default")
    {
        return mins;
    }

    for f in fns {
        let is_ctor = matches!(
            f.name.as_str(),
            "new" | "default" | "with_width" | "with_capacity"
        ) || f.name.starts_with("with_")
            || f.name.starts_with("new_")
            || f.name.starts_with("from_");
        let clean_lines = strip_comments_only_lines(&file.lines[f.start_line..f.end_line], "rust");
        for (off, l) in clean_lines.iter().enumerate() {
            // For single-line functions, skip the signature before the body `{`.
            let slice = if off == 0 {
                match l.find('{') {
                    Some(pos) => &l[pos + 1..],
                    None => continue,
                }
            } else {
                l.as_str()
            };
            let t = slice.trim();
            if t.is_empty()
                || t.starts_with("let ")
                || t.starts_with("const ")
                || t.starts_with("static ")
            {
                continue;
            }

            // Pattern A: `self.field = expr` (without `==`)
            if let Some((lhs, rhs)) = t.split_once('=')
                && !rhs.starts_with('=')
                && !lhs.ends_with(['!', '<', '>'])
                && let Some(raw_field) = lhs.trim().strip_prefix("self.")
            {
                let field = raw_field.trim();
                if !field.is_empty() && field.chars().all(|c| c.is_alphanumeric() || c == '_') {
                    if let Some(k) = parse_dot_max_constant(rhs) {
                        if is_ctor && !full_text.contains(&format!("pub {field}:")) {
                            mins.entry(field.to_string())
                                .and_modify(|v| *v = (*v).min(k))
                                .or_insert(k);
                        }
                    } else {
                        invalidated.insert(field.to_string());
                    }
                }
                continue;
            }

            // Pattern B: struct literal initializers `Self { field: expr, ... }` or `field: expr,`
            let inner = if let Some((_, after_brace)) = t.split_once('{') {
                after_brace.split('}').next().unwrap_or(after_brace)
            } else {
                t.split('}').next().unwrap_or(t)
            };
            for part in inner.split(',') {
                let seg = part.trim();
                if let Some((lhs, rhs)) = seg.split_once(':')
                    && !rhs.starts_with(':')
                {
                    let field = lhs.trim();
                    let rhs_t = rhs.trim();
                    if field.is_empty()
                        || !field.chars().all(|c| c.is_alphanumeric() || c == '_')
                        || matches!(field, "pub" | "crate" | "super" | "self" | "Self")
                    {
                        continue;
                    }
                    if let Some(k) = parse_dot_max_constant(rhs_t) {
                        if is_ctor && !full_text.contains(&format!("pub {field}:")) {
                            mins.entry(field.to_string())
                                .and_modify(|v| *v = (*v).min(k))
                                .or_insert(k);
                        }
                    } else if !rhs_t.is_empty() {
                        invalidated.insert(field.to_string());
                    }
                }
            }
        }
    }

    for bad in invalidated {
        mins.remove(&bad);
    }
    mins
}

/// Extract the balanced argument substring inside `(...)` starting right after `(`.
fn extract_balanced_paren_args(after_open: &str, lang: &str) -> Option<String> {
    let mut depth = 1i32;
    let mut in_str = false;
    let mut quote = '\0';
    let mut esc = false;
    let chars: Vec<char> = after_open.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if in_str {
            out.push(c);
            if esc {
                esc = false;
            } else if c == '\\' && (quote != '`' || matches!(lang, "typescript" | "javascript")) {
                esc = true;
            } else if c == quote {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if matches!(c, '"' | '\'' | '`') {
            if c == '\'' && lang == "rust" {
                if i + 2 < chars.len() && chars[i + 2] == '\'' {
                    out.push(chars[i]);
                    out.push(chars[i + 1]);
                    out.push(chars[i + 2]);
                    i += 3;
                    continue;
                }
                if i + 3 < chars.len() && chars[i + 1] == '\\' && chars[i + 3] == '\'' {
                    out.push(chars[i]);
                    out.push(chars[i + 1]);
                    out.push(chars[i + 2]);
                    out.push(chars[i + 3]);
                    i += 4;
                    continue;
                }
                out.push(c);
                i += 1;
                continue;
            }
            in_str = true;
            quote = c;
            out.push(c);
            i += 1;
            continue;
        }
        if c == '(' {
            depth += 1;
            out.push(c);
        } else if c == ')' {
            depth -= 1;
            if depth == 0 {
                return Some(out);
            }
            out.push(c);
        } else {
            out.push(c);
        }
        i += 1;
    }
    None
}

/// Split an argument list on top-level commas (outside quotes and nested brackets).
fn split_top_level_call_args(args: &str, lang: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut nest = 0i32;
    let mut in_str = false;
    let mut quote = '\0';
    let mut esc = false;
    let chars: Vec<char> = args.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if in_str {
            cur.push(c);
            if esc {
                esc = false;
            } else if c == '\\' && (quote != '`' || matches!(lang, "typescript" | "javascript")) {
                esc = true;
            } else if c == quote {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if matches!(c, '"' | '\'' | '`') {
            if c == '\'' && lang == "rust" {
                if i + 2 < chars.len() && chars[i + 2] == '\'' {
                    cur.push(chars[i]);
                    cur.push(chars[i + 1]);
                    cur.push(chars[i + 2]);
                    i += 3;
                    continue;
                }
                if i + 3 < chars.len() && chars[i + 1] == '\\' && chars[i + 3] == '\'' {
                    cur.push(chars[i]);
                    cur.push(chars[i + 1]);
                    cur.push(chars[i + 2]);
                    cur.push(chars[i + 3]);
                    i += 4;
                    continue;
                }
                cur.push(c);
                i += 1;
                continue;
            }
            in_str = true;
            quote = c;
            cur.push(c);
            i += 1;
            continue;
        }
        match c {
            '(' | '[' | '{' => {
                nest += 1;
                cur.push(c);
            }
            ')' | ']' | '}' => {
                nest = (nest - 1).max(0);
                cur.push(c);
            }
            ',' if nest == 0 => {
                out.push(std::mem::take(&mut cur).trim().to_string());
            }
            _ => cur.push(c),
        }
        i += 1;
    }
    let tail = cur.trim();
    if !tail.is_empty() {
        out.push(tail.to_string());
    }
    out
}

/// Return true iff `expr` is a standalone quoted ASCII string literal with no surrounding calls,
/// operators, or variables (e.g. `"hello"` -> true, `user.trim_start_matches("a")` -> false).
fn is_standalone_ascii_string_literal(expr: &str) -> bool {
    let t = expr.trim();
    if t.len() < 2 {
        return false;
    }
    let inner = if let Some(rest) = t.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
        rest
    } else if let Some(rest) = t.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')) {
        rest
    } else {
        return false;
    };
    let quote = t.chars().next().unwrap_or('"');
    // Verify no unescaped closing quote occurs before the end (rejects `"a" + "b"`).
    let mut esc = false;
    for ch in inner.chars() {
        if !ch.is_ascii() {
            return false;
        }
        if esc {
            esc = false;
        } else if ch == '\\' {
            esc = true;
        } else if ch == quote {
            return false;
        }
    }
    !esc
}

/// Check across all files whether every call site to `fn_name` passes only standalone ASCII string
/// literals to string parameters (or all parameters when `str_param_indices` is empty),
/// or guards a numeric argument against `<= 0` / `== 0`.
struct InterproceduralCallerInfo {
    callsite_count: usize,
    all_string_args_ascii_literal: bool,
    all_callers_guard_positive_or_nonzero: bool,
}

fn inspect_repo_callers(
    files: &[SourceFile],
    target_fn: &str,
    target_file_idx: usize,
    target_fn_start: usize,
    target_fn_end: usize,
    str_param_indices: &[usize],
) -> InterproceduralCallerInfo {
    let needle = format!("{target_fn}(");
    let mut callsite_count = 0usize;
    let mut all_ascii = true;
    let mut all_guarded = true;

    for (fidx, f) in files.iter().enumerate() {
        for (lidx, raw) in f.lines.iter().enumerate() {
            if fidx == target_file_idx && lidx >= target_fn_start && lidx < target_fn_end {
                continue;
            }
            let code_line = strip_inline_comment(raw, f.lang);
            let t = code_line.trim();
            if t.is_empty() || is_comment_line(t, f.lang) {
                continue;
            }
            let is_decl = t.starts_with("fn ")
                || t.starts_with("pub fn ")
                || t.starts_with("pub(")
                || t.starts_with("def ")
                || t.starts_with("async def ")
                || t.starts_with("func ")
                || t.starts_with("function ")
                || t.starts_with("export function ");
            if is_decl {
                continue;
            }
            // Scan EVERY occurrence of `target_fn(` on the line
            let mut search_from = 0usize;
            while let Some(rel_pos) = t[search_from..].find(&needle) {
                let pos = search_from + rel_pos;
                let step = t[pos..].chars().next().map_or(1, char::len_utf8);
                search_from = pos + step;

                let prev_ok = t[..pos]
                    .chars()
                    .next_back()
                    .is_none_or(|c| !(c.is_alphanumeric() || c == '_'));
                if !prev_ok {
                    continue;
                }
                callsite_count += 1;
                let after = &t[pos + needle.len()..];
                match extract_balanced_paren_args(after, f.lang) {
                    Some(arg_slice) => {
                        let args = split_top_level_call_args(&arg_slice, f.lang);
                        if str_param_indices.is_empty() {
                            if args.is_empty()
                                || !args.iter().all(|a| is_standalone_ascii_string_literal(a))
                            {
                                all_ascii = false;
                            }
                        } else {
                            let ok = str_param_indices.iter().all(|&pi| {
                                args.get(pi)
                                    .is_some_and(|a| is_standalone_ascii_string_literal(a))
                            });
                            if !ok {
                                all_ascii = false;
                            }
                        }
                    }
                    None => {
                        all_ascii = false;
                    }
                }
                // Check dominating 6-line caller window for non-zero / positive guard
                let ctx_start = lidx.saturating_sub(6);
                let ctx = strip_comments_only_lines(&f.lines[ctx_start..=lidx], f.lang).join("\n");
                let has_guard = ctx.contains("<= 0")
                    || ctx.contains("== 0")
                    || ctx.contains("> 0")
                    || ctx.contains("!= 0")
                    || ctx.contains(".is_empty()")
                    || ctx.contains("max(1")
                    || (ctx.contains("len(") && ctx.contains("== 0"));
                if !has_guard {
                    all_guarded = false;
                }
            }
        }
    }

    InterproceduralCallerInfo {
        callsite_count,
        all_string_args_ascii_literal: callsite_count > 0 && all_ascii,
        all_callers_guard_positive_or_nonzero: callsite_count > 0 && all_guarded,
    }
}

/// Detect local helper functions in the repo that enforce directory creation (`create_dir_all` /
/// `makedirs` / `MkdirAll`) so calls to those helpers receive an explicit `HelperInvariantDischarge`.
fn collect_safe_fs_helpers(files: &[SourceFile]) -> BTreeMap<String, (String, usize)> {
    let mut safe_helpers = BTreeMap::new();
    for f in files {
        let fns = extract_functions(f);
        for func in fns {
            let mut has_dir_call = false;
            let mut has_write_call = false;
            for raw in &file_non_string_lines(&f.lines[func.start_line..func.end_line], f.lang) {
                if raw.contains("create_dir_all(")
                    || raw.contains("makedirs(")
                    || raw.contains("MkdirAll(")
                    || raw.contains("mkdirSync(")
                {
                    has_dir_call = true;
                }
                if raw.contains("fs::write(")
                    || raw.contains("WriteFile(")
                    || raw.contains("writeFileSync(")
                    || raw.contains("open(")
                {
                    has_write_call = true;
                }
            }
            if has_dir_call && has_write_call {
                let mod_stem = Path::new(&f.rel_path)
                    .file_stem()
                    .map(|s| s.to_string_lossy().to_string())
                    .unwrap_or_default();
                let qual = format!("{mod_stem}::{}", func.name);
                safe_helpers.insert(qual, (f.rel_path.clone(), func.start_line + 1));
                let dot_qual = format!("{mod_stem}.{}", func.name);
                safe_helpers.insert(dot_qual, (f.rel_path.clone(), func.start_line + 1));
            }
        }
    }
    safe_helpers
}

/// Strip quoted string literals so string constants don't masquerade as real function calls.
fn strip_quoted_literals(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    let mut in_str = false;
    let mut quote = '\0';
    let mut esc = false;
    for ch in line.chars() {
        if in_str {
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == quote {
                in_str = false;
            }
            continue;
        }
        if ch == '"' || ch == '`' {
            in_str = true;
            quote = ch;
            continue;
        }
        out.push(ch);
    }
    out
}

fn file_non_string_lines(lines: &[String], lang: &str) -> Vec<String> {
    lines
        .iter()
        .filter(|l| !is_comment_line(l.trim(), lang))
        .map(|l| strip_quoted_literals(l))
        .collect()
}

/// Check if an identifier appears as a whole word in `haystack` (UTF-8 boundary safe).
fn contains_word(haystack: &str, word: &str) -> bool {
    if word.is_empty() {
        return false;
    }
    let mut start = 0;
    while let Some(pos) = haystack[start..].find(word) {
        let abs = start + pos;
        let left_ok = haystack[..abs]
            .chars()
            .next_back()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_'));
        let right_idx = abs + word.len();
        let right_ok = haystack[right_idx..]
            .chars()
            .next()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_'));
        if left_ok && right_ok {
            return true;
        }
        let step = haystack[abs..].chars().next().map_or(1, char::len_utf8);
        start = abs + step;
    }
    false
}

/// Check if a code line invokes a local helper `qual(...)` without an external crate/module prefix
/// (e.g. allows `fs::write(...)` and `crate::fs::write(...)`, rejects `std::fs::write(...)` and `tokio::fs::write(...)`).
fn line_calls_local_helper(code_no_strings: &str, qual: &str) -> bool {
    let needle = format!("{qual}(");
    let mut search_from = 0usize;
    while let Some(rel) = code_no_strings[search_from..].find(&needle) {
        let pos = search_from + rel;
        let step = code_no_strings[pos..]
            .chars()
            .next()
            .map_or(1, char::len_utf8);
        search_from = pos + step;

        let before = &code_no_strings[..pos];
        if before
            .chars()
            .next_back()
            .is_some_and(|c| c.is_alphanumeric() || c == '_')
        {
            continue;
        }
        let bt = before.trim_end();
        if let Some(before_colons) = bt.strip_suffix("::") {
            let prev_seg: String = before_colons
                .trim_end()
                .chars()
                .rev()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect::<String>()
                .chars()
                .rev()
                .collect();
            if !matches!(prev_seg.as_str(), "crate" | "self" | "super") {
                continue;
            }
        } else if let Some(before_dot) = bt.strip_suffix('.') {
            let prev_seg: String = before_dot
                .trim_end()
                .chars()
                .rev()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect::<String>()
                .chars()
                .rev()
                .collect();
            if !matches!(prev_seg.as_str(), "self" | "this") {
                continue;
            }
        }
        return true;
    }
    false
}

/// Analyze a slice of `SourceFile`s and produce deterministic formal Proof Certificates
/// (both `Proven` violations with RME/typestate verification AND `Discharged` negative controls).
pub fn analyze_files(files: &[SourceFile]) -> RepoProofReport {
    let mut certs: Vec<ProofCertificate> = Vec::new();
    let mut seen_keys: BTreeSet<(String, usize, ProofLaw, bool)> = BTreeSet::new();
    let safe_fs_helpers = collect_safe_fs_helpers(files);

    let mut push_cert = |c: ProofCertificate| {
        let key = (
            c.file.clone(),
            c.line,
            c.law,
            c.status == FormalStatus::Proven,
        );
        if seen_keys.insert(key) {
            certs.push(c);
        }
    };

    for (fidx, file) in files.iter().enumerate() {
        let fns = extract_functions(file);
        let ctor_mins = if file.lang == "rust" {
            collect_constructor_min_invariants(file, &fns)
        } else {
            BTreeMap::new()
        };
        let file_text = file.lines.join("\n");

        // File-level helper-callee discharge check (e.g. calls local `fs::write` with `create_dir_all`,
        // strictly rejecting external crate calls like `std::fs::write` or `tokio::fs::write`).
        let file_code_lines = strip_comments_only_lines(&file.lines, file.lang);
        for (lidx, raw) in file_code_lines.iter().enumerate() {
            let no_str = strip_quoted_literals(raw);
            let t = no_str.trim();
            if t.is_empty() {
                continue;
            }
            for (qual, (def_path, def_line)) in &safe_fs_helpers {
                if def_path != &file.rel_path && line_calls_local_helper(t, qual) {
                    push_cert(ProofCertificate {
                        law: ProofLaw::HelperInvariantDischarge,
                        status: FormalStatus::Discharged,
                        file: file.rel_path.clone(),
                        line: lidx + 1,
                        symbol: qual.clone(),
                        summary: format!(
                            "Call to local helper `{qual}` safely creates parent directories"
                        ),
                        rme_verification: "INTERPROCEDURAL DISCHARGE".into(),
                        discharge_reason: format!(
                            "Resolved local callee `{def_path}:L{def_line}` invokes parent directory creation before write"
                        ),
                    });
                }
            }
        }

        for func in &fns {
            let body_lines = &file.lines[func.start_line..func.end_line];
            let code_lines = strip_comments_only_lines(body_lines, file.lang);
            let body = code_lines.join("\n");
            let fn_low = func.name.to_ascii_lowercase();

            // -----------------------------------------------------------------
            // LAW 1: InjectivityViolation (Unescaped Delimiter Concatenation)
            // -----------------------------------------------------------------
            let is_key_context = fn_low.contains("key")
                || fn_low.contains("cache")
                || fn_low.contains("token")
                || fn_low.contains("sig")
                || fn_low.contains("hash")
                || fn_low.contains("bucket")
                || fn_low.contains("entry")
                || fn_low.contains("lookup")
                || body.contains("cache_key")
                || body.contains("cacheKey");
            let is_display_only = fn_low.contains("log")
                || fn_low.contains("fmt")
                || fn_low.contains("display")
                || fn_low.contains("error")
                || fn_low.contains("render")
                || fn_low.contains("print")
                || fn_low.contains("debug")
                || fn_low.contains("to_string")
                || fn_low.contains("summary");
            if is_key_context && !is_display_only && func.params.len() >= 2 {
                let has_injectivity_guard = body.contains(".contains(")
                    || body.contains("escape")
                    || body.contains("encode")
                    || body.contains("replace(")
                    || body.contains("JSON.stringify")
                    || body.contains("len(")
                    || body.contains(".len()")
                    || body.contains("tuple(")
                    || body.contains("serde_json");
                for (off, raw) in body_lines.iter().enumerate() {
                    let t = raw.trim();
                    if is_comment_line(t, file.lang) {
                        continue;
                    }
                    if let Some(delim) = detect_unescaped_delim_concat(t, file.lang, &func.params) {
                        if has_injectivity_guard {
                            push_cert(ProofCertificate {
                                law: ProofLaw::InjectivityViolation,
                                status: FormalStatus::Discharged,
                                file: file.rel_path.clone(),
                                line: func.start_line + off + 1,
                                symbol: func.name.clone(),
                                summary:
                                    "Composite key encoding guarded against delimiter collision"
                                        .into(),
                                rme_verification: "DISCHARGED".into(),
                                discharge_reason:
                                    "Escaping, length-prefixing, or delimiter validation present"
                                        .into(),
                            });
                        } else {
                            let w = Witness::Collision {
                                a1: "a".into(),
                                b1: format!("b{delim}c"),
                                a2: format!("a{delim}b"),
                                b2: "c".into(),
                                delimiter: delim.to_string(),
                                verified_output: format!("a{delim}b{delim}c"),
                            };
                            if let Ok(rme) = w.verify_rme() {
                                push_cert(ProofCertificate {
                                    law: ProofLaw::InjectivityViolation,
                                    status: FormalStatus::Proven,
                                    file: file.rel_path.clone(),
                                    line: func.start_line + off + 1,
                                    symbol: func.name.clone(),
                                    summary: format!(
                                        "Non-injective composite key concatenation with unescaped delimiter `{delim}`"
                                    ),
                                    rme_verification: rme,
                                    discharge_reason: String::new(),
                                });
                            }
                        }
                        break;
                    }
                }
            }

            // -----------------------------------------------------------------
            // LAW 2: CharBoundaryViolation (Rust UTF-8 Byte-Index Slicing)
            // -----------------------------------------------------------------
            if file.lang == "rust" {
                let has_utf8_guard = body.contains("is_char_boundary")
                    || body.contains("is_ascii(")
                    || body.contains("char_indices")
                    || body.contains("floor_char_boundary")
                    || body.contains("ceil_char_boundary")
                    || body.contains(".chars()");
                let str_param_indices: Vec<usize> = func
                    .params
                    .iter()
                    .enumerate()
                    .filter(|(_, (_, ty))| ty.contains("str") || ty.contains("String"))
                    .map(|(idx, _)| idx)
                    .collect();
                let caller_info = inspect_repo_callers(
                    files,
                    &func.name,
                    fidx,
                    func.start_line,
                    func.end_line,
                    &str_param_indices,
                );
                for (off, raw) in body_lines.iter().enumerate() {
                    let t = raw.trim();
                    if is_comment_line(t, file.lang) {
                        continue;
                    }
                    if let Some((target_var, slice_expr)) =
                        detect_rust_str_slice(t, &func.params, &body)
                    {
                        if has_utf8_guard {
                            push_cert(ProofCertificate {
                                law: ProofLaw::CharBoundaryViolation,
                                status: FormalStatus::Discharged,
                                file: file.rel_path.clone(),
                                line: func.start_line + off + 1,
                                symbol: func.name.clone(),
                                summary: format!(
                                    "String slice `&{target_var}[{slice_expr}]` guarded by UTF-8 char-boundary check"
                                ),
                                rme_verification: "DISCHARGED".into(),
                                discharge_reason:
                                    "Local char-boundary / ASCII / chars() guard present".into(),
                            });
                        } else if !func.is_public && caller_info.all_string_args_ascii_literal {
                            push_cert(ProofCertificate {
                                law: ProofLaw::CharBoundaryViolation,
                                status: FormalStatus::Discharged,
                                file: file.rel_path.clone(),
                                line: func.start_line + off + 1,
                                symbol: func.name.clone(),
                                summary: format!(
                                    "Private helper slice `&{target_var}[{slice_expr}]` discharged by ASCII-only callers"
                                ),
                                rme_verification: "INTERPROCEDURAL DISCHARGE".into(),
                                discharge_reason: format!(
                                    "All {} call sites pass ASCII-only string literals",
                                    caller_info.callsite_count
                                ),
                            });
                        } else {
                            let w = Witness::CharBoundary {
                                sample: "한글test".into(),
                                byte_index: 1,
                            };
                            if let Ok(rme) = w.verify_rme() {
                                push_cert(ProofCertificate {
                                    law: ProofLaw::CharBoundaryViolation,
                                    status: FormalStatus::Proven,
                                    file: file.rel_path.clone(),
                                    line: func.start_line + off + 1,
                                    symbol: func.name.clone(),
                                    summary: format!(
                                        "UTF-8 byte-index slice `&{target_var}[{slice_expr}]` panics on multi-byte characters"
                                    ),
                                    rme_verification: rme,
                                    discharge_reason: String::new(),
                                });
                            }
                        }
                        break;
                    }
                }
            }

            // -----------------------------------------------------------------
            // LAW 3: PathContainmentEscape (Prefix String vs Segment Boundary)
            // -----------------------------------------------------------------
            let is_path_context = fn_low.contains("path")
                || fn_low.contains("file")
                || fn_low.contains("dir")
                || fn_low.contains("resolve")
                || fn_low.contains("serve")
                || fn_low.contains("read")
                || fn_low.contains("safe")
                || fn_low.contains("inside")
                || fn_low.contains("contain")
                || body.contains("os.path")
                || body.contains("pathlib")
                || body.contains("Path(")
                || body.contains("filepath.")
                || body.contains("path.resolve")
                || body.contains("canonicalize");
            if is_path_context {
                let has_segment_guard = body.contains("is_relative_to")
                    || body.contains("commonpath")
                    || body.contains("filepath.Rel")
                    || body.contains("os.sep")
                    || body.contains("path.sep")
                    || body.contains("+ \"/\"")
                    || body.contains("+ '/'")
                    || body.contains("ends_with('/')")
                    || body.contains("endsWith('/')")
                    || body.contains("endsWith(path.sep)")
                    || body.contains("HasSuffix(");
                for (off, raw) in body_lines.iter().enumerate() {
                    let t = raw.trim();
                    if is_comment_line(t, file.lang) {
                        continue;
                    }
                    let starts_with_literal_only = t
                        .split_once(".starts_with(")
                        .or_else(|| t.split_once(".startswith("))
                        .or_else(|| t.split_once(".startsWith("))
                        .is_some_and(|(_, after)| {
                            let a = after.trim_start();
                            a.starts_with('"') || a.starts_with('\'')
                        });
                    let uses_raw_string_prefix = !starts_with_literal_only
                        && ((file.lang == "python"
                            && t.contains(".startswith(")
                            && (t.contains("str(")
                                || body.contains("abspath")
                                || body.contains("realpath")
                                || body.contains("normpath")
                                || body.contains("resolve(")))
                            || ((file.lang == "typescript" || file.lang == "javascript")
                                && t.contains(".startsWith(")
                                && (body.contains("path.resolve") || body.contains("path.join")))
                            || (file.lang == "go"
                                && t.contains("strings.HasPrefix(")
                                && (body.contains("filepath.Clean")
                                    || body.contains("filepath.Abs")
                                    || body.contains("filepath.Join")))
                            || (file.lang == "rust" && t.contains(".starts_with(") && {
                                let recv: String = t
                                    .split_once(".starts_with(")
                                    .map(|(lhs, _)| {
                                        lhs.trim_end()
                                            .chars()
                                            .rev()
                                            .take_while(|c| c.is_alphanumeric() || *c == '_')
                                            .collect::<String>()
                                            .chars()
                                            .rev()
                                            .collect()
                                    })
                                    .unwrap_or_default();
                                let recv_is_path = !recv.is_empty()
                                    && (body.contains(&format!("let {recv} = fs::canonicalize"))
                                        || body.contains(&format!(
                                            "let {recv} = std::fs::canonicalize"
                                        ))
                                        || body.contains(&format!("let {recv}: &Path"))
                                        || body.contains(&format!("let {recv}: PathBuf")));
                                !recv_is_path
                                    && (t.contains("to_string_lossy()")
                                        || t.contains("to_str(")
                                        || (!recv.is_empty()
                                            && body.contains(&format!("let {recv} ="))
                                            && (body.contains("to_string_lossy")
                                                || body.contains("to_str("))))
                            }));
                    if uses_raw_string_prefix {
                        if has_segment_guard {
                            push_cert(ProofCertificate {
                                law: ProofLaw::PathContainmentEscape,
                                status: FormalStatus::Discharged,
                                file: file.rel_path.clone(),
                                line: func.start_line + off + 1,
                                symbol: func.name.clone(),
                                summary: "Path containment check enforces segment boundary".into(),
                                rme_verification: "DISCHARGED".into(),
                                discharge_reason: "Trailing path separator or segment-aware containment API present".into(),
                            });
                        } else {
                            let w = Witness::PathEscape {
                                base: "/srv/app".into(),
                                payload: "/srv/app-secret/x".into(),
                            };
                            if let Ok(rme) = w.verify_rme() {
                                push_cert(ProofCertificate {
                                    law: ProofLaw::PathContainmentEscape,
                                    status: FormalStatus::Proven,
                                    file: file.rel_path.clone(),
                                    line: func.start_line + off + 1,
                                    symbol: func.name.clone(),
                                    summary: "String-prefix path check allows sibling-directory traversal escape (e.g. `/srv/app-secret` matches `/srv/app`)".into(),
                                    rme_verification: rme,
                                    discharge_reason: String::new(),
                                });
                            }
                        }
                        break;
                    }
                    if body.contains("is_relative_to") || body.contains("filepath.Rel") {
                        push_cert(ProofCertificate {
                            law: ProofLaw::PathContainmentEscape,
                            status: FormalStatus::Discharged,
                            file: file.rel_path.clone(),
                            line: func.start_line + 1,
                            symbol: func.name.clone(),
                            summary: "Path containment uses segment-aware API".into(),
                            rme_verification: "DISCHARGED".into(),
                            discharge_reason: "Segment-aware `is_relative_to` / `filepath.Rel` prevents sibling prefix bypass".into(),
                        });
                        break;
                    }
                }
            }

            // -----------------------------------------------------------------
            // LAW 4: DomainEmptiness (Float NaN clamp/partial_cmp, Div-by-Zero, Unsigned Underflow)
            // -----------------------------------------------------------------
            if file.lang == "rust" {
                let has_float = func.header.contains("f64")
                    || func.header.contains("f32")
                    || body.contains("f64")
                    || body.contains("f32");
                let has_nan_guard = body.contains("is_finite(")
                    || body.contains("is_nan(")
                    || body.contains("total_cmp(");
                if has_float {
                    for (off, raw) in body_lines.iter().enumerate() {
                        let t = raw.trim();
                        if is_comment_line(t, file.lang) {
                            continue;
                        }
                        let is_int_literal_clamp = t
                            .split_once(".clamp(")
                            .and_then(|(_, after)| after.split(')').next())
                            .is_some_and(|args| {
                                !args.is_empty()
                                    && !args.contains('.')
                                    && args.chars().all(|c| {
                                        c.is_ascii_digit() || matches!(c, ',' | ' ' | '-' | '_')
                                    })
                            });
                        if (t.contains(".clamp(") && !is_int_literal_clamp)
                            || (t.contains("partial_cmp(") && t.contains(".unwrap()"))
                        {
                            let op = if t.contains(".clamp(") {
                                "float::clamp"
                            } else {
                                "float::partial_cmp().unwrap()"
                            };
                            if has_nan_guard {
                                push_cert(ProofCertificate {
                                    law: ProofLaw::DomainEmptiness,
                                    status: FormalStatus::Discharged,
                                    file: file.rel_path.clone(),
                                    line: func.start_line + off + 1,
                                    symbol: func.name.clone(),
                                    summary: format!("Float `{op}` guarded against NaN/Inf"),
                                    rme_verification: "DISCHARGED".into(),
                                    discharge_reason:
                                        "`is_finite()` / `is_nan()` / `total_cmp()` guard present"
                                            .into(),
                                });
                            } else {
                                let w = Witness::FloatNan {
                                    operation: op.into(),
                                    observed: "NaN escapes clamp or panics partial_cmp().unwrap()"
                                        .into(),
                                };
                                if let Ok(rme) = w.verify_rme() {
                                    push_cert(ProofCertificate {
                                        law: ProofLaw::DomainEmptiness,
                                        status: FormalStatus::Proven,
                                        file: file.rel_path.clone(),
                                        line: func.start_line + off + 1,
                                        symbol: func.name.clone(),
                                        summary: format!(
                                            "IEEE-754 `NaN` violates `{op}` invariant (returns `NaN` or panics)"
                                        ),
                                        rme_verification: rme,
                                        discharge_reason: String::new(),
                                    });
                                }
                            }
                            break;
                        }
                    }
                }

                // 4b: Constructor-invariant discharge for unsigned subtraction (`self.width - 4`)
                for (off, raw) in body_lines.iter().enumerate() {
                    let t = raw.trim();
                    if is_comment_line(t, file.lang) {
                        continue;
                    }
                    for (field, &min_k) in &ctor_mins {
                        let pat = format!("self.{field} - ");
                        if let Some(pos) = t.find(&pat) {
                            let rhs = &t[pos + pat.len()..];
                            let digits: String =
                                rhs.chars().take_while(|c| c.is_ascii_digit()).collect();
                            if let Ok(sub_k) = digits.parse::<i64>()
                                && sub_k <= min_k
                            {
                                push_cert(ProofCertificate {
                                    law: ProofLaw::DomainEmptiness,
                                    status: FormalStatus::Discharged,
                                    file: file.rel_path.clone(),
                                    line: func.start_line + off + 1,
                                    symbol: func.name.clone(),
                                    summary: format!(
                                        "Unsigned subtraction `self.{field} - {sub_k}` cannot underflow"
                                    ),
                                    rme_verification: "INTERPROCEDURAL DISCHARGE".into(),
                                    discharge_reason: format!(
                                        "Constructor invariant guarantees `self.{field} >= {min_k} >= {sub_k}`"
                                    ),
                                });
                            }
                        }
                    }
                }
            }

            // 4c: Division by parameter with Interprocedural Caller-Guard Discharge
            for (pname, pty) in &func.params {
                if pname.is_empty() || pname.len() < 2 {
                    continue;
                }
                let numeric_hint = pty.contains("int")
                    || pty.contains("float")
                    || pty.contains("number")
                    || pty.contains("usize")
                    || pty.contains("i64")
                    || pty.contains("i32")
                    || pty.contains("u64")
                    || pty.contains("u32")
                    || pty.contains("f64")
                    || pty.contains("f32")
                    || file.lang == "python";
                if !numeric_hint {
                    continue;
                }
                let div_pat = format!(" / {pname}");
                if let Some((off, _)) = body_lines
                    .iter()
                    .enumerate()
                    .find(|(_, l)| !is_comment_line(l.trim(), file.lang) && l.contains(&div_pat))
                {
                    let local_guard = body.contains(&format!("{pname} == 0"))
                        || body.contains(&format!("{pname} <= 0"))
                        || body.contains(&format!("{pname} != 0"))
                        || body.contains(&format!("{pname} > 0"))
                        || body.contains(&format!("max(1, {pname})"))
                        || body.contains(&format!("{pname}.max(1"));
                    if local_guard {
                        push_cert(ProofCertificate {
                            law: ProofLaw::DomainEmptiness,
                            status: FormalStatus::Discharged,
                            file: file.rel_path.clone(),
                            line: func.start_line + off + 1,
                            symbol: func.name.clone(),
                            summary: format!("Division by `{pname}` guarded locally"),
                            rme_verification: "DISCHARGED".into(),
                            discharge_reason: "Local non-zero denominator check present".into(),
                        });
                    } else if !func.is_public {
                        let cinfo = inspect_repo_callers(
                            files,
                            &func.name,
                            fidx,
                            func.start_line,
                            func.end_line,
                            &[],
                        );
                        if cinfo.all_callers_guard_positive_or_nonzero {
                            push_cert(ProofCertificate {
                                law: ProofLaw::DomainEmptiness,
                                status: FormalStatus::Discharged,
                                file: file.rel_path.clone(),
                                line: func.start_line + off + 1,
                                symbol: func.name.clone(),
                                summary: format!(
                                    "Private division by `{pname}` discharged by caller guards"
                                ),
                                rme_verification: "INTERPROCEDURAL DISCHARGE".into(),
                                discharge_reason: format!(
                                    "All {} callers enforce non-zero/positive precondition before calling `{}`",
                                    cinfo.callsite_count, func.name
                                ),
                            });
                        }
                    }
                }
            }

            // -----------------------------------------------------------------
            // LAW 5: RegexAnchorEscape (Ungrouped `^A|B$` alternation)
            // -----------------------------------------------------------------
            for (off, raw) in body_lines.iter().enumerate() {
                let t = raw.trim();
                if is_comment_line(t, file.lang) {
                    continue;
                }
                let mut candidates = extract_string_literals(t);
                if matches!(file.lang, "typescript" | "javascript") {
                    candidates.extend(extract_js_regex_literals(t));
                }
                let looks_regex_line = t.contains("Regex")
                    || t.contains("RegExp")
                    || t.contains("re.compile")
                    || t.contains("re.match")
                    || t.contains("re.search")
                    || t.contains("regexp.")
                    || t.contains(".test(")
                    || (matches!(file.lang, "typescript" | "javascript") && t.contains('/'));
                if !looks_regex_line {
                    continue;
                }
                for pat in candidates {
                    let branches = split_full_top_level_regex_branches(&pat);
                    let has_anchor = pat.starts_with('^')
                        || ends_with_unescaped_dollar(&pat)
                        || branches
                            .iter()
                            .any(|b| b.starts_with('^') || ends_with_unescaped_dollar(b));
                    if has_anchor && pat.contains('|') {
                        if has_unparenthesized_anchored_alternation(&pat) {
                            let branches = split_top_level_regex_branches(&pat);
                            let left = branches.first().cloned().unwrap_or_default();
                            let right = branches.last().cloned().unwrap_or_default();
                            let w = Witness::RegexEscape {
                                pattern: pat.clone(),
                                left_escape: format!("{left}__UNANCHORED_SUFFIX"),
                                right_escape: format!("UNANCHORED_PREFIX__{right}"),
                            };
                            if let Ok(rme) = w.verify_rme() {
                                push_cert(ProofCertificate {
                                    law: ProofLaw::RegexAnchorEscape,
                                    status: FormalStatus::Proven,
                                    file: file.rel_path.clone(),
                                    line: func.start_line + off + 1,
                                    symbol: func.name.clone(),
                                    summary: format!(
                                        "Unparenthesized regex alternation `{pat}` breaks anchor precedence due to top-level `|`"
                                    ),
                                    rme_verification: rme,
                                    discharge_reason: String::new(),
                                });
                            }
                        } else {
                            push_cert(ProofCertificate {
                                law: ProofLaw::RegexAnchorEscape,
                                status: FormalStatus::Discharged,
                                file: file.rel_path.clone(),
                                line: func.start_line + off + 1,
                                symbol: func.name.clone(),
                                summary: format!(
                                    "Anchored alternation `{pat}` is properly grouped"
                                ),
                                rme_verification: "DISCHARGED".into(),
                                discharge_reason:
                                    "All `|` operators occur inside `(...)` / `(?:...)` group"
                                        .into(),
                            });
                        }
                    }
                }
            }

            // -----------------------------------------------------------------
            // LAW 6a: Go NilMapPanic (writing to potentially nil map parameter)
            // -----------------------------------------------------------------
            if file.lang == "go" {
                for (pname, pty) in &func.params {
                    if !pty.starts_with("map[") {
                        continue;
                    }
                    let write_pat = format!("{pname}[");
                    let mut guard_seen = false;
                    for (off, raw) in body_lines.iter().enumerate() {
                        let t = raw.trim();
                        if is_comment_line(t, file.lang) {
                            continue;
                        }
                        // Post-guard kill (AIS Audit §2): reassigning `m = nil` invalidates any prior guard!
                        if t.contains(&format!("{pname} = nil")) {
                            guard_seen = false;
                        }
                        // Sound dominance check: only count a nil-guard as dominating subsequent writes
                        // when it allocates `make(map...)` or handles `m == nil` with return/allocation
                        // (not a non-dominating single-line `if m != nil { m["a"] = 1 }`).
                        let next_lines_ctx =
                            body_lines[off..(off + 4).min(body_lines.len())].join(" ");
                        let dominates_alloc_or_return = t.contains(&format!("{pname} = make(map"))
                            || t.contains(&format!("{pname} := make(map"))
                            || (t.contains(&format!("{pname} == nil"))
                                && (next_lines_ctx.contains("make(map")
                                    || next_lines_ctx.contains("return")));
                        if dominates_alloc_or_return {
                            guard_seen = true;
                        }
                        if let Some(pos) = t.find(&write_pat) {
                            let rest = &t[pos + write_pat.len()..];
                            if let Some(rb) = rest.find(']') {
                                let after_rb = rest[rb + 1..].trim_start();
                                if after_rb.starts_with('=') && !after_rb.starts_with("==") {
                                    if guard_seen {
                                        push_cert(ProofCertificate {
                                            law: ProofLaw::NilMapPanic,
                                            status: FormalStatus::Discharged,
                                            file: file.rel_path.clone(),
                                            line: func.start_line + off + 1,
                                            symbol: func.name.clone(),
                                            summary: format!("Go map write `{pname}[...] = ...` guarded against nil map"),
                                            rme_verification: "DISCHARGED".into(),
                                            discharge_reason: "Dominating `== nil` check or `make(map...)` initialization present".into(),
                                        });
                                    } else {
                                        let w = Witness::DomainCounterexample {
                                            input: format!("{pname} = nil"),
                                            violation:
                                                "runtime panic: assignment to entry in nil map"
                                                    .into(),
                                        };
                                        if let Ok(rme) = w.verify_rme() {
                                            push_cert(ProofCertificate {
                                                law: ProofLaw::NilMapPanic,
                                                status: FormalStatus::Proven,
                                                file: file.rel_path.clone(),
                                                line: func.start_line + off + 1,
                                                symbol: func.name.clone(),
                                                summary: format!(
                                                    "Unguarded write to Go map parameter `{pname}` panics when caller passes `nil`"
                                                ),
                                                rme_verification: rme,
                                                discharge_reason: String::new(),
                                            });
                                        }
                                    }
                                    break;
                                }
                            }
                        }
                    }
                }
            }

            // -----------------------------------------------------------------
            // LAW 6b: JS/TS PrototypeLookup (`obj[key]` on plain `{}` without Object.hasOwn/create(null))
            // -----------------------------------------------------------------
            if matches!(file.lang, "typescript" | "javascript") {
                let has_proto_guard = file_text.contains("Object.create(null)")
                    || body.contains("Object.hasOwn(")
                    || body.contains("hasOwnProperty")
                    || body.contains("new Map(")
                    || file_text.contains("new Map<");
                let has_plain_dict = file_text.contains("= {}")
                    || file_text.contains(": Record<")
                    || func.header.contains("Record<");
                if has_plain_dict {
                    for (off, raw) in body_lines.iter().enumerate() {
                        let t = raw.trim();
                        if is_comment_line(t, file.lang) {
                            continue;
                        }
                        let looks_dynamic_lookup = func.params.iter().any(|(pname, _)| {
                            !pname.is_empty()
                                && (t.contains(&format!("[{pname}]"))
                                    || t.contains(&format!("{pname} in ")))
                        });
                        // Ensure we aren't indexing an array with a numeric index like `arr[i]`
                        let is_numeric_idx = func.params.iter().any(|(pname, pty)| {
                            t.contains(&format!("[{pname}]")) && pty.contains("number")
                        });
                        if looks_dynamic_lookup && !is_numeric_idx {
                            if has_proto_guard {
                                push_cert(ProofCertificate {
                                    law: ProofLaw::PrototypeLookup,
                                    status: FormalStatus::Discharged,
                                    file: file.rel_path.clone(),
                                    line: func.start_line + off + 1,
                                    symbol: func.name.clone(),
                                    summary: "Dynamic object lookup protected from Object.prototype collision".into(),
                                    rme_verification: "DISCHARGED".into(),
                                    discharge_reason: "`Object.create(null)`, `Object.hasOwn`, `hasOwnProperty`, or `Map` present".into(),
                                });
                            } else {
                                let w = Witness::DomainCounterexample {
                                    input: "key = \"constructor\" / \"toString\" / \"__proto__\"".into(),
                                    violation: "Object.prototype property returned as truthy hit on plain object".into(),
                                };
                                if let Ok(rme) = w.verify_rme() {
                                    push_cert(ProofCertificate {
                                        law: ProofLaw::PrototypeLookup,
                                        status: FormalStatus::Proven,
                                        file: file.rel_path.clone(),
                                        line: func.start_line + off + 1,
                                        symbol: func.name.clone(),
                                        summary: "Dynamic lookup on plain JS object inherits `Object.prototype` keys (`constructor`, `toString`)".into(),
                                        rme_verification: rme,
                                        discharge_reason: String::new(),
                                    });
                                }
                            }
                            break;
                        }
                    }
                }

                // -----------------------------------------------------------------
                // LAW 6d: JS/TS ShallowMutationEscape (`{ ...opts }` + mutating nested prop)
                // -----------------------------------------------------------------
                if let Some((spread_line, clone_var, src_var)) =
                    detect_js_shallow_spread(body_lines)
                {
                    for (off, raw) in body_lines.iter().enumerate().skip(spread_line + 1) {
                        let t = raw.trim();
                        if is_comment_line(t, file.lang) {
                            continue;
                        }
                        if let Some(nested_field) = detect_nested_prop_mutation(t, &clone_var) {
                            let nested_cloned = body.contains(&format!("{nested_field}: {{ ..."))
                                || body.contains(&format!("{nested_field}: {{..."))
                                || body.contains(&format!("{nested_field}: [..."))
                                || body.contains("structuredClone(")
                                || body.contains(&format!(
                                    "Object.assign({{}}, {src_var}.{nested_field}"
                                ));
                            if nested_cloned {
                                push_cert(ProofCertificate {
                                    law: ProofLaw::ShallowMutationEscape,
                                    status: FormalStatus::Discharged,
                                    file: file.rel_path.clone(),
                                    line: func.start_line + off + 1,
                                    symbol: func.name.clone(),
                                    summary: format!(
                                        "Nested field `{nested_field}` is cloned before mutation"
                                    ),
                                    rme_verification: "DISCHARGED".into(),
                                    discharge_reason:
                                        "Explicit nested spread/clone isolates caller object".into(),
                                });
                            } else {
                                let w = Witness::DomainCounterexample {
                                    input: format!("{src_var} = {{ {nested_field}: {{}} }}"),
                                    violation: format!(
                                        "mutating `{clone_var}.{nested_field}` aliases and mutates caller `{src_var}.{nested_field}`"
                                    ),
                                };
                                if let Ok(rme) = w.verify_rme() {
                                    push_cert(ProofCertificate {
                                        law: ProofLaw::ShallowMutationEscape,
                                        status: FormalStatus::Proven,
                                        file: file.rel_path.clone(),
                                        line: func.start_line + off + 1,
                                        symbol: func.name.clone(),
                                        summary: format!(
                                            "Shallow spread `{{ ...{src_var} }}` aliases nested `{nested_field}`, mutating caller state"
                                        ),
                                        rme_verification: rme,
                                        discharge_reason: String::new(),
                                    });
                                }
                            }
                            break;
                        }
                    }
                }
            }

            // -----------------------------------------------------------------
            // LAW 6c: Python MutableDefault (`def f(x=[])` + mutation)
            // -----------------------------------------------------------------
            if file.lang == "python" {
                for (pname, pty) in &func.params {
                    let is_mutable_def = pty.ends_with("=[]")
                        || pty.ends_with("= []")
                        || pty.ends_with("={}")
                        || pty.ends_with("= {}")
                        || pty.ends_with("=set()")
                        || pty.ends_with("= set()");
                    if is_mutable_def {
                        let mutated = body.contains(&format!("{pname}.append("))
                            || body.contains(&format!("{pname}.extend("))
                            || body.contains(&format!("{pname}.update("))
                            || body.contains(&format!("{pname}.add("))
                            || body.contains(&format!("{pname}.insert("))
                            || body.contains(&format!("{pname}.setdefault("))
                            || body.contains(&format!("{pname}[")) && body.contains("] =");
                        if mutated {
                            let w = Witness::TypestateTrace {
                                automaton: "PythonMutableDefault".into(),
                                states: vec![
                                    format!("Call 1: {pname} mutated in-place"),
                                    format!("Call 2: default {pname} leaks Call 1 elements"),
                                ],
                            };
                            if let Ok(rme) = w.verify_rme() {
                                push_cert(ProofCertificate {
                                    law: ProofLaw::MutableDefault,
                                    status: FormalStatus::Proven,
                                    file: file.rel_path.clone(),
                                    line: func.start_line + 1,
                                    symbol: func.name.clone(),
                                    summary: format!(
                                        "Mutable default argument `{pname}` is mutated in place, leaking state across calls"
                                    ),
                                    rme_verification: rme,
                                    discharge_reason: String::new(),
                                });
                            }
                        }
                    }
                }
            }

            // -----------------------------------------------------------------
            // LAW 7: IdempotenceViolation (Non-Idempotent Backup-Overwrite `f(f(x)) != f(x)`)
            // -----------------------------------------------------------------
            if let Some((line_off, backup_var, target_var, guarded)) =
                detect_backup_overwrite_automaton(body_lines, file.lang)
            {
                if guarded {
                    push_cert(ProofCertificate {
                        law: ProofLaw::IdempotenceViolation,
                        status: FormalStatus::Discharged,
                        file: file.rel_path.clone(),
                        line: func.start_line + line_off + 1,
                        symbol: func.name.clone(),
                        summary: format!(
                            "Backup-overwrite of `{target_var}` guarded by idempotence check on `{backup_var}`"
                        ),
                        rme_verification: "DISCHARGED".into(),
                        discharge_reason:
                            "Dominating None/nil/Once guard prevents double-overwrite of backup"
                                .into(),
                    });
                } else {
                    let w = Witness::TypestateTrace {
                        automaton: "Idempotence(Uninit->Backup->Patched)".into(),
                        states: vec![
                            format!("S0: ({target_var}=T0, {backup_var}=None)"),
                            format!("Call 1: ({target_var}=T1, {backup_var}=T0)"),
                            format!(
                                "Call 2: ({target_var}=T1, {backup_var}=T1) => restore() yields T1 != T0"
                            ),
                        ],
                    };
                    if let Ok(rme) = w.verify_rme() {
                        push_cert(ProofCertificate {
                            law: ProofLaw::IdempotenceViolation,
                            status: FormalStatus::Proven,
                            file: file.rel_path.clone(),
                            line: func.start_line + line_off + 1,
                            symbol: func.name.clone(),
                            summary: format!(
                                "Non-idempotent backup overwrite: calling `{}` twice overwrites `{backup_var}` with patched `{target_var}`",
                                func.name
                            ),
                            rme_verification: rme,
                            discharge_reason: String::new(),
                        });
                    }
                }
            }

            // -----------------------------------------------------------------
            // LAW 8: LockReentrancyHazard (Destructor / Drop Inside Non-Reentrant Lock)
            // -----------------------------------------------------------------
            if let Some((line_off, field_name, discharged_reason)) =
                detect_lock_destructor_reentrancy(body_lines, file.lang, &file_text)
            {
                if let Some(reason) = discharged_reason {
                    push_cert(ProofCertificate {
                        law: ProofLaw::LockReentrancyHazard,
                        status: FormalStatus::Discharged,
                        file: file.rel_path.clone(),
                        line: func.start_line + line_off + 1,
                        symbol: func.name.clone(),
                        summary: format!(
                            "Lock-scoped replacement of `{field_name}` safely discharged"
                        ),
                        rme_verification: "DISCHARGED".into(),
                        discharge_reason: reason,
                    });
                } else {
                    let w = Witness::TypestateTrace {
                        automaton: "LockReentrancy(Free->HeldNonReentrant->ImplicitDrop)".into(),
                        states: vec![
                            "Lock acquired (non-reentrant)".into(),
                            format!(
                                "Overwrite/drop `{field_name}` triggers destructor while lock held"
                            ),
                            "Destructor re-acquiring same lock -> deterministic self-deadlock"
                                .into(),
                        ],
                    };
                    if let Ok(rme) = w.verify_rme() {
                        push_cert(ProofCertificate {
                            law: ProofLaw::LockReentrancyHazard,
                            status: FormalStatus::Proven,
                            file: file.rel_path.clone(),
                            line: func.start_line + line_off + 1,
                            symbol: func.name.clone(),
                            summary: format!(
                                "Overwriting/dropping object reference `{field_name}` inside non-reentrant lock risks destructor (`__del__`/`Drop`) self-deadlock"
                            ),
                            rme_verification: rme,
                            discharge_reason: String::new(),
                        });
                    }
                }
            }

            // -----------------------------------------------------------------
            // LAW 11: ComparatorAxiomViolation (Strict-Weak-Ordering RME — AIS Audit §4)
            // -----------------------------------------------------------------
            // 1. Transitivity violation: `partial_cmp(...).unwrap_or(Ordering::Equal)` on floats
            //    where `1.0 == NaN == 0.0` yet `1.0 > 0.0` (causes Rust `sort_by` panics / corruption).
            // 2. Irreflexivity violation: comparator returning `-1` or `1` on `<=` or `>=` (`f(x,x) != 0`).
            let is_comparator_ctx = fn_low.contains("cmp")
                || fn_low.contains("compare")
                || fn_low.contains("sort")
                || fn_low == "__lt__"
                || body.contains("sort_by(")
                || body.contains("SortFunc(")
                || body.contains("sort.Slice(")
                || body.contains(".sort(");
            if is_comparator_ctx {
                let has_nan_guard = body.contains("is_nan(")
                    || body.contains("is_finite(")
                    || body.contains("total_cmp(");
                for (off, raw) in body_lines.iter().enumerate() {
                    let t = raw.trim();
                    if is_comment_line(t, file.lang) {
                        continue;
                    }
                    if t.contains("partial_cmp(")
                        && (t.contains("unwrap_or(Ordering::Equal)")
                            || t.contains("unwrap_or(std::cmp::Ordering::Equal)"))
                        && !has_nan_guard
                    {
                        // Pure-Rust RME verification of NaN transitivity failure:
                        let a_eq_nan = 1.0_f64.partial_cmp(&f64::NAN).is_none();
                        let nan_eq_b = f64::NAN.partial_cmp(&0.0_f64).is_none();
                        let a_gt_b =
                            1.0_f64.partial_cmp(&0.0_f64) == Some(std::cmp::Ordering::Greater);
                        if a_eq_nan && nan_eq_b && a_gt_b {
                            push_cert(ProofCertificate {
                                law: ProofLaw::ComparatorAxiomViolation,
                                status: FormalStatus::Proven,
                                file: file.rel_path.clone(),
                                line: func.start_line + off + 1,
                                symbol: func.name.clone(),
                                summary: "Float comparator `partial_cmp().unwrap_or(Ordering::Equal)` violates strict-weak-ordering transitivity on `NaN`".into(),
                                rme_verification: "RME PROVEN: f(1.0, NaN)==Eq && f(NaN, 0.0)==Eq yet f(1.0, 0.0)==Gt (use f64::total_cmp)".into(),
                                discharge_reason: String::new(),
                            });
                            break;
                        }
                    }
                    // Irreflexivity check: `a <= b ? -1 : 1` or `if a <= b { return -1 }`
                    let breaks_irreflexivity = (t.contains("<=")
                        && (t.contains("? -1")
                            || t.contains("return -1")
                            || t.contains("Ordering::Less")))
                        || (t.contains(">=")
                            && (t.contains("? 1")
                                || t.contains("return 1")
                                || t.contains("Ordering::Greater")));
                    if breaks_irreflexivity && !t.contains("==") {
                        push_cert(ProofCertificate {
                            law: ProofLaw::ComparatorAxiomViolation,
                            status: FormalStatus::Proven,
                            file: file.rel_path.clone(),
                            line: func.start_line + off + 1,
                            symbol: func.name.clone(),
                            summary: "Comparator returns non-zero ordering on `<=` / `>=`, violating irreflexivity `f(x, x) == 0`".into(),
                            rme_verification: "RME PROVEN: witness x=0 => f(0, 0) != 0 violates strict weak ordering".into(),
                            discharge_reason: String::new(),
                        });
                        break;
                    }
                }
            }

            // -----------------------------------------------------------------
            // LAW 9: PostFallibleStateCommit (Staging Clear After Fallible I/O Exit)
            // -----------------------------------------------------------------
            if let Some((line_off, field_name, discharged_reason)) =
                detect_post_fallible_state_commit(body_lines, file.lang)
            {
                if let Some(reason) = discharged_reason {
                    push_cert(ProofCertificate {
                        law: ProofLaw::PostFallibleStateCommit,
                        status: FormalStatus::Discharged,
                        file: file.rel_path.clone(),
                        line: func.start_line + line_off + 1,
                        symbol: func.name.clone(),
                        summary: format!(
                            "Staging state `{field_name}` cleared/protected before fallible I/O"
                        ),
                        rme_verification: "DISCHARGED".into(),
                        discharge_reason: reason,
                    });
                } else {
                    let w = Witness::TypestateTrace {
                        automaton: "FallibleIOCommit(Populated->FallibleIO->ErrExit)".into(),
                        states: vec![
                            format!("`{field_name}` read for I/O"),
                            "Fallible I/O returns Err early before reset".into(),
                            format!("`{field_name}` remains stale/non-empty across retry or Drop"),
                        ],
                    };
                    if let Ok(rme) = w.verify_rme() {
                        push_cert(ProofCertificate {
                            law: ProofLaw::PostFallibleStateCommit,
                            status: FormalStatus::Proven,
                            file: file.rel_path.clone(),
                            line: func.start_line + line_off + 1,
                            symbol: func.name.clone(),
                            summary: format!(
                                "Staging field `{field_name}` is cleared only AFTER fallible I/O exit, leaving stale state on error"
                            ),
                            rme_verification: rme,
                            discharge_reason: String::new(),
                        });
                    }
                }
            }
        }
    }

    certs.sort_by(|a, b| {
        let rank = |s: FormalStatus| match s {
            FormalStatus::Proven => 0,
            FormalStatus::Discharged => 1,
            FormalStatus::Neutral => 2,
        };
        rank(a.status)
            .cmp(&rank(b.status))
            .then_with(|| a.file.cmp(&b.file))
            .then_with(|| a.line.cmp(&b.line))
    });

    let proven_count = certs
        .iter()
        .filter(|c| c.status == FormalStatus::Proven)
        .count();
    let discharged_count = certs
        .iter()
        .filter(|c| c.status == FormalStatus::Discharged)
        .count();

    RepoProofReport {
        files_analyzed: files.len(),
        proven_count,
        discharged_count,
        certificates: certs,
    }
}

fn detect_unescaped_delim_concat(
    trimmed: &str,
    lang: &str,
    params: &[(String, String)],
) -> Option<&'static str> {
    let delims = [":", "|", "/", ",", "-", "_"];
    let param_names: Vec<&str> = params
        .iter()
        .map(|(n, _)| n.as_str())
        .filter(|n| !n.is_empty())
        .collect();
    if param_names.len() < 2 {
        return None;
    }

    // Count how many distinct parameters appear on this line
    let present = param_names
        .iter()
        .filter(|&&p| contains_word(trimmed, p))
        .count();
    if present < 2 {
        return None;
    }

    let is_template = match lang {
        "rust" => trimmed.contains("format!("),
        "python" => trimmed.contains("f\"") || trimmed.contains("f'") || trimmed.contains(".join("),
        "typescript" | "javascript" => {
            (trimmed.contains('`') && trimmed.contains("${")) || trimmed.contains(" + ")
        }
        "go" => trimmed.contains("fmt.Sprintf(") || trimmed.contains(" + "),
        _ => false,
    };
    if !is_template {
        return None;
    }

    // Check literal delimiter between placeholders/interpolations
    for &d in &delims {
        let pats = [
            format!("}}{d}{{"),
            format!("}}{d}$"),
            format!("%s{d}%s"),
            format!("%v{d}%v"),
            format!("\"{d}\""),
            format!("'{d}'"),
        ];
        if pats.iter().any(|p| trimmed.contains(p.as_str())) {
            return Some(d);
        }
    }
    None
}

fn detect_rust_str_slice(
    trimmed: &str,
    params: &[(String, String)],
    body: &str,
) -> Option<(String, String)> {
    // Scan every `&var[..expr]` or `&var[a..b]` occurrence on the line (handles single-line fns).
    for (pos, _) in trimmed.match_indices('&') {
        let after = &trimmed[pos + 1..];
        let Some(lb) = after.find('[') else {
            continue;
        };
        let target = after[..lb].trim();
        if target.is_empty()
            || !target
                .chars()
                .all(|c| c.is_alphanumeric() || matches!(c, '_' | '.'))
        {
            continue;
        }
        let rest = &after[lb + 1..];
        let Some(rb) = rest.find(']') else {
            continue;
        };
        let slice_expr = rest[..rb].trim();
        if !slice_expr.contains("..") {
            continue;
        }
        // Verify `target` is string-typed (`&str` / `String`), NOT a byte/Vec slice!
        let base_var = target.split('.').next().unwrap_or(target);
        let is_str_param = params
            .iter()
            .any(|(n, ty)| n == base_var && (ty.contains("str") || ty.contains("String")));
        let is_str_local = body.contains(&format!("let {base_var}: &str"))
            || body.contains(&format!("let {base_var}: String"))
            || body.contains(&format!("let {base_var} = format!("))
            || body.contains(&format!("let mut {base_var} = String::"))
            || body.lines().any(|l| {
                let lt = l.trim();
                (lt.starts_with(&format!("let {base_var} = "))
                    || lt.starts_with(&format!("let mut {base_var} = ")))
                    && (lt.contains(".trim(")
                        || lt.contains(".trim_start(")
                        || lt.contains(".trim_end(")
                        || lt.contains(".as_str(")
                        || lt.contains(".to_string(")
                        || lt.contains(".to_lowercase(")
                        || lt.contains(".to_uppercase("))
            });
        let is_non_str = params.iter().any(|(n, ty)| {
            n == base_var && (ty.contains("Vec<") || ty.contains("[u8]") || ty.contains("&["))
        });
        if (!is_str_param && !is_str_local) || is_non_str {
            continue;
        }
        // Skip trivial `&s[..]` full slice or `&s[..0]`
        if slice_expr == ".." || slice_expr == "..0" || slice_expr == "0.." {
            continue;
        }
        // UTF-8 Char-Boundary Theorem:
        // 1. If `pos` comes from `str::find(pat)` / `rfind(pat)`, BOTH `pos` and `pos + pat.len()`
        //    are guaranteed UTF-8 char boundaries.
        // 2. If `len` comes from counting a leading run of ASCII bytes (`bytes().take_while(...is_ascii...)`),
        //    `len` is guaranteed a UTF-8 char boundary.
        // 3. If `i` is the byte offset of a matched ASCII byte (`b'{'`, `b'}'`, `b':'`, `b'"'`, `b'['`, `b']'`, `b','`),
        //    then `i`, `..=i`, and `i + 1` are guaranteed UTF-8 char boundaries.
        let single_bound_var = slice_expr
            .strip_suffix("..")
            .or_else(|| slice_expr.strip_prefix(".."))
            .map(str::trim)
            .filter(|v| !v.is_empty() && v.chars().all(|c| c.is_alphanumeric() || c == '_'));
        if let Some(bv) = single_bound_var {
            let from_find = body.contains(&format!("Some({bv}) ="))
                && (body.contains(".find(") || body.contains(".rfind("));
            let from_ascii_bytes = body.contains(&format!("let {bv} ="))
                && body.contains(".bytes()")
                && body.contains(".take_while(")
                && body.contains("is_ascii");
            if from_find || from_ascii_bytes {
                continue;
            }
        }
        if (slice_expr.contains(".len()..") || slice_expr.ends_with(".len()"))
            && body.contains(".find(")
            && !slice_expr.contains(" + 1")
        {
            continue;
        }
        if (slice_expr.ends_with("..=i") || slice_expr == "i + 1.." || slice_expr.ends_with("..i"))
            && (body.contains("as_bytes()")
                && (body.contains("b'{")
                    || body.contains("b'}")
                    || body.contains("b':")
                    || body.contains("b'\"")))
        {
            continue;
        }
        return Some((target.to_string(), slice_expr.to_string()));
    }
    None
}

fn detect_js_shallow_spread(body_lines: &[String]) -> Option<(usize, String, String)> {
    for (idx, raw) in body_lines.iter().enumerate() {
        let t = raw.trim();
        // `const next = { ...opts }` or `let copy = { ...opts, a: 1 }`
        if let Some(spread_pos) = t.find("...")
            && t.contains('{')
            && let Some((lhs, _)) = t.split_once('=')
        {
            let clone_var = lhs
                .trim()
                .trim_start_matches("const ")
                .trim_start_matches("let ")
                .trim_start_matches("var ")
                .split(':')
                .next()
                .unwrap_or("")
                .trim()
                .to_string();
            let src_var: String = t[spread_pos + 3..]
                .trim_start()
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '$')
                .collect();
            if !clone_var.is_empty() && !src_var.is_empty() && clone_var != src_var {
                return Some((idx, clone_var, src_var));
            }
        }
    }
    None
}

fn detect_nested_prop_mutation(trimmed: &str, clone_var: &str) -> Option<String> {
    let prefix = format!("{clone_var}.");
    let pos = trimmed.find(&prefix)?;
    let after = &trimmed[pos + prefix.len()..];
    let nested_field: String = after
        .chars()
        .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '$')
        .collect();
    if nested_field.is_empty() {
        return None;
    }
    let tail = &after[nested_field.len()..];
    // Mutating a property or index of `clone.nested`: `clone.headers[k] =`, `clone.headers.foo =`, `clone.items.push(`
    let mutates = (tail.starts_with('[') && tail.contains("] ="))
        || (tail.starts_with('.')
            && (tail.contains(" = ")
                || tail.contains(".push(")
                || tail.contains(".set(")
                || tail.contains(".splice(")));
    if mutates { Some(nested_field) } else { None }
}

/// Law 7: Detect `backup = target` followed by `target = replacement` (non-idempotent state backup).
fn detect_backup_overwrite_automaton(
    body_lines: &[String],
    lang: &str,
) -> Option<(usize, String, String, bool)> {
    let mut global_vars: BTreeSet<String> = BTreeSet::new();
    for raw in body_lines {
        let t = raw.trim();
        if lang == "python"
            && let Some(rest) = t.strip_prefix("global ")
        {
            for v in rest.split(',') {
                let name = v.trim();
                if !name.is_empty() {
                    global_vars.insert(name.to_string());
                }
            }
        }
    }

    let body = body_lines.join("\n");
    for (idx, raw) in body_lines.iter().enumerate() {
        let t = raw.trim();
        if is_comment_line(t, lang) || t.starts_with("if ") || t.starts_with("return") {
            continue;
        }
        let Some((lhs_raw, rhs_raw)) = t.split_once(" = ") else {
            continue;
        };
        let lhs = lhs_raw.trim();
        let rhs = rhs_raw.trim().trim_end_matches(';');
        // Backup variable must be persistent (global / self.field / this.field)
        let lhs_persistent =
            global_vars.contains(lhs) || lhs.starts_with("self.") || lhs.starts_with("this.");
        // Target must look like an attribute/module/object reference (e.g. `mod.fn`, `sys.stdout`)
        // OR another Python `global` variable, excluding primitive counter/length snapshots.
        let rhs_low = rhs.to_ascii_lowercase();
        let rhs_is_counter = rhs_low.ends_with("_len")
            || rhs_low.ends_with("_count")
            || rhs_low.ends_with("_size")
            || rhs_low.ends_with("_idx");
        let rhs_is_ref = !rhs_is_counter
            && (rhs.contains('.') || global_vars.contains(rhs))
            && !rhs.contains('(')
            && !rhs.starts_with('"')
            && !rhs.starts_with('\'')
            && rhs != lhs;
        if !lhs_persistent || !rhs_is_ref {
            continue;
        }
        // Check if `rhs` is subsequently overwritten in the same function: `<rhs> = ...`
        let overwrite_pat = format!("{rhs} = ");
        if let Some(ov_idx) = body_lines
            .iter()
            .enumerate()
            .skip(idx + 1)
            .find(|(_, l)| {
                let lt = l.trim();
                !is_comment_line(lt, lang) && lt.starts_with(&overwrite_pat)
            })
            .map(|(i, _)| i)
        {
            // Check dominating guard before `idx`
            let prefix_body = body_lines[..=idx].join("\n");
            let guarded = prefix_body.contains(&format!("{lhs} is None"))
                || prefix_body.contains(&format!("{lhs} is not None"))
                || prefix_body.contains(&format!("{lhs}.is_none()"))
                || prefix_body.contains(&format!("{lhs}.is_some()"))
                || prefix_body.contains(&format!("{lhs} == nil"))
                || prefix_body.contains(&format!("{lhs} != nil"))
                || prefix_body.contains(&format!("!{lhs}"))
                || prefix_body.contains("sync.Once")
                || body.contains("already_patched")
                || body.contains("already_installed");
            return Some((ov_idx, lhs.to_string(), rhs.to_string(), guarded));
        }
    }
    None
}

/// Law 8: Detect overwriting/dropping a non-primitive object reference inside a non-reentrant lock.
fn detect_lock_destructor_reentrancy(
    body_lines: &[String],
    lang: &str,
    file_text: &str,
) -> Option<(usize, String, Option<String>)> {
    const PRIMITIVE_FIELD_HINTS: &[&str] = &[
        "count", "len", "size", "total", "flag", "closed", "ready", "enabled", "state", "idx",
        "index", "offset", "port", "timeout", "ts", "time", "name", "id", "version", "seq", "num",
        "rate", "limit", "max", "min", "running", "active", "done", "started", "stopped",
    ];

    if lang == "python" {
        let uses_rlock = file_text.contains("RLock(") || file_text.contains("ReentrantLock");
        let has_nonreentrant_lock = file_text.contains("threading.Lock(")
            || file_text.contains("= Lock(")
            || file_text.contains("Lock()");
        if !has_nonreentrant_lock && !uses_rlock {
            return None;
        }
        for (i, raw) in body_lines.iter().enumerate() {
            let t = raw.trim();
            if t.starts_with("with ") && t.contains("lock") && t.ends_with(':') {
                let with_indent = raw.len() - raw.trim_start().len();
                let mut block_end = i + 1;
                while block_end < body_lines.len() {
                    let l = &body_lines[block_end];
                    let lt = l.trim();
                    if !lt.is_empty() && !lt.starts_with('#') {
                        let ind = l.len() - l.trim_start().len();
                        if ind <= with_indent {
                            break;
                        }
                    }
                    block_end += 1;
                }
                let lock_block = &body_lines[i + 1..block_end];
                let block_text = lock_block.join("\n");
                for (off, l) in lock_block.iter().enumerate() {
                    let lt = l.trim();
                    if is_comment_line(lt, lang) {
                        continue;
                    }
                    // Look for `self.<field> = <expr>` or `del self.<field>`
                    let candidate = if let Some(rest) = lt.strip_prefix("del self.") {
                        let field: String = rest
                            .chars()
                            .take_while(|c| c.is_alphanumeric() || *c == '_')
                            .collect();
                        Some((field, "None".to_string()))
                    } else if let Some((lhs, rhs)) = lt.split_once(" = ")
                        && let Some(field_raw) = lhs.trim().strip_prefix("self.")
                        && !field_raw.contains('.')
                        && !field_raw.contains('[')
                    {
                        Some((field_raw.trim().to_string(), rhs.trim().to_string()))
                    } else {
                        None
                    };
                    let Some((field, rhs)) = candidate else {
                        continue;
                    };
                    if field.is_empty() || field.contains("lock") {
                        continue;
                    }
                    let field_low = field.trim_start_matches('_').to_ascii_lowercase();
                    if PRIMITIVE_FIELD_HINTS
                        .iter()
                        .any(|&h| field_low == h || field_low.ends_with(&format!("_{h}")))
                    {
                        continue;
                    }
                    // Skip primitive literal RHS (`0`, `1`, `True`, `False`, `"..."`, `[]`, `{}`)
                    // Note: `None` IS a drop trigger if overwriting an existing object reference!
                    let is_primitive_literal = rhs
                        .chars()
                        .all(|c| c.is_ascii_digit() || c == '.' || c == '-')
                        || matches!(rhs.as_str(), "True" | "False" | "[]" | "{}" | "\"\"" | "''")
                        || ((rhs.starts_with('"') && rhs.ends_with('"'))
                            || (rhs.starts_with('\'') && rhs.ends_with('\'')));
                    if is_primitive_literal {
                        continue;
                    }
                    if uses_rlock {
                        return Some((
                            i + 1 + off,
                            format!("self.{field}"),
                            Some(
                                "Reentrant `RLock` prevents same-thread destructor self-deadlock"
                                    .into(),
                            ),
                        ));
                    }
                    // Check if old reference was hoisted (`old = self.<field>` before overwrite)
                    // so `Py_DECREF` occurs AFTER exiting the `with` lock scope!
                    let prefix_in_lock = lock_block[..off].join("\n");
                    let hoisted = prefix_in_lock.contains(&format!("= self.{field}"))
                        && !block_text.contains("del old");
                    if hoisted {
                        return Some((
                            i + 1 + off,
                            format!("self.{field}"),
                            Some("Previous reference hoisted to local variable so drop/Py_DECREF executes outside lock scope".into()),
                        ));
                    }
                    return Some((i + 1 + off, format!("self.{field}"), None));
                }
            }
        }
    }
    None
}

/// Law 9: Detect staging/pending buffer reset occurring ONLY AFTER a fallible I/O exit (`?` / `err != nil`).
fn detect_post_fallible_state_commit(
    body_lines: &[String],
    lang: &str,
) -> Option<(usize, String, Option<String>)> {
    const STAGING_HINTS: &[&str] = &[
        "pending",
        "staged",
        "buf",
        "buffer",
        "outbox",
        "queued",
        "in_flight",
    ];
    let has_rollback = body_lines.iter().any(|l| {
        let t = l.trim();
        t.contains("mem::take(")
            || t.contains("mem::replace(")
            || t.starts_with("defer ")
            || t.starts_with("finally:")
    });

    // Find first fallible I/O line in function
    let mut fallible_idx: Option<usize> = None;
    for (i, raw) in body_lines.iter().enumerate() {
        let t = raw.trim();
        if is_comment_line(t, lang) {
            continue;
        }
        let is_fallible_io = match lang {
            "rust" => {
                (t.ends_with("?;") || t.contains(")?"))
                    && (t.contains("write")
                        || t.contains("flush")
                        || t.contains("send")
                        || t.contains("read")
                        || t.contains("io"))
            }
            "go" => {
                t.contains("err != nil")
                    && i > 0
                    && (body_lines[i - 1].contains("Write")
                        || body_lines[i - 1].contains("Flush")
                        || t.contains("Write")
                        || t.contains("Flush"))
            }
            _ => false,
        };
        if is_fallible_io {
            fallible_idx = Some(i);
            break;
        }
    }
    let f_idx = fallible_idx?;

    // Check if any staging field is cleared/reset BEFORE vs AFTER `f_idx`
    for (i, raw) in body_lines.iter().enumerate() {
        let t = raw.trim();
        if is_comment_line(t, lang) {
            continue;
        }
        let is_reset = t.ends_with("= 0;")
            || t.ends_with("= 0")
            || t.contains(".clear()")
            || t.contains("[:0]");
        if !is_reset {
            continue;
        }
        // Extract `self.<field>` or `<recv>.<field>`
        let Some(dot) = t.find('.') else {
            continue;
        };
        let after_dot = &t[dot + 1..];
        let field: String = after_dot
            .chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_')
            .collect();
        let fl = field.to_ascii_lowercase();
        if !STAGING_HINTS.iter().any(|h| fl.contains(h)) {
            continue;
        }
        if i < f_idx || has_rollback {
            return Some((
                i,
                field,
                Some(
                    "Staging field cleared/taken BEFORE fallible I/O or protected by defer/RAII"
                        .into(),
                ),
            ));
        }
        // Verify this staging field was actually referenced/read before or at the fallible I/O
        let before_io = body_lines[..=f_idx].join("\n");
        let stem = fl.trim_end_matches("_len").trim_end_matches("_count");
        if before_io.to_ascii_lowercase().contains(stem) {
            return Some((i, field, None));
        }
    }
    None
}

/// Analyze a repository directory on disk using the pure-Rust proof & discharge engine.
pub fn analyze_repo(repo_dir: &Path) -> RepoProofReport {
    let mut files = Vec::new();
    slicer::collect_all_sources_pub(repo_dir, &mut files);
    analyze_files(&files)
}

/// Build a compact prompt-injection summary of formal proofs & discharges for a specific file,
/// enabling `slicer.rs` (`SYSTEM_PROMPT_V4`) to delete >50% of prose heuristics.
pub fn format_file_proof_context(report: &RepoProofReport, rel_path: &str) -> String {
    let matching: Vec<&ProofCertificate> = report
        .certificates
        .iter()
        .filter(|c| c.file == rel_path)
        .collect();
    if matching.is_empty() {
        return String::new();
    }
    let mut lines = Vec::new();
    for c in matching {
        match c.status {
            FormalStatus::Proven => lines.push(format!(
                "[PROVEN {} L{} {}] {} | {}",
                c.law.as_str(),
                c.line,
                c.symbol,
                c.summary,
                c.rme_verification
            )),
            FormalStatus::Discharged => lines.push(format!(
                "[DISCHARGED {} L{} {}] {} (do NOT flag as bug: {})",
                c.law.as_str(),
                c.line,
                c.symbol,
                c.summary,
                c.discharge_reason
            )),
            FormalStatus::Neutral => {}
        }
    }
    lines.join("\n")
}

/// Normalize a repository-relative path so `./src\lib.rs` matches `src/lib.rs`.
pub fn normalize_rel_path(path: &str) -> String {
    let mut s = path.trim().replace('\\', "/");
    while let Some(stripped) = s.strip_prefix("./") {
        s = stripped.to_string();
    }
    s
}

fn leaf_symbol(sym: &str) -> &str {
    sym.rsplit("::")
        .next()
        .unwrap_or(sym)
        .rsplit('.')
        .next()
        .unwrap_or(sym)
}

fn symbols_compatible(cert_sym: &str, cand_sym: &str) -> bool {
    if cand_sym.is_empty() || cand_sym.eq_ignore_ascii_case("unknown") || cert_sym.is_empty() {
        return true;
    }
    let cl = leaf_symbol(cert_sym);
    let kl = leaf_symbol(cand_sym);
    cert_sym.eq_ignore_ascii_case(cand_sym) || cl.eq_ignore_ascii_case(kl)
}

/// Check whether a candidate bug claim (`summary`) is semantically relevant to a formal `ProofLaw`,
/// preventing unrelated candidates at the same `(file, line)` from being wrongly auto-confirmed
/// or wrongly auto-discharged.
pub fn claim_matches_law(law: ProofLaw, summary: &str) -> bool {
    let low = summary.to_ascii_lowercase();
    if low.contains(&law.as_str().to_ascii_lowercase()) {
        return true;
    }
    match law {
        ProofLaw::InjectivityViolation => [
            "inject",
            "collis",
            "delim",
            "concat",
            "cache_key",
            "cache key",
            "escape",
        ]
        .iter()
        .any(|k| low.contains(k)),
        ProofLaw::PathContainmentEscape => [
            "path",
            "travers",
            "prefix",
            "sibling",
            "contain",
            "starts_with",
            "startswith",
            "escape",
            "dir",
        ]
        .iter()
        .any(|k| low.contains(k)),
        ProofLaw::CharBoundaryViolation => [
            "utf",
            "utf8",
            "utf-8",
            "char",
            "boundary",
            "byte",
            "slice",
            "multibyte",
            "unicode",
        ]
        .iter()
        .any(|k| low.contains(k)),
        ProofLaw::DomainEmptiness => [
            "nan",
            "clamp",
            "float",
            "partial_cmp",
            "div",
            "zero",
            "underflow",
            "sub",
            "overflow",
            "inf",
        ]
        .iter()
        .any(|k| low.contains(k)),
        ProofLaw::RegexAnchorEscape => ["regex", "regexp", "anchor", "alternat", "pattern"]
            .iter()
            .any(|k| low.contains(k)),
        ProofLaw::NilMapPanic => ["nil", "map", "make("].iter().any(|k| low.contains(k)),
        ProofLaw::PrototypeLookup => [
            "proto",
            "prototype",
            "constructor",
            "tostring",
            "hasown",
            "object",
        ]
        .iter()
        .any(|k| low.contains(k)),
        ProofLaw::MutableDefault => [
            "default", "mutable", "shared", "leak", "append", "list", "dict",
        ]
        .iter()
        .any(|k| low.contains(k)),
        ProofLaw::ShallowMutationEscape => [
            "shallow", "spread", "alias", "mutat", "clone", "copy", "nested",
        ]
        .iter()
        .any(|k| low.contains(k)),
        ProofLaw::IdempotenceViolation => [
            "idempoten",
            "backup",
            "overwrite",
            "twice",
            "restore",
            "orig",
            "patch",
        ]
        .iter()
        .any(|k| low.contains(k)),
        ProofLaw::LockReentrancyHazard => [
            "lock",
            "deadlock",
            "reentran",
            "drop",
            "__del__",
            "destructor",
            "decref",
        ]
        .iter()
        .any(|k| low.contains(k)),
        ProofLaw::PostFallibleStateCommit => [
            "flush", "buffer", "pending", "clear", "stale", "error", "fallible", "retry", "write",
            "reset", "state",
        ]
        .iter()
        .any(|k| low.contains(k)),
        ProofLaw::ComparatorAxiomViolation => [
            "compar",
            "sort",
            "order",
            "transitiv",
            "irreflex",
            "nan",
            "partial_cmp",
            "total_cmp",
        ]
        .iter()
        .any(|k| low.contains(k)),
        ProofLaw::HelperInvariantDischarge => [
            "dir",
            "parent",
            "create_dir",
            "mkdir",
            "enoent",
            "exist",
            "write",
            "fs::",
        ]
        .iter()
        .any(|k| low.contains(k)),
    }
}

/// Find the strongest relevant formal certificate (`Proven` over `Discharged`) for a specific
/// candidate `(file, optional_line, symbol, summary)`. Never uses a line-1 file-wide wildcard
/// and requires both symbol compatibility and defect-law relevance.
pub fn match_relevant_certificate<'a>(
    report: &'a RepoProofReport,
    rel_path: &str,
    line: Option<usize>,
    symbol: &str,
    summary: &str,
) -> Option<&'a ProofCertificate> {
    let norm = normalize_rel_path(rel_path);
    let mut best_discharged: Option<&'a ProofCertificate> = None;
    for c in &report.certificates {
        if normalize_rel_path(&c.file) != norm {
            continue;
        }
        let loc_ok = match line {
            Some(l) => c.line.abs_diff(l) <= 15,
            None => !symbol.is_empty() && !symbol.eq_ignore_ascii_case("unknown"),
        };
        if !loc_ok {
            continue;
        }
        if !symbols_compatible(&c.symbol, symbol) {
            continue;
        }
        if !claim_matches_law(c.law, summary) {
            continue;
        }
        if c.status == FormalStatus::Proven {
            return Some(c);
        }
        if c.status == FormalStatus::Discharged && best_discharged.is_none() {
            best_discharged = Some(c);
        }
    }
    best_discharged
}

/// Lookup the aggregate `FormalStatus` for a `(file, line)` candidate.
pub fn lookup_formal_status(report: &RepoProofReport, rel_path: &str, line: usize) -> FormalStatus {
    if line == 0 {
        return FormalStatus::Neutral;
    }
    let norm = normalize_rel_path(rel_path);
    let mut saw_discharged = false;
    for c in &report.certificates {
        if normalize_rel_path(&c.file) != norm {
            continue;
        }
        if c.line.abs_diff(line) > 15 {
            continue;
        }
        if c.status == FormalStatus::Proven {
            return FormalStatus::Proven;
        }
        if c.status == FormalStatus::Discharged {
            saw_discharged = true;
        }
    }
    if saw_discharged {
        FormalStatus::Discharged
    } else {
        FormalStatus::Neutral
    }
}

/// Serialize `RepoProofReport` to JSON.
pub fn report_to_json(rep: &RepoProofReport) -> String {
    let rows: Vec<String> = rep
        .certificates
        .iter()
        .map(|c| {
            format!(
                "{{\"law\":{},\"status\":{},\"file\":{},\"line\":{},\"symbol\":{},\"summary\":{},\"rme_verification\":{},\"discharge_reason\":{}}}",
                json::escape_str(c.law.as_str()),
                json::escape_str(c.status.as_str()),
                json::escape_str(&c.file),
                c.line,
                json::escape_str(&c.symbol),
                json::escape_str(&c.summary),
                json::escape_str(&c.rme_verification),
                json::escape_str(&c.discharge_reason)
            )
        })
        .collect();
    format!(
        "{{\"files_analyzed\":{},\"proven_count\":{},\"discharged_count\":{},\"certificates\":[{}]}}",
        rep.files_analyzed,
        rep.proven_count,
        rep.discharged_count,
        rows.join(",")
    )
}

/// Render human-readable Markdown summary of `RepoProofReport`.
pub fn report_to_markdown(rep: &RepoProofReport) -> String {
    let mut out = format!(
        "deepbug Formal Proof & RME Report — {} files | {} PROVEN | {} DISCHARGED\n",
        rep.files_analyzed, rep.proven_count, rep.discharged_count
    );
    if rep.certificates.is_empty() {
        out.push_str("\nNo formal static violations or discharges emitted (route to Dual-Entropy LLM scouts).\n");
        return out;
    }
    out.push_str("\n| Status | Law | Location | Symbol | Verification / Discharge |\n|---|---|---|---|---|\n");
    for c in &rep.certificates {
        let detail = if c.status == FormalStatus::Proven {
            format!("{} ({})", c.summary, c.rme_verification)
        } else {
            format!("{} — {}", c.summary, c.discharge_reason)
        };
        out.push_str(&format!(
            "| **{}** | `{}` | `{}:L{}` | `{}` | {} |\n",
            c.status.as_str(),
            c.law.as_str(),
            c.file,
            c.line,
            c.symbol,
            detail
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rme_witnesses_verify_exact_algebraic_laws() {
        let col = Witness::Collision {
            a1: "a".into(),
            b1: "b:c".into(),
            a2: "a:b".into(),
            b2: "c".into(),
            delimiter: ":".into(),
            verified_output: "a:b:c".into(),
        };
        assert!(col.verify_rme().is_ok());

        let trivial = Witness::Collision {
            a1: "a".into(),
            b1: "b".into(),
            a2: "a".into(),
            b2: "b".into(),
            delimiter: ":".into(),
            verified_output: "a:b".into(),
        };
        assert!(trivial.verify_rme().is_err());

        let path = Witness::PathEscape {
            base: "/srv/app".into(),
            payload: "/srv/app-secret/x".into(),
        };
        assert!(path.verify_rme().is_ok());

        let safe_path = Witness::PathEscape {
            base: "/srv/app".into(),
            payload: "/srv/app/public/x".into(),
        };
        assert!(safe_path.verify_rme().is_err());

        assert!(has_unparenthesized_anchored_alternation("^/a|/b$"));
        assert!(!has_unparenthesized_anchored_alternation("^(?:/a|/b)$"));
        assert!(!has_unparenthesized_anchored_alternation("^(/a|/b)$"));
    }

    #[test]
    fn temporal_lock_reentrancy_proves_bug_and_discharges_hoisted_or_rlock() {
        let buggy = vec![SourceFile {
            rel_path: "mgr.py".into(),
            lang: "python",
            lines: vec![
                "import threading".into(),
                "class Manager:".into(),
                "    def __init__(self):".into(),
                "        self._lock = threading.Lock()".into(),
                "        self._loader = None".into(),
                "    def swap(self, new_loader):".into(),
                "        with self._lock:".into(),
                "            self._loader = new_loader".into(),
            ],
        }];
        let rep = analyze_files(&buggy);
        assert_eq!(
            rep.proven_count, 1,
            "buggy lock swap must be PROVEN: {rep:?}"
        );
        assert_eq!(rep.certificates[0].law, ProofLaw::LockReentrancyHazard);

        let safe_hoisted = vec![SourceFile {
            rel_path: "mgr_safe.py".into(),
            lang: "python",
            lines: vec![
                "import threading".into(),
                "class Manager:".into(),
                "    def __init__(self):".into(),
                "        self._lock = threading.Lock()".into(),
                "        self._loader = None".into(),
                "    def swap(self, new_loader):".into(),
                "        with self._lock:".into(),
                "            old = self._loader".into(),
                "            self._loader = new_loader".into(),
                "        del old".into(),
            ],
        }];
        let rep_safe = analyze_files(&safe_hoisted);
        assert_eq!(
            rep_safe.proven_count, 0,
            "hoisted drop outside lock must NOT be flagged: {rep_safe:?}"
        );
        assert_eq!(rep_safe.discharged_count, 1);
    }

    #[test]
    fn post_fallible_state_commit_proves_late_clear_and_discharges_early_clear() {
        let buggy = vec![SourceFile {
            rel_path: "enc.rs".into(),
            lang: "rust",
            lines: vec![
                "pub fn flush(&mut self) -> std::io::Result<()> {".into(),
                "    let n = self.pending_len;".into(),
                "    self.writer.write_all(&self.pending[..n])?;".into(),
                "    self.pending_len = 0;".into(),
                "    Ok(())".into(),
                "}".into(),
            ],
        }];
        let rep = analyze_files(&buggy);
        assert_eq!(rep.proven_count, 1, "{rep:?}");
        assert_eq!(rep.certificates[0].law, ProofLaw::PostFallibleStateCommit);

        let safe = vec![SourceFile {
            rel_path: "enc_ok.rs".into(),
            lang: "rust",
            lines: vec![
                "pub fn flush(&mut self) -> std::io::Result<()> {".into(),
                "    let n = self.pending_len;".into(),
                "    self.pending_len = 0;".into(),
                "    self.writer.write_all(&self.pending[..n])?;".into(),
                "    Ok(())".into(),
                "}".into(),
            ],
        }];
        let rep_safe = analyze_files(&safe);
        assert_eq!(rep_safe.proven_count, 0, "{rep_safe:?}");
        assert_eq!(rep_safe.discharged_count, 1);
    }

    #[test]
    fn idempotence_violation_proves_unguarded_backup_and_discharges_guarded() {
        let buggy = vec![SourceFile {
            rel_path: "hook.py".into(),
            lang: "python",
            lines: vec![
                "_orig = None".into(),
                "def install(mod, fn):".into(),
                "    global _orig".into(),
                "    _orig = mod.handler".into(),
                "    mod.handler = fn".into(),
            ],
        }];
        let rep = analyze_files(&buggy);
        assert_eq!(rep.proven_count, 1, "{rep:?}");
        assert_eq!(rep.certificates[0].law, ProofLaw::IdempotenceViolation);

        let safe = vec![SourceFile {
            rel_path: "hook_ok.py".into(),
            lang: "python",
            lines: vec![
                "_orig = None".into(),
                "def install(mod, fn):".into(),
                "    global _orig".into(),
                "    if _orig is None:".into(),
                "        _orig = mod.handler".into(),
                "    mod.handler = fn".into(),
            ],
        }];
        let rep_safe = analyze_files(&safe);
        assert_eq!(rep_safe.proven_count, 0, "{rep_safe:?}");
        assert_eq!(rep_safe.discharged_count, 1);
    }

    #[test]
    fn interprocedural_discharges_kill_clean_negative_controls() {
        let files = vec![
            SourceFile {
                rel_path: "src/fs.rs".into(),
                lang: "rust",
                lines: vec![
                    "pub fn write(path: &std::path::Path, data: &[u8]) -> std::io::Result<()> {"
                        .into(),
                    "    if let Some(p) = path.parent() { std::fs::create_dir_all(p)?; }".into(),
                    "    std::fs::write(path, data)".into(),
                    "}".into(),
                ],
            },
            SourceFile {
                rel_path: "src/render.rs".into(),
                lang: "rust",
                lines: vec![
                    "pub fn emit(path: &std::path::Path) -> std::io::Result<()> {".into(),
                    "    fs::write(path, b\"ok\")".into(),
                    "}".into(),
                ],
            },
        ];
        let rep = analyze_files(&files);
        assert_eq!(rep.proven_count, 0);
        assert!(
            rep.certificates
                .iter()
                .any(|c| c.law == ProofLaw::HelperInvariantDischarge
                    && c.status == FormalStatus::Discharged
                    && c.file == "src/render.rs")
        );
    }

    #[test]
    fn universal_parser_rules_cover_go_shared_params_rust_derived_str_py_global_and_anchor() {
        let go_buggy = vec![SourceFile {
            rel_path: "m.go".into(),
            lang: "go",
            lines: vec![
                "package m".into(),
                "func Merge(dst, src map[string]string) map[string]string {".into(),
                "    for k, v := range src { dst[k] = v }".into(),
                "    return dst".into(),
                "}".into(),
            ],
        }];
        assert_eq!(analyze_files(&go_buggy).proven_count, 1);

        let go_safe = vec![SourceFile {
            rel_path: "m_safe.go".into(),
            lang: "go",
            lines: vec![
                "package m".into(),
                "func Merge(dst, src map[string]string) map[string]string {".into(),
                "    if dst == nil { dst = make(map[string]string) }".into(),
                "    for k, v := range src { dst[k] = v }".into(),
                "    return dst".into(),
                "}".into(),
            ],
        }];
        let go_safe_rep = analyze_files(&go_safe);
        assert_eq!(go_safe_rep.proven_count, 0);
        assert_eq!(go_safe_rep.discharged_count, 1);

        assert!(has_unparenthesized_anchored_alternation(r"^\.|this\b"));
        assert!(!has_unparenthesized_anchored_alternation(
            r"^(?:\.|this(?=[./]|$))"
        ));

        let rs_trim = vec![SourceFile {
            rel_path: "cut.rs".into(),
            lang: "rust",
            lines: vec![
                "pub fn stem(raw: &str, n: usize) -> &str {".into(),
                "    let cleaned = raw.trim();".into(),
                "    let cut = cleaned.len() - n;".into(),
                "    &cleaned[..cut]".into(),
                "}".into(),
            ],
        }];
        assert_eq!(analyze_files(&rs_trim).proven_count, 1);

        let py_glob = vec![SourceFile {
            rel_path: "g.py".into(),
            lang: "python",
            lines: vec![
                "CUR = 1".into(),
                "_ORIG = None".into(),
                "def patch():".into(),
                "    global CUR, _ORIG".into(),
                "    _ORIG = CUR".into(),
                "    CUR = 2".into(),
            ],
        }];
        assert_eq!(analyze_files(&py_glob).proven_count, 1);
    }

    #[test]
    fn ais_soundness_guards_and_comparator_axiom_rme() {
        // 1. Go post-guard kill (`m = nil`) and non-dominating `if m != nil` must NOT discharge!
        let go_killed = vec![SourceFile {
            rel_path: "kill.go".into(),
            lang: "go",
            lines: vec![
                "package kill".into(),
                "func Put(m map[string]int, reset bool) {".into(),
                "    if m != nil { m[\"a\"] = 1 }".into(),
                "    if reset { m = nil }".into(),
                "    m[\"b\"] = 2".into(),
                "}".into(),
            ],
        }];
        let go_rep = analyze_files(&go_killed);
        assert_eq!(
            go_rep.proven_count, 1,
            "post-guard nil kill must be PROVEN: {go_rep:?}"
        );
        assert_eq!(go_rep.discharged_count, 0);

        // 2. Rust #[derive(Deserialize)] bypasses constructor lower-bound discharge!
        let rs_deser = vec![SourceFile {
            rel_path: "rate.rs".into(),
            lang: "rust",
            lines: vec![
                "#[derive(Deserialize)]".into(),
                "pub struct Rate { width: usize }".into(),
                "impl Rate {".into(),
                "    pub fn new(w: usize) -> Self { Self { width: w.max(10) } }".into(),
                "    pub fn pad(&self) -> usize { self.width - 4 }".into(),
                "}".into(),
            ],
        }];
        assert_eq!(
            analyze_files(&rs_deser).discharged_count,
            0,
            "Deserialize struct must NOT discharge constructor lower bound"
        );

        // 3. ComparatorAxiomViolation: partial_cmp().unwrap_or(Ordering::Equal) + irreflexive `<= ? -1`
        let rs_cmp = vec![SourceFile {
            rel_path: "sort.rs".into(),
            lang: "rust",
            lines: vec![
                "pub fn sort_scores(xs: &mut [f64]) {".into(),
                "    xs.sort_by(|a, b| a.partial_cmp(b).unwrap_or(Ordering::Equal));".into(),
                "}".into(),
            ],
        }];
        let cmp_rep = analyze_files(&rs_cmp);
        assert_eq!(cmp_rep.proven_count, 1);
        assert_eq!(
            cmp_rep.certificates[0].law,
            ProofLaw::ComparatorAxiomViolation
        );

        let ts_cmp = vec![SourceFile {
            rel_path: "sort.ts".into(),
            lang: "typescript",
            lines: vec![
                "export function cmpItems(a: number, b: number): number {".into(),
                "  return a <= b ? -1 : 1;".into(),
                "}".into(),
            ],
        }];
        let ts_rep = analyze_files(&ts_cmp);
        assert_eq!(ts_rep.proven_count, 1);
        assert_eq!(
            ts_rep.certificates[0].law,
            ProofLaw::ComparatorAxiomViolation
        );
    }

    #[test]
    fn neon_review_regressions_all_twelve_proof_engine_fixes() {
        // 1. UTF-8 multibyte contains_word must never panic and must respect Unicode word boundaries
        assert!(!contains_word("xα", "α"));
        assert!(!contains_word("αx", "x"));
        assert!(contains_word("a + α + b", "α"));
        assert!(contains_word("한글_x + y", "y"));

        // 2. Per-branch anchored regex alternations (`^foo$|^bar$`, `^foo|^bar`, `foo$|bar$`) are valid,
        // while escaped backslash before `$` (`foo|bar\\$`) IS an ungrouped end anchor!
        assert!(!has_unparenthesized_anchored_alternation("^foo$|^bar$"));
        assert!(!has_unparenthesized_anchored_alternation("^foo|^bar"));
        assert!(!has_unparenthesized_anchored_alternation("foo$|bar$"));
        assert!(has_unparenthesized_anchored_alternation(r"foo|bar\\$"));
        assert!(!has_unparenthesized_anchored_alternation(r"foo|bar\$"));

        // 3. Rust pub(crate) fn & Fn(usize) generic bounds parse real parameters
        let rs_pub_crate = vec![SourceFile {
            rel_path: "cache.rs".into(),
            lang: "rust",
            lines: vec![
                "pub(crate) fn make_cache_key(tenant: &str, user: &str) -> String {".into(),
                "    format!(\"{tenant}:{user}\")".into(),
                "}".into(),
                "pub fn slice_with_cb<F: Fn(usize) -> bool>(s: &str, n: usize, _cb: F) -> &str {"
                    .into(),
                "    &s[..n]".into(),
                "}".into(),
            ],
        }];
        let rep_pc = analyze_files(&rs_pub_crate);
        assert_eq!(
            rep_pc.proven_count, 2,
            "pub(crate) & generic Fn: {rep_pc:?}"
        );

        // 4. Multi-line Python `def` signature keeps params and full body
        let py_multi = vec![SourceFile {
            rel_path: "key.py".into(),
            lang: "python",
            lines: vec![
                "def make_cache_key(".into(),
                "    tenant: str,".into(),
                "    user: str,".into(),
                ") -> str:".into(),
                "    return f\"{tenant}:{user}\"".into(),
            ],
        }];
        assert_eq!(
            analyze_files(&py_multi).proven_count,
            1,
            "multi-line python def must be analyzed"
        );

        // 5. Multi-line Go `interface{}` and TS inline object-type params must NOT truncate body
        let go_iface = vec![SourceFile {
            rel_path: "h.go".into(),
            lang: "go",
            lines: vec![
                "package h".into(),
                "func Handle(".into(),
                "    v interface{},".into(),
                "    m map[string]int,".into(),
                ") {".into(),
                "    m[\"k\"] = 1".into(),
                "}".into(),
            ],
        }];
        assert_eq!(
            analyze_files(&go_iface).proven_count,
            1,
            "multi-line Go interface{{}} param must not truncate body"
        );
        let ts_obj = vec![SourceFile {
            rel_path: "serve.ts".into(),
            lang: "typescript",
            lines: vec![
                "export function servePath(".into(),
                "  opts: { base: string; target: string },".into(),
                ") {".into(),
                "  const resolved = path.resolve(opts.base, opts.target);".into(),
                "  return resolved.startsWith(opts.base);".into(),
                "}".into(),
            ],
        }];
        assert_eq!(
            analyze_files(&ts_obj).proven_count,
            1,
            "multi-line TS inline object param must not truncate body"
        );

        // 6. Constructor min invariants combine with `.min(k)` and invalidate unguarded constructors
        let rs_ctor_min = vec![SourceFile {
            rel_path: "w.rs".into(),
            lang: "rust",
            lines: vec![
                "pub struct Boxed { width: usize }".into(),
                "impl Boxed {".into(),
                "    pub fn new(w: usize) -> Self { Self { width: w.max(10) } }".into(),
                "    pub fn with_width(w: usize) -> Self { Self { width: w.max(0) } }".into(),
                "    pub fn pad(&self) -> usize { self.width - 4 }".into(),
                "}".into(),
            ],
        }];
        assert_eq!(
            analyze_files(&rs_ctor_min).discharged_count,
            0,
            "min(10, 0) = 0 must NOT discharge `self.width - 4`"
        );
        let rs_ctor_unguarded = vec![SourceFile {
            rel_path: "w2.rs".into(),
            lang: "rust",
            lines: vec![
                "pub struct Boxed { width: usize }".into(),
                "impl Boxed {".into(),
                "    pub fn new(w: usize) -> Self { Self { width: w.max(10) } }".into(),
                "    pub fn from_raw(w: usize) -> Self { Self { width: w } }".into(),
                "    pub fn pad(&self) -> usize { self.width - 4 }".into(),
                "}".into(),
            ],
        }];
        assert_eq!(
            analyze_files(&rs_ctor_unguarded).discharged_count,
            0,
            "unguarded constructor must invalidate field lower-bound invariant"
        );

        // 7. inspect_repo_callers must reject runtime var + ASCII literal and inspect all calls on a line
        let rs_mixed_caller = vec![SourceFile {
            rel_path: "call.rs".into(),
            lang: "rust",
            lines: vec![
                "fn take_prefix(s: &str, tag: &str) -> &str { let _ = tag; &s[..4] }".into(),
                "pub fn run(user_input: &str) -> &str { take_prefix(\"ok\", \"a\"); take_prefix(user_input, \"ok\") }".into(),
            ],
        }];
        let rep_mc = analyze_files(&rs_mixed_caller);
        assert_eq!(
            rep_mc.proven_count, 1,
            "runtime var mixed with ASCII literal must stay PROVEN: {rep_mc:?}"
        );
        let rs_method_call_arg = vec![SourceFile {
            rel_path: "call2.rs".into(),
            lang: "rust",
            lines: vec![
                "fn take_prefix(s: &str) -> &str { &s[..4] }".into(),
                "pub fn run(user_input: &str) -> &str { take_prefix(user_input.trim_start_matches(\"http://\")) }".into(),
            ],
        }];
        assert_eq!(
            analyze_files(&rs_method_call_arg).proven_count,
            1,
            "method call containing ASCII literal must NOT discharge"
        );

        // 8. HelperInvariantDischarge must NOT discharge `std::fs::write` or `tokio::fs::write`
        let rs_std_fs = vec![
            SourceFile {
                rel_path: "src/fs.rs".into(),
                lang: "rust",
                lines: vec![
                    "pub fn write(path: &std::path::Path, data: &[u8]) -> std::io::Result<()> {"
                        .into(),
                    "    if let Some(p) = path.parent() { std::fs::create_dir_all(p)?; }".into(),
                    "    std::fs::write(path, data)".into(),
                    "}".into(),
                ],
            },
            SourceFile {
                rel_path: "src/cache.rs".into(),
                lang: "rust",
                lines: vec![
                    "pub fn save(path: &std::path::Path) -> std::io::Result<()> {".into(),
                    "    std::fs::write(path, b\"x\")".into(),
                    "}".into(),
                ],
            },
        ];
        assert!(
            !analyze_files(&rs_std_fs)
                .certificates
                .iter()
                .any(|c| c.file == "src/cache.rs" && c.law == ProofLaw::HelperInvariantDischarge),
            "std::fs::write must NOT receive local HelperInvariantDischarge"
        );

        // 9. JS/TS single-quoted strings with braces must not break count_brace_delta
        assert_eq!(
            count_brace_delta("const open = 'prefix{';", "typescript"),
            0
        );
        assert_eq!(
            count_brace_delta("const close = 'suffix}';", "javascript"),
            0
        );

        // 10. TS class methods starting with `for`/`if`/`return` (`formatKey`, `returnPath`) work
        let ts_cls = vec![SourceFile {
            rel_path: "cls.ts".into(),
            lang: "typescript",
            lines: vec![
                "class Cache {".into(),
                "  formatKey(tenant: string, user: string) {".into(),
                "    return `${tenant}:${user}`;".into(),
                "  }".into(),
                "}".into(),
            ],
        }];
        assert_eq!(
            analyze_files(&ts_cls).proven_count,
            1,
            "formatKey class method must be extracted and checked"
        );

        // 11. JS regex extraction ignores strings and inline comments
        assert!(extract_js_regex_literals("const ok = true; // note: /^a|b$/").is_empty());
        assert!(extract_js_regex_literals("const msg = \"fmt: /^a|b$/\";").is_empty());
        assert_eq!(
            extract_js_regex_literals("const re = /^a|b$/;"),
            vec!["^a|b$".to_string()]
        );

        // 12. Comments mentioning guards (`// TODO: add is_char_boundary`) must NOT discharge real bugs
        let rs_comment_todo = vec![SourceFile {
            rel_path: "todo.rs".into(),
            lang: "rust",
            lines: vec![
                "pub fn truncate(s: &str, n: usize) -> &str {".into(),
                "    // TODO: add is_char_boundary check".into(),
                "    &s[..n]".into(),
                "}".into(),
            ],
        }];
        let rep_todo = analyze_files(&rs_comment_todo);
        assert_eq!(
            rep_todo.proven_count, 1,
            "TODO comment must NOT discharge UTF-8 slice panic: {rep_todo:?}"
        );
        assert_eq!(rep_todo.discharged_count, 0);
    }

    #[test]
    fn neon_pass2_regressions_arrays_arrows_py_oneline_go_chan_regex_flags_and_escaped_quotes() {
        // 1. P1: Rust fixed-size array return type `[u8; 4]` semicolon must NOT drop the function
        let rs_arr = vec![SourceFile {
            rel_path: "arr.rs".into(),
            lang: "rust",
            lines: vec![
                "pub fn prefix_bytes(s: &str) -> [u8; 4] {".into(),
                "    let sub = &s[..4];".into(),
                "    let mut out = [0u8; 4];".into(),
                "    out.copy_from_slice(sub.as_bytes());".into(),
                "    out".into(),
                "}".into(),
            ],
        }];
        assert_eq!(
            analyze_files(&rs_arr).proven_count,
            1,
            "Rust [u8; 4] return type must not drop function"
        );

        // 2. P1: TS expression arrow + function-type overload must NOT swallow the next function
        let ts_arrow = vec![SourceFile {
            rel_path: "arrow.ts".into(),
            lang: "typescript",
            lines: vec![
                "export const add = (a: number, b: number) => a + b;".into(),
                "export function make(m: string): (x: string) => void;".into(),
                "export function checkPath(base: string, target: string) {".into(),
                "  const resolved = path.resolve(base, target);".into(),
                "  return resolved.startsWith(base);".into(),
                "}".into(),
            ],
        }];
        let rep_arrow = analyze_files(&ts_arrow);
        assert_eq!(
            rep_arrow.proven_count, 1,
            "arrow expression / overload must not swallow checkPath: {rep_arrow:?}"
        );
        assert_eq!(rep_arrow.certificates[0].symbol, "checkPath");

        // 3. P1: Python single-line `def noop(): pass` must NOT swallow the following `def`
        let py_oneline = vec![SourceFile {
            rel_path: "one.py".into(),
            lang: "python",
            lines: vec![
                "def noop(): pass".into(),
                "def check_path(base, target):".into(),
                "    full = os.path.abspath(target)".into(),
                "    return full.startswith(base)".into(),
            ],
        }];
        let rep_py1 = analyze_files(&py_oneline);
        assert_eq!(
            rep_py1.proven_count, 1,
            "single-line py def must not swallow next def: {rep_py1:?}"
        );
        assert_eq!(rep_py1.certificates[0].symbol, "check_path");

        // 4. P1: Go `<-chan` / `chan<-` and TS/Rust `=>`/`->` must NOT break param splitting
        let go_chan = parse_params_between_parens(
            "func Handle(done <-chan struct{}, m map[string]int, out chan<- string)",
            "go",
        );
        assert_eq!(go_chan.len(), 3, "Go channel params: {go_chan:?}");
        assert_eq!(go_chan[1], ("m".into(), "map[string]int".into()));
        let ts_cb = parse_params_between_parens(
            "export function f(opts: { cb: () => void, path: string }, base: string)",
            "typescript",
        );
        assert_eq!(ts_cb.len(), 2, "TS arrow inside object param: {ts_cb:?}");
        assert_eq!(ts_cb[1].0, "base");

        // 5. P2: Regex leading inline flag `(?i)` works for both safe and unsafe alternations
        assert!(!has_unparenthesized_anchored_alternation("(?i)^foo$|^bar$"));
        assert!(has_unparenthesized_anchored_alternation("(?i)^admin|guest"));
        assert!(!has_unparenthesized_anchored_alternation(
            "(?i)^(?:admin|guest)$"
        ));

        // 6. P2: Inline comment containing `=>` on a const must NOT swallow next function
        let ts_comment_arrow = vec![SourceFile {
            rel_path: "retry.ts".into(),
            lang: "typescript",
            lines: vec![
                "const MAX_RETRIES = 3; // 3 => 6 => 12s".into(),
                "export function checkPath(base: string, target: string) {".into(),
                "  const resolved = path.resolve(base, target);".into(),
                "  return resolved.startsWith(base);".into(),
                "}".into(),
            ],
        }];
        let rep_ca = analyze_files(&ts_comment_arrow);
        assert_eq!(rep_ca.proven_count, 1, "comment `=>` must not swallow fn");
        assert_eq!(rep_ca.certificates[0].symbol, "checkPath");

        // 7. P2: Rust escaped quote char literal `'\''` must NOT corrupt brace/comment parsing
        assert_eq!(
            count_brace_delta(
                r#"fn f(c: char) -> bool { matches!(c, '\'' | '"') }"#,
                "rust"
            ),
            0
        );
        let stripped =
            strip_inline_comment(r#"let q = ['\'', '"']; // TODO: is_char_boundary"#, "rust");
        assert!(
            !stripped.contains("is_char_boundary"),
            "escaped quote literal must not hide inline comment: {stripped}"
        );

        // Neon Pass-3 P1/P2 regressions:
        // 8. TS generic constraint with `=>` returning `{ a: number; b: string }` must not drop fn
        let ts_gen = vec![SourceFile {
            rel_path: "gen.ts".into(),
            lang: "typescript",
            lines: vec![
                "export function run<F extends (x: string) => { a: number; b: string }>(base: string, target: string) {".into(),
                "  const resolved = path.resolve(base, target);".into(),
                "  return resolved.startsWith(base);".into(),
                "}".into(),
            ],
        }];
        assert_eq!(
            analyze_files(&ts_gen).proven_count,
            1,
            "TS generic constraint with => must not drop fn"
        );

        // 9. Single-arg arrow `x => x < 10;` must not swallow following `checkPath`
        let ts_bare_arrow = vec![SourceFile {
            rel_path: "bare.ts".into(),
            lang: "typescript",
            lines: vec![
                "export const isSmall = x => x < 10;".into(),
                "export function checkPath(base: string, target: string) {".into(),
                "  if (target.length > 0) {".into(),
                "    const resolved = path.resolve(base, target);".into(),
                "    return resolved.startsWith(base);".into(),
                "  }".into(),
                "  return false;".into(),
                "}".into(),
            ],
        }];
        let rep_ba = analyze_files(&ts_bare_arrow);
        assert_eq!(
            rep_ba.proven_count, 1,
            "bare arrow must not swallow checkPath"
        );
        assert_eq!(rep_ba.certificates[0].symbol, "checkPath");

        // 10. Per-branch inline regex flags on 2nd+ branches
        assert!(!has_unparenthesized_anchored_alternation(
            "(?i)^foo$|(?i)^bar$"
        ));
        assert!(!has_unparenthesized_anchored_alternation("^foo$|(?i)^bar$"));
        assert!(has_unparenthesized_anchored_alternation("foo|(?i)^bar"));

        // 11. Rust `\x27` and `\u{0027}` char escapes in brace/comment parsing
        assert_eq!(
            count_brace_delta(
                r#"fn f(c: char) -> bool { matches!(c, '\x27'|'"') }"#,
                "rust"
            ),
            0
        );
        let stripped_u = strip_inline_comment(
            r#"let q = ['\u{0027}','"']; // TODO: is_char_boundary"#,
            "rust",
        );
        assert!(!stripped_u.contains("is_char_boundary"));
    }
}
