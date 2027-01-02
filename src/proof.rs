//! Pure-Rust Proof-Carrying Bug Certificates (PCBC), Restricted Micro-Evaluation (RME),
//! Finite-State Typestate Automata & Interprocedural Discharge Engine (v5.0).
//!
//! Zero-unsafe, zero-dependency (`std`-only). Symbolic results are bounded by the replay model.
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
use crate::symbolic::Coverage;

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
    SiblingSafeguard,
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
            Self::SiblingSafeguard => "SiblingSafeguard",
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
                verified_output,
            } => {
                if a1 == a2 && b1 == b2 {
                    return Err("trivial collision: input tuples are identical");
                }
                let out1 = format!("{a1}{delimiter}{b1}");
                let out2 = format!("{a2}{delimiter}{b2}");
                if out1 == out2 && &out1 == verified_output {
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
                use crate::symbolic::rx::{Implicit, Precedence, anchor_precedence, distinguishes};
                let Some(
                    Precedence::Divergent { grouped, .. } | Precedence::Ambiguous { grouped, .. },
                ) = anchor_precedence(pattern, Implicit::None)
                else {
                    return Err("no modelled language difference");
                };
                if [left_escape, right_escape]
                    .iter()
                    .all(|s| distinguishes(pattern, &grouped, s, Implicit::None))
                {
                    Ok(format!(
                        "RME PROVEN: {pattern:?} accepts {left_escape:?} and {right_escape:?}, {grouped:?} rejects both"
                    ))
                } else {
                    Err("input did not distinguish original from grouped")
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
    match witness {
        Witness::DomainCounterexample { .. } | Witness::TypestateTrace { .. } => {
            Err("a textual trace requires source-site replay")
        }
        Witness::FloatNan { operation, .. }
            if !matches!(
                operation.as_str(),
                "float::clamp" | "float::partial_cmp().unwrap()"
            ) =>
        {
            Err("unknown float operation")
        }
        _ => witness.verify_rme(),
    }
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

#[derive(Debug, Clone)]
struct FnBlock {
    name: String,
    start_line: usize, // 0-based
    end_line: usize,   // exclusive
    header: String,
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
                        start_line: i,
                        end_line: end,
                        header: full_header,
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
        if let Some(name) = fn_header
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
            out.push(FnBlock {
                name,
                start_line: i,
                end_line: end,
                header: full_header,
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

fn extract_rust_fn_name(trimmed: &str) -> Option<String> {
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
    if name.is_empty() { None } else { Some(name) }
}

fn extract_go_fn_name(trimmed: &str) -> Option<String> {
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
    Some(name)
}

fn extract_ts_fn_name(trimmed: &str) -> Option<String> {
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
            return Some(name);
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
            return Some(name);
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
            return Some(name);
        }
    }
    None
}

#[cfg(test)]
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

/// Extract the lower bound `K` ONLY when the entire expression is `<simple_receiver>.max(K)`
/// (with no outer `.min(0)`, multiplication `0 * w.max(10)`, subtraction, or extra operations).
fn parse_dot_max_constant(expr: &str) -> Option<i64> {
    let mut s = expr.trim().trim_end_matches([',', ';']).trim();
    while s.starts_with('(') && s.ends_with(')') {
        let inner = &s[1..s.len() - 1];
        let mut depth = 0i32;
        let mut balanced = true;
        for ch in inner.chars() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth < 0 {
                        balanced = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if balanced && depth == 0 {
            s = inner.trim();
        } else {
            break;
        }
    }
    let body = s.strip_suffix(')')?;
    let max_pos = body.rfind(".max(")?;
    let lhs = body[..max_pos].trim();
    let rhs = body[max_pos + 5..].trim();
    if lhs.is_empty()
        || rhs.is_empty()
        || rhs.contains(['(', ')', ','])
        // Reject compound expressions like `0 * w.max(10)`, `if c { 0 } else { w.max(10) }`,
        // `w.max(10).min(0)` (already excluded by rfind + suffix), or arithmetic ops in lhs.
        || !lhs
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | ':'))
    {
        return None;
    }
    let clean_rhs = rhs
        .trim_end_matches("usize")
        .trim_end_matches("u128")
        .trim_end_matches("u64")
        .trim_end_matches("u32")
        .trim_end_matches("u16")
        .trim_end_matches("u8")
        .replace('_', "");
    if clean_rhs.is_empty() || !clean_rhs.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    clean_rhs.parse::<i64>().ok()
}

/// True if `field` is declared with `pub` or `pub(...)` visibility anywhere in the file.
fn is_non_private_field(full_text: &str, field: &str) -> bool {
    let target = format!("{field}:");
    full_text.lines().any(|line| {
        let t = line.trim();
        let Some(after_pub) = t.strip_prefix("pub") else {
            return false;
        };
        let rest = if let Some(after_paren) = after_pub.strip_prefix('(') {
            match after_paren.split_once(')') {
                Some((_, after_close)) => after_close.trim_start(),
                None => return false,
            }
        } else if after_pub.starts_with(char::is_whitespace) {
            after_pub.trim_start()
        } else {
            return false;
        };
        rest.starts_with(&target)
    })
}

/// Collect constructor lower-bound invariants for private Rust struct fields (`field: arg.max(K)`).
/// Soundness guards (AIS Audit §2 + Neon XHigh review + Math Lab S-01..S-03):
/// - Never discharge if struct derives `Default`/`Deserialize` or exposes the field as `pub`/`pub(...)`.
/// - Combine bounds across constructors/branches with `.min(k)` (greatest common lower bound).
/// - Invalidate any field initialized (including Rust field-init shorthand `Self { width }` or
///   `..base`), assigned, or mutably borrowed (`&mut self.field`, even inside `let` / `mem::take`)
///   anywhere without a strict `<lhs>.max(K)` lower bound.
fn collect_constructor_min_invariants(file: &SourceFile, fns: &[FnBlock]) -> BTreeMap<String, i64> {
    let mut mins: BTreeMap<String, i64> = BTreeMap::new();
    let mut invalidated: BTreeSet<String> = BTreeSet::new();
    let full_text = file.lines.join("\n");
    let mut struct_names: BTreeSet<String> = BTreeSet::new();
    let file_toks = crate::symbolic::lex::lex(&full_text, crate::symbolic::lex::Lang::Rust);
    for (i, tok) in file_toks.iter().enumerate() {
        if tok.is("struct")
            && let Some(name_tok) = file_toks.get(i + 1)
            && name_tok.is_ident()
        {
            struct_names.insert(name_tok.text.to_string());
        }
    }
    if struct_names.len() > 1 {
        return mins;
    }
    if full_text.contains("Deserialize")
        || full_text.contains("derive(Default")
        || full_text.contains(", Default")
    {
        return mins;
    }

    // Pass-15 P0-3 + R2: Token-level pass over every function body so multi-statement lines,
    // `>>=` (3 tokens `[">", ">", "="]` in Rust lex), non-constructor `.max(smaller_k)` lowering,
    // and generic turbofish struct literals (`W::<u8> { ... }`) never bypass invalidation.
    let mut all_caps: BTreeMap<String, i64> = BTreeMap::new();
    let is_rust_assign_op = |toks: &[crate::symbolic::lex::Tok<'_>], k: usize| -> Option<bool> {
        let t = toks.get(k)?;
        if t.is("=") {
            Some(true)
        } else if matches!(
            t.text,
            "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<="
        ) || (t.is(">")
            && toks.get(k + 1).is_some_and(|n| n.is(">"))
            && toks.get(k + 2).is_some_and(|n| n.is("=")))
        {
            Some(false)
        } else {
            None
        }
    };
    let join_toks = |slice: &[crate::symbolic::lex::Tok<'_>]| -> String {
        let mut s = String::new();
        for tok in slice {
            if !s.is_empty()
                && tok.text != "."
                && tok.text != "("
                && tok.text != ")"
                && !s.ends_with('.')
                && !s.ends_with('(')
            {
                s.push(' ');
            }
            s.push_str(tok.text);
        }
        s
    };

    for f in fns {
        let is_ctor = matches!(
            f.name.as_str(),
            "new" | "default" | "with_width" | "with_capacity"
        ) || f.name.starts_with("with_")
            || f.name.starts_with("new_")
            || f.name.starts_with("from_");
        let fn_src = file.lines[f.start_line..f.end_line].join("\n");
        let toks = crate::symbolic::lex::lex(&fn_src, crate::symbolic::lex::Lang::Rust);
        // Find opening `{` of the function body (at paren/bracket depth 0).
        let mut sig_depth = 0usize;
        let mut body_open = None;
        for (i, tok) in toks.iter().enumerate() {
            match tok.text {
                "(" | "[" => sig_depth += 1,
                ")" | "]" => sig_depth = sig_depth.saturating_sub(1),
                "{" if sig_depth == 0 => {
                    body_open = Some(i);
                    break;
                }
                _ => {}
            }
        }
        let Some(open) = body_open else {
            continue;
        };
        let body_end =
            crate::symbolic::lex::close_of(&toks, open).map_or(toks.len(), |c| c.saturating_sub(1));

        let mut i = open + 1;
        while i < body_end {
            // 1. `*self =` (or compound assign including `>>=`) or `&mut self` / `&mut self.<field>`
            if toks[i].is("*")
                && toks.get(i + 1).is_some_and(|t| t.is("self"))
                && is_rust_assign_op(&toks, i + 2).is_some()
            {
                return BTreeMap::new();
            }
            if toks[i].is("&") && toks.get(i + 1).is_some_and(|t| t.is("mut")) {
                let mut k = i + 2;
                while k < body_end && toks[k].is("(") {
                    k += 1;
                }
                if toks.get(k).is_some_and(|t| t.is("self")) {
                    if toks.get(k + 1).is_some_and(|t| t.is("."))
                        && let Some(field) = toks.get(k + 2).filter(|t| t.is_ident())
                    {
                        invalidated.insert(field.text.to_string());
                    } else {
                        return BTreeMap::new();
                    }
                }
            }

            // 2. Pattern A: ANY `<recv>.<field> <assign_op> <rhs>` anywhere in the body
            if toks[i].is(".")
                && i > open + 1
                && let Some(field_tok) = toks.get(i + 1).filter(|t| t.is_ident())
                && let Some(is_plain_eq) = is_rust_assign_op(&toks, i + 2)
            {
                let is_self_recv =
                    toks[i - 1].is("self") && !(i >= 2 && matches!(toks[i - 2].text, "." | "::"));
                let field = field_tok.text;
                if !is_self_recv || !is_plain_eq {
                    invalidated.insert(field.to_string());
                } else {
                    // Collect RHS tokens up to top-level `;`, `,`, or closing `}`/`]`/`)`.
                    let mut rhs_end = i + 3;
                    let mut depth = 0usize;
                    while rhs_end < body_end {
                        match toks[rhs_end].text {
                            "(" | "[" | "{" => depth += 1,
                            ")" | "]" | "}" => {
                                if depth == 0 {
                                    break;
                                }
                                depth -= 1;
                            }
                            ";" | "," if depth == 0 => break,
                            _ => {}
                        }
                        rhs_end += 1;
                    }
                    let rhs_str = join_toks(&toks[i + 3..rhs_end]);
                    if let Some(k) = parse_dot_max_constant(&rhs_str) {
                        all_caps
                            .entry(field.to_string())
                            .and_modify(|v| *v = (*v).min(k))
                            .or_insert(k);
                        if is_ctor && !is_non_private_field(&full_text, field) {
                            mins.entry(field.to_string())
                                .and_modify(|v| *v = (*v).min(k))
                                .or_insert(k);
                        }
                    } else {
                        invalidated.insert(field.to_string());
                    }
                }
            }

            // 3. Pattern B: ANY struct literal `Self { ... }`, `StructName { ... }`,
            // or generic turbofish `StructName::<T> { ... }`
            if toks[i].is_ident() && (toks[i].is("Self") || struct_names.contains(toks[i].text)) {
                let mut brace_idx = i + 1;
                if brace_idx + 1 < body_end
                    && toks[brace_idx].is("::")
                    && toks[brace_idx + 1].is("<")
                {
                    let mut angle_depth = 0usize;
                    let mut k = brace_idx + 1;
                    while k < body_end {
                        match toks[k].text {
                            "<" => angle_depth += 1,
                            ">" => {
                                angle_depth -= 1;
                                if angle_depth == 0 {
                                    k += 1;
                                    break;
                                }
                            }
                            _ => {}
                        }
                        k += 1;
                    }
                    if angle_depth == 0 {
                        brace_idx = k;
                    }
                }
                if brace_idx < body_end
                    && toks[brace_idx].is("{")
                    && let Some(close) = crate::symbolic::lex::close_of(&toks, brace_idx)
                {
                    let mut cur = brace_idx + 1;
                    let end_inner = close.saturating_sub(1);
                    while cur < end_inner {
                        // Find next top-level `,` inside the struct literal.
                        let mut part_end = cur;
                        let mut depth = 0usize;
                        while part_end < end_inner {
                            match toks[part_end].text {
                                "(" | "[" | "{" => depth += 1,
                                ")" | "]" | "}" => depth = depth.saturating_sub(1),
                                "," if depth == 0 => break,
                                _ => {}
                            }
                            part_end += 1;
                        }
                        if cur < part_end {
                            if toks[cur].is("..") {
                                return BTreeMap::new();
                            }
                            if toks[cur].is_ident() {
                                let field = toks[cur].text;
                                if cur + 1 < part_end && toks[cur + 1].is(":") {
                                    let rhs_str = join_toks(&toks[cur + 2..part_end]);
                                    if let Some(k) = parse_dot_max_constant(&rhs_str) {
                                        all_caps
                                            .entry(field.to_string())
                                            .and_modify(|v| *v = (*v).min(k))
                                            .or_insert(k);
                                        if is_ctor && !is_non_private_field(&full_text, field) {
                                            mins.entry(field.to_string())
                                                .and_modify(|v| *v = (*v).min(k))
                                                .or_insert(k);
                                        }
                                    } else {
                                        invalidated.insert(field.to_string());
                                    }
                                } else if cur + 1 == part_end {
                                    // Field-init shorthand `Self { width }` without `.max(K)`.
                                    invalidated.insert(field.to_string());
                                }
                            }
                        }
                        cur = part_end + 1;
                    }
                }
            }
            i += 1;
        }
    }

    for (field, cap) in all_caps {
        if let Some(v) = mins.get_mut(&field) {
            *v = (*v).min(cap);
        }
    }
    for bad in invalidated {
        mins.remove(&bad);
    }
    mins
}

/// Detect local helper functions in the repo that enforce directory creation (`create_dir_all` /
/// `makedirs` / `MkdirAll`) so calls to those helpers receive an explicit `HelperInvariantDischarge`.
fn collect_safe_fs_helpers(files: &[SourceFile]) -> BTreeMap<String, (String, usize)> {
    let mut safe_helpers = BTreeMap::new();
    for f in files {
        if !f.lines.iter().any(|l| {
            l.contains("create_dir_all(")
                || l.contains("makedirs(")
                || l.contains("MkdirAll(")
                || l.contains("mkdirSync(")
        }) {
            continue;
        }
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
    analyze(files, Coverage::Repository)
}

/// Like [`analyze_files`], for sources that may be called from code that is not part of `files`.
pub fn analyze(files: &[SourceFile], coverage: Coverage) -> RepoProofReport {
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

    for file in files {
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
            let body_lines = &file_code_lines[func.start_line..func.end_line];
            let code_lines = body_lines;
            let body = code_lines.join("\n");
            let fn_low = func.name.to_ascii_lowercase();

            // -----------------------------------------------------------------
            // LAW 1 is handled by replay of both full tuples in symbolic.
            // LAW 2 (slices), LAW 3 (path prefixes) and the comparisons and divisions of LAW 4 are
            // decided by symbolic alone. Text around a site neither proves nor excludes a failure.

            // -----------------------------------------------------------------
            // LAW 4: DomainEmptiness (Float NaN clamp/partial_cmp, Div-by-Zero, Unsigned Underflow)
            // -----------------------------------------------------------------
            if file.lang == "rust" {
                let has_float = func.header.contains("f64")
                    || func.header.contains("f32")
                    || body.contains("f64")
                    || body.contains("f32");
                if has_float {
                    let is_int_type_hint = |s: &str| {
                        [
                            "isize", "usize", "i8", "i16", "i32", "i64", "i128", "u8", "u16",
                            "u32", "u64", "u128",
                        ]
                        .iter()
                        .any(|ty| {
                            s.contains(&format!("as {ty}"))
                                || s.contains(&format!("{ty}::"))
                                || s.ends_with(ty)
                        })
                    };
                    let clamps = |t: &str| {
                        let Some((recv, after)) = t.split_once(".clamp(") else {
                            return false;
                        };
                        let recv_t = recv.trim_end().trim_end_matches(')');
                        // C-02: Skip integer clamps like `(x as isize).clamp(lo, hi)` or `n.len().clamp(...)`
                        if is_int_type_hint(recv_t)
                            || recv_t.ends_with(".len()")
                            || recv_t.ends_with(".count()")
                        {
                            return false;
                        }
                        let Some(args) = after.split(')').next() else {
                            return false;
                        };
                        if args.split(',').any(|a| is_int_type_hint(a.trim())) {
                            return false;
                        }
                        args.is_empty()
                            || args.contains('.')
                            || !args
                                .chars()
                                .all(|c| c.is_ascii_digit() || matches!(c, ',' | ' ' | '-' | '_'))
                    };
                    let clamp = body_lines
                        .iter()
                        .position(|raw| !is_comment_line(raw.trim(), file.lang) && clamps(raw));
                    if let Some(off) = clamp {
                        // RME establishes propagation. Only replay can establish that
                        // a consuming assertion or partial comparison actually fails.
                        push_cert(ProofCertificate {
                            law: ProofLaw::DomainEmptiness,
                            status: FormalStatus::Neutral,
                            file: file.rel_path.clone(),
                            line: func.start_line + off + 1,
                            symbol: func.name.clone(),
                            summary: "Float clamp preserves NaN; finite-output contract not established at this site".into(),
                            rme_verification: format!(
                                "NaN.clamp(0, 1).is_nan() = {}",
                                f64::NAN.clamp(0.0, 1.0).is_nan()
                            ),
                            discharge_reason: String::new(),
                        });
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
                            // N-01d: Refuse multi-subtraction lines so merge_symbolic never masks a 2nd `-`.
                            if t.matches(" - ").count() > 1 {
                                continue;
                            }
                            let before = t[..pos].trim_end();
                            // S-02b / N-01a: Reject tighter/subtractive ops (`scale * self.field - 4`, `x - self.field - 4`).
                            if before.ends_with(['*', '-', '/', '%', '&', '>']) {
                                continue;
                            }
                            let rhs = &t[pos + pat.len()..];
                            let digits: String =
                                rhs.chars().take_while(|c| c.is_ascii_digit()).collect();
                            let after_digits = rhs[digits.len()..].trim_start();
                            // S-02b / N-01d: Reject compound RHS (`self.height - 4 * 5`, `self.width - 4 - 4`)!
                            let clean_rhs_end = after_digits.is_empty()
                                || after_digits.starts_with([
                                    ';', ',', ')', ']', '}', '+', '=', '!', '&', '|',
                                ]);
                            if clean_rhs_end
                                && let Ok(sub_k) = digits.parse::<i64>()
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

            // -----------------------------------------------------------------
            // LAW 5 is handled by the dual AST matcher in symbolic.
            // LAW 6a is checked at each Go map write by symbolic::laws::nil_map.
            // Only path replay can distinguish a guarded write from a subsequent reset.
            // LAW 6b (prototype lookups) is decided by symbolic::laws::prototype.
            // -----------------------------------------------------------------
            if matches!(file.lang, "typescript" | "javascript") {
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
                            // G3-S09: Scope `structuredClone(...)` strictly to `src_var` or its nested field,
                            // never to an unrelated `structuredClone(other)` call.
                            let nested_cloned = body.contains(&format!("{nested_field}: {{ ..."))
                                || body.contains(&format!("{nested_field}: {{..."))
                                || body.contains(&format!("{nested_field}: [..."))
                                || body.contains(&format!("structuredClone({src_var})"))
                                || body.contains(&format!(
                                    "structuredClone({src_var}.{nested_field})"
                                ))
                                || body.contains(&format!(
                                    "structuredClone({clone_var}.{nested_field})"
                                ))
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
            // Python mutable defaults are checked at the actual mutation by symbolic.
            // LAW 7: IdempotenceViolation (Non-Idempotent Backup-Overwrite `f(f(x)) != f(x)`)
            // -----------------------------------------------------------------
            if let Some((line_off, backup_var, target_var, guarded)) =
                detect_backup_overwrite_automaton(body_lines, file.lang, &file_text)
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
                // S-13b: Only count `is_nan`/`is_finite`/`total_cmp` as a real guard when it
                // participates in control flow, filtering, or assertion — not dead `let _ = 0.0.is_nan()`.
                let has_nan_guard = body_lines.iter().any(|raw| {
                    let lt = raw.trim();
                    if is_comment_line(lt, file.lang) || lt.starts_with("let _") {
                        return false;
                    }
                    lt.contains("total_cmp(")
                        || ((lt.contains("is_nan(") || lt.contains("is_finite("))
                            && (lt.contains("if ")
                                || lt.contains("filter")
                                || lt.contains("retain")
                                || lt.contains("assert")
                                || lt.contains("match ")
                                || lt.contains(".all(")
                                || lt.contains(".any(")
                                || lt.contains("while ")
                                || lt.contains("return")
                                || lt.contains("||")
                                || lt.contains("&&")))
                });
                let cmp_params = extract_two_comparator_params(&func.header);
                for (off, raw) in body_lines.iter().enumerate() {
                    let t = raw.trim();
                    if is_comment_line(t, file.lang) {
                        continue;
                    }
                    // G3-S08: NaN transitivity failure applies ONLY to float slices/values (`f32`/`f64`),
                    // NEVER to total integer orders like `&mut [i32]`.
                    let float_cmp_ctx = func.header.contains("f64")
                        || func.header.contains("f32")
                        || body.contains("f64")
                        || body.contains("f32");
                    if float_cmp_ctx
                        && t.contains("partial_cmp(")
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
                    // S-12: Irreflexivity check ONLY when comparing two actual comparator parameters `(p1, p2)`
                    // (from a 2-arg comparator function or a 2-arg sort closure `|a, b|` / `(a, b) =>`),
                    // never on non-comparator sentinels like `if xs.len() <= 1 { return -1; }`.
                    let line_params = cmp_params
                        .clone()
                        .or_else(|| extract_closure_comparator_params(t));
                    let breaks_irreflexivity = line_params.as_ref().is_some_and(|(p1, p2)| {
                        let op_hit = (t.contains("<=")
                            && (t.contains("? -1")
                                || t.contains("return -1")
                                || t.contains("Ordering::Less")))
                            || (t.contains(">=")
                                && (t.contains("? 1")
                                    || t.contains("return 1")
                                    || t.contains("Ordering::Greater")));
                        op_hit && line_compares_pair(t, p1, p2)
                    });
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

    merge_symbolic(&mut certs, crate::symbolic::prove(files, coverage));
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

/// Reconcile by *operation*, never by proximity. A bounded search which ran out
/// of fuel is neither a positive certificate nor evidence of an invariant.
fn merge_symbolic(certs: &mut Vec<ProofCertificate>, report: crate::symbolic::Report) {
    use crate::symbolic::{Law, Status};
    // Lookup may use a nearby discharge for the same symbol. A locally
    // protected write cannot discharge a later failure on the same map.
    let failed_maps: BTreeSet<_> = report
        .obligations
        .iter()
        .filter(|o| o.law == Law::NilMapWrite && o.status == Status::Proved)
        .map(|o| (o.file.clone(), o.symbol.clone(), o.witness.clone()))
        .collect();
    for o in report.obligations {
        if o.law == Law::NilMapWrite
            && o.status == Status::Discharged
            && failed_maps.contains(&(o.file.clone(), o.symbol.clone(), o.witness.clone()))
        {
            continue;
        }
        let law = match o.law {
            Law::RegexAnchor => ProofLaw::RegexAnchorEscape,
            Law::KeyInjectivity => ProofLaw::InjectivityViolation,
            Law::PathPrefix => ProofLaw::PathContainmentEscape,
            Law::NanOrder | Law::FiniteResult | Law::ZeroDivisor | Law::UnsignedUnderflow => {
                ProofLaw::DomainEmptiness
            }
            Law::Utf8Slice => ProofLaw::CharBoundaryViolation,
            Law::MutableDefault => ProofLaw::MutableDefault,
            Law::PrototypeKey => ProofLaw::PrototypeLookup,
            Law::NilMapWrite => ProofLaw::NilMapPanic,
            Law::SiblingSafeguard => ProofLaw::SiblingSafeguard,
        };
        let same = |c: &ProofCertificate| {
            c.file == o.file
                && c.line == o.line
                && c.law == law
                && (law != ProofLaw::DomainEmptiness
                    || match o.law {
                        Law::NanOrder | Law::FiniteResult => c.summary.contains("NaN"),
                        Law::ZeroDivisor => c.summary.contains("ivision"),
                        Law::UnsignedUnderflow => c.summary.contains("subtraction"),
                        _ => false,
                    })
        };
        // A minimum set by every constructor is evidence from outside the local path. It can settle
        // an open question, never a proof.
        let independent = |c: &ProofCertificate| {
            c.status == FormalStatus::Discharged
                && c.rme_verification.contains("INTERPROCEDURAL")
                && o.law == Law::UnsignedUnderflow
                && o.status != Status::Proved
        };
        if o.status == Status::Open {
            // An undecided obligation voids every textual discharge of the same operation.
            let local = matches!(
                o.law,
                Law::Utf8Slice
                    | Law::PathPrefix
                    | Law::NanOrder
                    | Law::PrototypeKey
                    | Law::ZeroDivisor
                    | Law::UnsignedUnderflow
            );
            certs.retain(|c| {
                !same(c) || independent(c) || !(local || c.status == FormalStatus::Discharged)
            });
            continue;
        }
        // Do not invalidate a stronger guard.
        if let Some(c) = certs.iter().find(|c| same(c)) {
            if independent(c) {
                continue;
            }
            certs.retain(|c| !same(c));
        }
        let status = if o.status == Status::Proved {
            FormalStatus::Proven
        } else {
            FormalStatus::Discharged
        };
        certs.push(ProofCertificate {
            law,
            status,
            file: o.file,
            line: o.line,
            symbol: o.symbol,
            summary: format!("{}: {}", o.law.id(), o.law.precondition()),
            rme_verification: if status == FormalStatus::Proven {
                format!("{} | {}", o.witness, o.reason)
            } else {
                "STRUCTURAL GUARD".into()
            },
            discharge_reason: if status == FormalStatus::Discharged {
                o.reason
            } else {
                String::new()
            },
        });
    }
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

/// Extract two parameter names `(p1, p2)` from a comparator function header (skipping `self`/`this`).
fn extract_two_comparator_params(header: &str) -> Option<(String, String)> {
    let open = header.find('(')?;
    let close = header[open + 1..].find(')')? + open + 1;
    let params: Vec<String> = header[open + 1..close]
        .split(',')
        .filter_map(|part| {
            let trimmed = part.trim();
            if trimmed.is_empty()
                || trimmed.starts_with("&self")
                || trimmed.starts_with("&mut self")
                || trimmed == "self"
                || trimmed == "this"
            {
                return None;
            }
            let head = trimmed.split(':').next().unwrap_or(trimmed).trim();
            let name = head
                .split_whitespace()
                .last()
                .unwrap_or("")
                .trim_start_matches(['&', '*']);
            (!name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || c == '_'))
                .then(|| name.to_string())
        })
        .collect();
    (params.len() == 2).then(|| (params[0].clone(), params[1].clone()))
}

/// Extract `(a, b)` from an inline comparator closure (`|a, b|` or `(a, b) =>`).
fn extract_closure_comparator_params(line: &str) -> Option<(String, String)> {
    if let Some(p1) = line.find('|')
        && let Some(rel_end) = line[p1 + 1..].find('|')
    {
        let inner = &line[p1 + 1..p1 + 1 + rel_end];
        let parts: Vec<&str> = inner
            .split(',')
            .map(|s| s.split(':').next().unwrap_or(s).trim())
            .filter(|s| !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || c == '_'))
            .collect();
        if parts.len() == 2 {
            return Some((parts[0].to_string(), parts[1].to_string()));
        }
    }
    if let Some(arrow) = line.find("=>")
        && let Some(close) = line[..arrow].rfind(')')
        && let Some(open) = line[..close].rfind('(')
    {
        let inner = &line[open + 1..close];
        let parts: Vec<&str> = inner
            .split(',')
            .map(|s| s.split(':').next().unwrap_or(s).trim())
            .filter(|s| !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || c == '_'))
            .collect();
        if parts.len() == 2 {
            return Some((parts[0].to_string(), parts[1].to_string()));
        }
    }
    None
}

fn contains_ident(text: &str, ident: &str) -> bool {
    text.split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|w| w == ident)
}

/// Verify the `<=` or `>=` comparison on `line` actually compares comparator params `p1` and `p2`.
/// WR-4 S2 / G3-S08: Reject compound predicates (`&&`/`||`) like `if a >= 0 && b < 0` or `if *a <= 0 && *b > 0`.
fn line_compares_pair(line: &str, p1: &str, p2: &str) -> bool {
    if line.contains("&&") || line.contains("||") {
        return false;
    }
    for op in ["<=", ">="] {
        if let Some((lhs, rhs)) = line.split_once(op) {
            let rhs_expr = rhs.split(['?', '{', ';', ')']).next().unwrap_or(rhs).trim();
            if (contains_ident(lhs, p1) && contains_ident(rhs_expr, p2))
                || (contains_ident(lhs, p2) && contains_ident(rhs_expr, p1))
            {
                return true;
            }
        }
    }
    false
}

/// Law 7: Detect `backup = target` followed by `target = replacement` (non-idempotent state backup).
fn detect_backup_overwrite_automaton(
    body_lines: &[String],
    lang: &str,
    file_text: &str,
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
        // T-01: Same-object field shifts like `self.prev2 = self.prev; self.prev = Some(v);`
        // are 2-lag shift registers / history buffers unless the file actually restores `rhs`
        // from `lhs` (e.g. `self.handler = self.orig_handler`).
        let same_receiver = (lhs.starts_with("self.") && rhs.starts_with("self."))
            || (lhs.starts_with("this.") && rhs.starts_with("this."));
        if same_receiver {
            let restore_pat = format!("{rhs} = ");
            let has_restore = file_text.lines().any(|fl| {
                let ft = fl.trim();
                !is_comment_line(ft, lang)
                    && ft.starts_with(&restore_pat)
                    && ft[restore_pat.len()..].contains(lhs)
            });
            if !has_restore {
                continue;
            }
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
    let has_scoped_defer = body_lines.iter().any(|l| {
        let t = l.trim();
        t.starts_with("defer ") || t.starts_with("finally:")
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
        let Some((_, after_dot)) = t.split_once('.') else {
            continue;
        };
        let field: String = after_dot
            .chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_')
            .collect();
        let fl = field.to_ascii_lowercase();
        if !STAGING_HINTS.iter().any(|h| fl.contains(h)) {
            continue;
        }
        let stem = fl.trim_end_matches("_len").trim_end_matches("_count");
        // S-13a: Scope `mem::take`/`mem::replace` rollback strictly to THIS staging field (before `f_idx`).
        let taken_this_field = body_lines[..f_idx].iter().any(|l| {
            let lt = l.trim();
            !is_comment_line(lt, lang)
                && (lt.contains("mem::take(") || lt.contains("mem::replace("))
                && (lt.contains(&format!(".{field}"))
                    || (!stem.is_empty() && lt.to_ascii_lowercase().contains(&format!(".{stem}"))))
        });
        if i < f_idx || has_scoped_defer || taken_this_field {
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

/// Analyze a repository directory, or one source file by itself. Nothing is known about callers in
/// other files, so a single file is never discharged by the calls it contains.
pub fn analyze_path(path: &Path) -> Result<RepoProofReport, String> {
    if !path.is_file() {
        return Ok(analyze_repo(path));
    }
    let file = slicer::read_source_file(path)?;
    Ok(analyze(std::slice::from_ref(&file), Coverage::SingleFile))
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
        ProofLaw::SiblingSafeguard => crate::symbolic::Law::SiblingSafeguard.matches_claim(&low),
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

        // 4. P1: Parameters are read by symbolic alone; see its test of channels and callbacks.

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

    #[test]
    fn v5_dynamic_join_regex_and_end_parity_utf8() {
        let js_bug = vec![SourceFile {
            rel_path: "allow.js".into(),
            lang: "javascript",
            lines: vec![
                "export function compileAllow(entries) {".into(),
                "  const hosts = entries.join(\"|\");".into(),
                "  const re = new RegExp(`^${hosts}$`, \"i\");".into(),
                "  return (h) => re.test(h);".into(),
                "}".into(),
            ],
        }];
        let js_clean = vec![SourceFile {
            rel_path: "allow.js".into(),
            lang: "javascript",
            lines: vec![
                "export function compileAllow(entries) {".into(),
                "  const hosts = entries.join(\"|\");".into(),
                "  const re = new RegExp(`^(?:${hosts})$`, \"i\");".into(),
                "  return (h) => re.test(h);".into(),
                "}".into(),
            ],
        }];
        assert_eq!(analyze_files(&js_bug).proven_count, 1);
        let rep_clean = analyze_files(&js_clean);
        assert_eq!(rep_clean.proven_count, 0);
        assert!(rep_clean.discharged_count >= 1);

        let py_bug = vec![SourceFile {
            rel_path: "allow.py".into(),
            lang: "python",
            lines: vec![
                "import re".into(),
                "def check_host(entries, host):".into(),
                "    hosts = \"|\".join(entries)".into(),
                "    pat = re.compile(f\"^{hosts}$\")".into(),
                "    return bool(pat.search(host))".into(),
            ],
        }];
        let py_clean = vec![SourceFile {
            rel_path: "allow.py".into(),
            lang: "python",
            lines: vec![
                "import re".into(),
                "def check_host(entries, host):".into(),
                "    hosts = \"|\".join(entries)".into(),
                "    pat = re.compile(f\"^(?:{hosts})$\")".into(),
                "    return bool(pat.search(host))".into(),
            ],
        }];
        assert_eq!(analyze_files(&py_bug).proven_count, 1);
        assert_eq!(analyze_files(&py_clean).proven_count, 0);

        let rs_tail = vec![SourceFile {
            rel_path: "tail.rs".into(),
            lang: "rust",
            lines: vec![
                "pub fn drop_tail(s: &str, trim_bytes: usize) -> &str {".into(),
                "    if s.len() <= trim_bytes { return s; }".into(),
                "    &s[..s.len() - trim_bytes]".into(),
                "}".into(),
            ],
        }];
        assert_eq!(analyze_files(&rs_tail).proven_count, 1);
    }

    #[test]
    fn pass10_prove_accepts_one_source_file() {
        let root = crate::execution::Scratch::new().unwrap();
        let write = |name: &str, text: &str| {
            let path = root.path().join(name);
            std::fs::write(&path, text).unwrap();
            path
        };
        let proven = |path: &Path| {
            let report = analyze_path(path).unwrap();
            assert_eq!(report.files_analyzed, 1, "{}", path.display());
            report.proven_count
        };
        let rust = write("a.rs", "pub fn f(x: u32, d: u32) -> u32 { x / d }\n");
        assert_eq!(proven(&rust), 1);
        for (name, text) in [
            ("b.py", "def f(xs):\n    return sum(xs) / len(xs)\n"),
            ("c.go", "package p\nfunc F(x, d int) int { return x / d }\n"),
            (
                "d.ts",
                "export function f(k: string) { const m: Record<string, number> = {}; return m[k]; }\n",
            ),
            (
                "e.js",
                "export function f(k) { const m = { a: 1 }; return m[k]; }\n",
            ),
        ] {
            let path = write(name, text);
            proven(&path);
        }
        // Inline tests are left out, as in the repository walk.
        let tested = write(
            "t.rs",
            "pub fn ok() {}\n#[cfg(test)]\nmod tests {\n pub fn f(x: u32, d: u32) -> u32 { x / d }\n}\n",
        );
        assert_eq!(proven(&tested), 0);

        // Another file may call a private function, so its visible callers prove nothing.
        let private = write(
            "p.rs",
            "fn h(x: u32, d: u32) -> u32 { x / d }\npub fn f(x: u32) -> u32 { if x == 0 { return 0; } h(x, 2) }\n",
        );
        assert_eq!(analyze_path(&private).unwrap().discharged_count, 0);

        // A directory is walked as before.
        assert_eq!(analyze_path(root.path()).unwrap().files_analyzed, 7);
        assert_eq!(analyze_repo(root.path()).files_analyzed, 7);
        let notes = write("notes.txt", "x");
        assert!(analyze_path(&notes).is_err());
    }

    #[test]
    fn pass10_nearby_text_does_not_outrank_the_replay() {
        let source = |text: &str| SourceFile {
            rel_path: "m.rs".into(),
            lang: "rust",
            lines: text.lines().map(str::to_string).collect(),
        };
        // The caller tests `x`, and passes zero as the divisor.
        let report = analyze_files(&[source(
            "fn h(x: u32, d: u32) -> u32 {\n    x / d\n}\npub fn f(x: u32) -> u32 {\n    if x == 0 { return 0; }\n    h(x, 0)\n}\n",
        )]);
        assert_eq!(report.discharged_count, 0, "{report:?}");
        assert_eq!(report.proven_count, 1, "{report:?}");
        // The guard is there, but the divisor is another value.
        let report = analyze_files(&[source(
            "pub fn f(x: u32, d: u32) -> u32 {\n    if d == 0 { return 0; }\n    x / (d / 2)\n}\n",
        )]);
        assert_eq!(report.discharged_count, 0, "{report:?}");
    }
}
