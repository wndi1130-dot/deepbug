//! Stage 1: Multi-language neuro-symbolic context-enriched slicer.
//!
//! Directly mitigates empirically observed single-file LLM false positives:
//! - FP-1 (Unseen custom wrapper callee, e.g. `mdbook_core::utils::fs::write`):
//!   Builds a repo-wide local symbol index and injects definitions of referenced non-std callees.
//! - FP-5 (Unseen call-site guard/clone, e.g. `data.clone()` before `render_404`):
//!   Injects cross-file / out-of-window call-site snippets for functions defined in the shard.
//! - SZZ Git-History Anchoring:
//!   Injects recent merged bugfix commits so scouts prioritize real defect classes for the repo.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::json;

const SKIP_DIRS: &[&str] = &[
    ".git",
    "target",
    "node_modules",
    "__pycache__",
    ".venv",
    "venv",
    ".tox",
    ".pytest_cache",
    ".mypy_cache",
    ".next",
    "coverage",
    "dist",
    "build",
    "vendor",
    "tests",
    "test",
    "__tests__",
    "__fixtures__",
    "__mocks__",
    "testing",
    "fixtures",
    "benches",
    "bench",
    "examples",
    "example",
    "snapshots",
    "__snapshots__",
    "generated",
    ".github",
    ".buildkite",
    "ci",
    "scripts",
    "sample_files",
    "samples",
    "testdata",
    "fuzz",
    "corpus",
    "docs",
    "doc",
    "website",
    "sandbox",
    "demo",
    "demos",
    "playground",
    "playgrounds",
    "test_graphs",
    "test_utils",
    "__testutils__",
];

fn is_skipped_dir_name(name: &str) -> bool {
    SKIP_DIRS.contains(&name)
        || name.ends_with("-demo")
        || name.ends_with("_demo")
        || name.ends_with("-demos")
        || name.ends_with("_demos")
        || name.ends_with("-example")
        || name.ends_with("_example")
        || name.ends_with("-examples")
        || name.ends_with("_examples")
        || name.ends_with("-bench")
        || name.ends_with("_bench")
        || name.ends_with("-benches")
        || name.ends_with("_benches")
}

const IGNORE_COMMON_CALLEES: &[&str] = &[
    "new",
    "default",
    "clone",
    "into",
    "from",
    "unwrap",
    "expect",
    "ok",
    "err",
    "some",
    "none",
    "push",
    "pop",
    "len",
    "is_empty",
    "iter",
    "collect",
    "map",
    "filter",
    "and_then",
    "or_else",
    "unwrap_or",
    "unwrap_or_else",
    "as_ref",
    "as_str",
    "to_string",
    "to_owned",
    "format",
    "println",
    "eprintln",
    "debug",
    "trace",
    "info",
    "warn",
    "error",
    "assert",
    "assert_eq",
    "vec",
    "get",
    "insert",
    "remove",
    "contains",
    "starts_with",
    "ends_with",
    "split",
    "trim",
    "replace",
    "join",
    "parse",
    "read",
    "str",
    "int",
    "list",
    "dict",
    "set",
    "range",
    "enumerate",
    "isinstance",
    "getattr",
    "setattr",
    "hasattr",
    "append",
    "extend",
    "items",
    "keys",
    "values",
    "strip",
    "name",
    "run",
    "render",
    "fmt",
    "drop",
    "next",
    "hash",
    "eq",
    "cmp",
    "open",
    "close",
    "load",
    "save",
    "build",
    "init",
    "check",
    "test",
    "main",
    "start",
    "stop",
    "send",
    "recv",
];

#[derive(Debug, Clone)]
pub struct SymbolDef {
    pub name: String,
    pub rel_path: String,
    pub start_line: usize,
    pub has_body: bool,
    pub snippet: String,
}

#[derive(Debug, Clone)]
pub struct SourceFile {
    pub rel_path: String,
    pub lang: &'static str,
    pub lines: Vec<String>,
}

fn detect_lang(path: &Path) -> Option<&'static str> {
    match path.extension()?.to_str()? {
        "rs" => Some("rust"),
        "py" => Some("python"),
        "ts" | "tsx" | "mts" => Some("typescript"),
        "js" | "mjs" => Some("javascript"),
        "go" => Some("go"),
        _ => None,
    }
}

fn is_skipped_file(rel: &Path) -> bool {
    for comp in rel.parent().into_iter().flat_map(|p| p.components()) {
        let s = comp.as_os_str().to_string_lossy().to_ascii_lowercase();
        if is_skipped_dir_name(&s) {
            return true;
        }
    }
    let name = rel
        .file_name()
        .map(|s| s.to_string_lossy().to_ascii_lowercase())
        .unwrap_or_default();
    let stem = name
        .rsplit_once('.')
        .map_or(name.as_str(), |(stem, _)| stem);
    stem.ends_with(".test")
        || stem.ends_with(".spec")
        || stem.ends_with(".generated")
        || name.ends_with(".d.ts")
        || name.ends_with(".d.mts")
        || name.ends_with(".min.js")
        || name.ends_with(".min.mjs")
        || name.ends_with("_test.go")
        || name.ends_with("_test.py")
        || name.starts_with("test_")
        || name.ends_with("_test.rs")
        || name.ends_with("_tests.rs")
        || name == "tests.rs"
        || name == "types.ts"
}

fn strip_rust_cfg_test(lines: Vec<String>) -> Vec<String> {
    for (idx, line) in lines.iter().enumerate() {
        if line.trim() == "#[cfg(test)]" {
            let end = (idx + 4).min(lines.len());
            let lookahead = lines[idx..end].join(" ");
            if lookahead.contains("mod test") || lookahead.contains("mod tests") {
                return lines[..idx].to_vec();
            }
        }
    }
    lines
}

fn walk_sources(dir: &Path, root: &Path, out: &mut Vec<SourceFile>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for p in paths {
        let Ok(rel) = p.strip_prefix(root) else {
            continue;
        };
        if p.is_symlink() {
            continue;
        }
        if p.is_dir() {
            let name = p
                .file_name()
                .map(|s| s.to_string_lossy().to_ascii_lowercase())
                .unwrap_or_default();
            if !is_skipped_dir_name(&name) {
                walk_sources(&p, root, out);
            }
            continue;
        }
        let Some(lang) = detect_lang(&p) else {
            continue;
        };
        if is_skipped_file(rel) {
            continue;
        }
        let Ok(raw) = fs::read_to_string(&p) else {
            continue;
        };
        let mut lines: Vec<String> = raw.lines().map(str::to_string).collect();
        if lang == "rust" {
            lines = strip_rust_cfg_test(lines);
        }
        // Keep the Rust shard threshold. A complete JS, Python or Go helper can be one line.
        let min_lines = if lang == "rust" { 15 } else { 1 };
        let code_lines = lines
            .iter()
            .filter(|l| {
                let t = l.trim();
                !t.is_empty() && !t.starts_with("//") && !t.starts_with('#')
            })
            .take(min_lines)
            .count();
        if code_lines < min_lines {
            continue;
        }
        out.push(SourceFile {
            rel_path: rel.to_string_lossy().replace('\\', "/"),
            lang,
            lines,
        });
    }
}

pub fn collect_all_sources_pub(repo_dir: &Path, out: &mut Vec<SourceFile>) {
    walk_sources(repo_dir, repo_dir, out);
}

// Token offsets come from str operations or char widths, never arbitrary byte offsets.
// Keep only names and call locations after scanning a file, not a repository-wide token tree.
#[derive(Clone, Copy)]
struct Token<'a> {
    text: &'a str,
    line: usize,
}

fn ident_char(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '$')
}

fn is_ident(text: &str) -> bool {
    text.starts_with(|c: char| c.is_alphabetic() || matches!(c, '_' | '$'))
}

fn tokenize<'a>(lines: &'a [String], lang: &str) -> Vec<Token<'a>> {
    let mut tokens = Vec::new();
    // Unlabelled snippets use the original ASCII word boundaries and include prose.
    let word_char = |c: char| ident_char(c) && (!lang.is_empty() || c.is_ascii());
    let mut multiline: Option<&str> = None;
    for (line, source) in lines.iter().enumerate() {
        let mut rest = source.as_str();
        while !rest.is_empty() {
            if let Some(end) = multiline {
                let Some((_, tail)) = rest.split_once(end) else {
                    break;
                };
                multiline = None;
                rest = tail;
                continue;
            }
            rest = rest.trim_start();
            let Some(first) = rest.chars().next() else {
                break;
            };
            if lang == "python" {
                if first == '#' {
                    break;
                }
                if rest.starts_with("\"\"\"") || rest.starts_with("'''") {
                    multiline = Some(&rest[..3]);
                    rest = &rest[3..];
                    continue;
                }
            } else if !lang.is_empty() && rest.starts_with("//") {
                break;
            } else if let Some(tail) = rest.strip_prefix("/*") {
                multiline = Some("*/");
                rest = tail;
                continue;
            }
            // A Rust lifetime starts with a quote but has no closing quote.
            let lifetime = lang == "rust"
                && first == '\''
                && rest[1..].starts_with(ident_char)
                && rest.chars().nth(2) != Some('\'');
            if !lifetime && matches!(first, '\'' | '"' | '`') {
                rest = &rest[1..];
                let mut escaped = false;
                let end = rest.find(|ch| {
                    let closes = !escaped && ch == first;
                    escaped = !escaped && ch == '\\';
                    closes
                });
                if let Some(end) = end {
                    rest = &rest[end + 1..];
                    continue;
                }
                if first == '`' || lang == "rust" {
                    multiline = Some(if first == '`' { "`" } else { "\"" });
                }
                break;
            }
            let width = if word_char(first) {
                rest.find(|c| !word_char(c)).unwrap_or(rest.len())
            } else if rest.starts_with("::") || rest.starts_with("?.") || rest.starts_with("=>") {
                2
            } else if rest.starts_with("...") {
                3
            } else {
                first.len_utf8()
            };
            let (text, tail) = rest.split_at(width);
            tokens.push(Token { text, line });
            rest = tail;
        }
    }
    tokens
}

fn word<'a>(tokens: &[Token<'a>], i: usize) -> &'a str {
    tokens.get(i).map_or("", |t| t.text)
}

// Return the first token after a balanced receiver, parameter list or type argument list.
fn after_group(tokens: &[Token<'_>], start: usize) -> Option<usize> {
    let open = word(tokens, start);
    let close = match open {
        "(" => ")",
        "<" => ">",
        "[" => "]",
        "{" => "}",
        _ => return None,
    };
    let mut depth = 0;
    for (offset, token) in tokens[start..].iter().enumerate() {
        if token.text == open {
            depth += 1;
        } else if token.text == close {
            depth -= 1;
            if depth == 0 {
                return Some(start + offset + 1);
            }
        } else if open == "<" && token.text == ";" {
            break;
        }
    }
    None
}

fn web_language(lang: &str) -> bool {
    matches!(lang, "typescript" | "javascript")
}

// A variable initialized with a call (const x = make()) is not a function declaration.
fn function_initializer(tokens: &[Token<'_>], mut i: usize) -> bool {
    if word(tokens, i) == "async" {
        i += 1;
    }
    match word(tokens, i) {
        "function" => true,
        "(" => after_group(tokens, i).is_some_and(|end| word(tokens, end) == "=>"),
        name => is_ident(name) && word(tokens, i + 1) == "=>",
    }
}

fn parameters(tokens: &[Token<'_>], name: usize, lang: &str) -> Option<usize> {
    let mut i = name + 1;
    if (web_language(lang) && matches!(word(tokens, i), "?" | "?."))
        || (lang == "rust" && word(tokens, i) == "::" && word(tokens, i + 1) == "<")
    {
        i += 1;
    }
    if (word(tokens, i) == "<" && (lang == "rust" || web_language(lang)))
        || (word(tokens, i) == "[" && matches!(lang, "go" | "python"))
    {
        i = after_group(tokens, i)?;
    }
    (word(tokens, i) == "(").then_some(i)
}

fn has_body(tokens: &[Token<'_>], name: usize, lang: &str) -> bool {
    let Some(start) = parameters(tokens, name, lang).and_then(|i| after_group(tokens, i)) else {
        return false;
    };
    for i in start..tokens.len() {
        match tokens[i].text {
            ":" if lang == "python" => {
                return !matches!(word(tokens, i + 1), "" | "pass" | "...")
                    && !(word(tokens, i + 1) == "raise"
                        && word(tokens, i + 2) == "NotImplementedError");
            }
            "{" => {
                // TypeScript object return types and Go struct returns can precede the body.
                if (web_language(lang) && word(tokens, i - 1) == ":")
                    || (lang == "go" && matches!(word(tokens, i - 1), "struct" | "interface"))
                {
                    return after_group(tokens, i).is_some_and(|end| word(tokens, end) == "{");
                }
                return true;
            }
            ";" | "}" | "fn" | "func" | "function" | "class" | "def" => break,
            _ => {}
        }
    }
    false
}

#[derive(Clone, Copy)]
struct Declaration<'a> {
    name: &'a str,
    line: usize,
    has_body: bool,
}

#[derive(Clone, Copy)]
struct Call<'a> {
    name: &'a str,
    qualifier: Option<&'a str>,
    line: usize,
}

#[derive(Default)]
struct References<'a> {
    declarations: Vec<Declaration<'a>>,
    calls: Vec<Call<'a>>,
}

// In `impl<T> Trait for module::Type<T>`, index the implementing type, not the trait.
fn impl_target(tokens: &[Token<'_>], mut i: usize) -> Option<usize> {
    if word(tokens, i) == "<" {
        i = after_group(tokens, i)?;
    }
    let mut name = i;
    while i < tokens.len() {
        match tokens[i].text {
            "{" | "where" => return Some(name),
            ";" | "}" => break,
            "for" | "::" => name = i + 1,
            "<" => {
                i = after_group(tokens, i)?;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn analyze(file: &SourceFile) -> References<'_> {
    let lang = file.lang;
    let tokens = tokenize(&file.lines, lang);
    let mut refs = References::default();
    let mut depth = 0usize;
    let mut class_depths = Vec::new();
    let mut pending_class = false;
    let mut i = 0;
    while i < tokens.len() {
        let Token { text, line } = tokens[i];
        let prev = i.checked_sub(1).map_or("", |j| tokens[j].text);
        if web_language(lang) || lang == "go" {
            match text {
                "{" => {
                    depth += 1;
                    if pending_class {
                        class_depths.push(depth);
                        pending_class = false;
                    }
                }
                "}" => {
                    if class_depths.last() == Some(&depth) {
                        class_depths.pop();
                    }
                    depth = depth.saturating_sub(1);
                }
                "class" | "interface" if !matches!(prev, "." | "?.") => pending_class = true,
                _ => {}
            }
        }
        let next = word(&tokens, i + 1);
        if web_language(lang)
            && matches!(prev, "const" | "let" | "var")
            && is_ident(text)
            && next == "="
            && function_initializer(&tokens, i + 2)
        {
            refs.declarations.push(Declaration {
                name: text,
                line,
                has_body: true,
            });
        }
        let decl = match (lang, text) {
            ("rust", "fn") | ("python", "def") => Some(i + 1),
            ("rust", "impl")
                if matches!(prev, "" | "{" | "}" | "]" | ";" | "unsafe" | "default") =>
            {
                impl_target(&tokens, i + 1)
            }
            ("go", "func") if next == "(" => {
                after_group(&tokens, i + 1).filter(|&j| word(&tokens, j + 1) == "(")
            }
            ("go", "func") => Some(i + 1),
            ("python" | "typescript" | "javascript", "class") => Some(i + 1),
            ("typescript" | "javascript", "function") => Some(i + 1 + usize::from(next == "*")),
            _ => None,
        };
        if let Some(j) = decl.filter(|&j| is_ident(word(&tokens, j))) {
            refs.declarations.push(Declaration {
                name: tokens[j].text,
                line,
                has_body: matches!(text, "impl" | "class") || has_body(&tokens, j, lang),
            });
            i = j + 1;
            continue;
        }

        if is_ident(text)
            && !matches!(
                text,
                "if" | "for" | "while" | "switch" | "catch" | "function" | "func" | "fn"
            )
            && let Some(open) = parameters(&tokens, i, lang)
        {
            // Keep calls in method bodies, even when written on the declaration line.
            let member = class_depths.last() == Some(&depth)
                && !matches!(prev, "." | "?." | "=" | "new" | ":" | "return" | "@" | "(");
            let object_method = web_language(lang)
                && matches!(prev, "{" | "," | "async" | "get" | "set" | "*")
                && after_group(&tokens, open)
                    .is_some_and(|end| matches!(word(&tokens, end), "{" | ":"));
            if member || object_method {
                refs.declarations.push(Declaration {
                    name: text,
                    line,
                    has_body: lang != "go" && has_body(&tokens, i, lang),
                });
            } else {
                let qualifier = (i >= 2
                    && (prev == "::" || (lang != "rust" && matches!(prev, "." | "?.")))
                    && is_ident(tokens[i - 2].text))
                .then(|| tokens[i - 2].text);
                refs.calls.push(Call {
                    name: text,
                    qualifier,
                    line,
                });
            }
        }
        i += 1;
    }
    refs
}

fn add_symbols(
    file: &SourceFile,
    refs: &References<'_>,
    index: &mut HashMap<String, Vec<SymbolDef>>,
) {
    for &Declaration {
        name,
        line,
        has_body,
    } in &refs.declarations
    {
        let end = (line + 16).min(file.lines.len());
        let mut snippet = vec![format!("// {}:L{}-L{}", file.rel_path, line + 1, end)];
        for (offset, l) in file.lines[line..end].iter().enumerate() {
            snippet.push(format!("{:4}: {}", line + 1 + offset, l));
        }
        index.entry(name.to_string()).or_default().push(SymbolDef {
            name: name.to_string(),
            rel_path: file.rel_path.clone(),
            start_line: line + 1,
            has_body,
            snippet: snippet.join("\n"),
        });
    }
}

pub fn build_symbol_index(files: &[SourceFile]) -> HashMap<String, Vec<SymbolDef>> {
    let mut index = HashMap::new();
    for f in files {
        add_symbols(f, &analyze(f), &mut index);
    }
    index
}

type CallSites = HashMap<String, Vec<(usize, usize)>>;

fn add_call_sites(
    file_idx: usize,
    refs: &References<'_>,
    symbols: &HashMap<String, Vec<SymbolDef>>,
    sites: &mut CallSites,
) {
    for call in &refs.calls {
        if symbols.contains_key(call.name) {
            let entry = sites.entry(call.name.to_string()).or_default();
            if entry.len() < 12 && entry.last().map(|&(fi, _)| fi) != Some(file_idx) {
                entry.push((file_idx, call.line));
            }
        }
    }
}

/// Inverted O(1) lookup from symbol name to bounded (file index, line index) call sites.
pub fn build_callsite_index(
    files: &[SourceFile],
    sym_index: &HashMap<String, Vec<SymbolDef>>,
) -> CallSites {
    let mut sites = CallSites::new();
    for (file_idx, f) in files.iter().enumerate() {
        add_call_sites(file_idx, &analyze(f), sym_index, &mut sites);
    }
    sites
}

fn language_family(lang: &str) -> &str {
    if web_language(lang) {
        "typescript"
    } else {
        lang
    }
}

#[derive(Default)]
struct LanguageIndex {
    symbols: HashMap<String, Vec<SymbolDef>>,
    sites: CallSites,
}

fn resolve_callees<'a>(
    file: &SourceFile,
    refs: &References<'_>,
    window: std::ops::Range<usize>,
    symbols: &'a HashMap<String, Vec<SymbolDef>>,
) -> Vec<&'a str> {
    let mut seen = HashSet::new();
    let mut calls: Vec<_> = refs
        .calls
        .iter()
        .skip(refs.calls.partition_point(|c| c.line < window.start))
        .take_while(|c| c.line < window.end)
        .filter(|c| {
            file.lang != "rust"
                || (c.name.len() >= 3
                    && !c.name.starts_with(|ch: char| ch.is_ascii_uppercase())
                    && (c.qualifier.is_some() || !IGNORE_COMMON_CALLEES.contains(&c.name)))
        })
        .filter(|c| seen.insert((c.qualifier, c.name)))
        .collect();
    calls.sort_by_key(|c| c.qualifier.is_none());

    let mut blocks = Vec::new();
    let mut included = HashSet::new();
    for call in calls {
        let Some(defs) = symbols.get(call.name) else {
            continue;
        };
        let mut ordered: Vec<_> = defs
            .iter()
            .filter(|d| d.rel_path != file.rel_path || !window.contains(&(d.start_line - 1)))
            .collect();
        // Preserve this ordering in the prompt, even when a signature sorts first by path.
        ordered.sort_by_key(|d| {
            let qualified = call.qualifier.is_some_and(|q| {
                let path = Path::new(&d.rel_path);
                path.file_stem().is_some_and(|s| s == q) || path.iter().any(|s| s == q)
            });
            (!d.has_body, !qualified)
        });
        for d in ordered {
            if included.insert((&d.rel_path, &d.name)) && !blocks.contains(&d.snippet.as_str()) {
                blocks.push(d.snippet.as_str());
                if blocks.len() == 6 {
                    return blocks;
                }
            }
        }
    }
    blocks
}

fn find_external_call_sites(
    defined_names: &[String],
    self_path: &str,
    self_start: usize,
    self_end: usize,
    all_files: &[SourceFile],
    callsite_index: &CallSites,
    limit: usize,
) -> Vec<String> {
    let mut sites = Vec::new();
    for name in defined_names {
        let Some(entries) = callsite_index.get(name) else {
            continue;
        };
        for &(file_idx, idx) in entries {
            let f = &all_files[file_idx];
            let line_no = idx + 1;
            if f.rel_path == self_path && line_no >= self_start && line_no <= self_end {
                continue;
            }
            let ctx_start = idx.saturating_sub(4);
            let ctx_end = (idx + 3).min(f.lines.len());
            let mut block = vec![format!(
                "// Call site of `{name}` in {}:L{}",
                f.rel_path, line_no
            )];
            for (off, l) in f.lines[ctx_start..ctx_end].iter().enumerate() {
                block.push(format!("{:4}: {}", ctx_start + 1 + off, l));
            }
            sites.push(block.join("\n"));
            if sites.len() >= limit {
                return sites;
            }
        }
    }
    sites
}

fn recent_bugfix_commits(repo_dir: &Path) -> Vec<String> {
    let Ok(out) = Command::new("git")
        .args([
            "-C",
            &repo_dir.display().to_string(),
            "log",
            "-n",
            "30",
            "--oneline",
            "--grep=fix\\|bug\\|panic\\|crash\\|overflow\\|deadlock",
            "-i",
        ])
        .output()
    else {
        return Vec::new();
    };
    if !out.status.success() {
        return Vec::new();
    }
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .take(8)
        .map(str::to_string)
        .collect()
}

const SYSTEM_PROMPT_V2: &str = r#"You are a principal open-source systems engineer auditing production code for REAL, INDISPUTABLE, reproducible bugs worthy of an upstream PR.
HARD ANTI-FALSE-POSITIVE RULES (empirically calibrated on 300+ Tier-0 OSS shards + RFCScan/Alibi):
1. ALWAYS check the provided `RESOLVED LOCAL CALLEES` and `CALL SITES` blocks before claiming a bug:
   - Never assume `fs::write` / helper wrappers behave like stdlib when a custom local wrapper is shown (FP-1).
   - Never trust a stale code comment over standard specs/RFCs/POSIX behavior (FP-2).
   - Never flag intentional explicit overwrites/fallbacks (FP-3) or intentional short-lived CLI `Box::leak` (FP-4).
   - Never claim shared mutable state corruption if the call site clones the map/struct first (FP-5).
   - Never flag private helpers whose only callers pass hardcoded ASCII/safe constants (FP-6).
   - Consider whether an unusual behavior could be an intentional regression fix / Chesterton's Fence (FP-7).
   - Never report a `panic -> Err` conversion when every public caller unwraps the result anyway (FP-8).
   - Verify exact stdlib/external-tool semantics (e.g., `f64::NAN.clamp()` returns `NaN`; Git color attrs are case-sensitive except `reset`) before flagging (FP-9).
2. MANDATORY HUNTER SELF-CRITIQUE (RFCScan): before emitting ANY finding, populate `disproof_attempt` with the strongest reason it could be a false positive or intentional; if that refutation holds, DROP the finding!
3. Report ONLY indisputable bugs directly proven from executable code: panics on valid input, UTF-8 byte-index panics, pipe/lock deadlocks, off-by-one/overflow, missing URL/HTML/shell encoding inconsistent with sibling code, broken state relinking, silent data loss.
4. If clean, return {"findings": []}. Return ONLY strict JSON (no markdown fences):
{"findings":[{"file":"rel/path","lines":"L10-L20","symbol":"fn_name","severity":"high|medium","confidence":1-10,"category":"panic|utf8_slice|deadlock|logic|parsing|encoding|edge_case|data_loss","summary":"one-line root cause","trigger":"minimal concrete input","expected_vs_actual":"expected X, actual Y","disproof_attempt":"strongest reason this might be FP/intentional and why it still holds","fix_sketch":"minimal surgical fix"}]}"#;

fn language_hint(lang: &str) -> &'static str {
    match lang {
        "typescript" | "javascript" => {
            "Check runtime null/undefined and Promise behavior. TypeScript overloads and type annotations do not execute."
        }
        "python" => {
            "Check indentation, mutable defaults, exception flow and whether coroutines are awaited."
        }
        "go" => "Check nil interfaces, receiver semantics, error returns and goroutine lifetimes.",
        _ => {
            "Check ownership, UTF-8 byte boundaries and concrete impls before inferring Rust behavior."
        }
    }
}

pub struct SliceStats {
    pub files_indexed: usize,
    pub symbols_indexed: usize,
    pub shards_written: usize,
    pub shards_with_callees: usize,
    pub shards_with_callsites: usize,
}

pub fn generate_shards(
    repo_dir: &Path,
    slug: &str,
    out_jsonl: &Path,
    max_shards: usize,
) -> Result<SliceStats, String> {
    let mut files = Vec::new();
    walk_sources(repo_dir, repo_dir, &mut files);
    // Reuse the same scan for definitions, reverse lookups and overlapping shard windows.
    let references: Vec<_> = files.iter().map(analyze).collect();
    // Unrelated languages can use the same name. JS and TS can import each other.
    let mut indexes: HashMap<&str, LanguageIndex> = HashMap::new();
    for (file, refs) in files.iter().zip(&references) {
        let index = indexes.entry(language_family(file.lang)).or_default();
        add_symbols(file, refs, &mut index.symbols);
    }
    for (file_idx, file) in files.iter().enumerate() {
        let index = indexes.entry(language_family(file.lang)).or_default();
        add_call_sites(
            file_idx,
            &references[file_idx],
            &index.symbols,
            &mut index.sites,
        );
    }
    let recent_fixes = recent_bugfix_commits(repo_dir);

    let mut raw_chunks = Vec::new();
    for (file_idx, file) in files.iter().enumerate() {
        let len = file.lines.len();
        let mut start = 0;
        loop {
            let end = if len > 420 {
                (start + 340).min(len)
            } else {
                len
            };
            raw_chunks.push((file_idx, start, end));
            if end == len {
                break;
            }
            start += 300;
        }
    }

    // Evenly sample if over max_shards
    let selected: Vec<_> = if max_shards > 0 && raw_chunks.len() > max_shards {
        let step = raw_chunks.len() as f64 / max_shards as f64;
        (0..max_shards)
            .map(|i| raw_chunks[(i as f64 * step) as usize])
            .collect()
    } else {
        raw_chunks
    };

    let tag = repo_dir
        .file_name()
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_else(|| "repo".to_string());

    let mut jsonl_lines = Vec::with_capacity(selected.len());
    let mut with_callees = 0;
    let mut with_callsites = 0;

    for (idx, &(file_idx, start, end_line)) in selected.iter().enumerate() {
        let file = &files[file_idx];
        let rel_path = &file.rel_path;
        let lang = file.lang;
        let start_line = start + 1;
        let lines = &file.lines[start..end_line];
        let mut numbered = Vec::with_capacity(lines.len() + 1);
        numbered.push(format!(
            "=== TARGET FILE: {rel_path} (lines {start_line}-{end_line}) ==="
        ));
        for (off, l) in lines.iter().enumerate() {
            numbered.push(format!("{:4}: {}", start_line + off, l));
        }

        let refs = &references[file_idx];
        let index = &indexes[language_family(lang)];
        let callee_blocks = resolve_callees(file, refs, start..end_line, &index.symbols);
        if !callee_blocks.is_empty() {
            with_callees += 1;
        }

        let mut seen = HashSet::new();
        let defined_here: Vec<String> = refs
            .declarations
            .iter()
            .skip(refs.declarations.partition_point(|d| d.line < start))
            .take_while(|d| d.line < end_line)
            .filter(|d| index.sites.contains_key(d.name))
            .filter(|d| lang != "rust" || !IGNORE_COMMON_CALLEES.contains(&d.name))
            .filter(|d| seen.insert(d.name))
            .take(6)
            .map(|d| d.name.to_string())
            .collect();
        let call_sites = find_external_call_sites(
            &defined_here,
            rel_path,
            start_line,
            end_line,
            &files,
            &index.sites,
            4,
        );
        if !call_sites.is_empty() {
            with_callsites += 1;
        }

        let mut prompt = String::new();
        prompt.push_str(SYSTEM_PROMPT_V2);
        prompt.push_str(&format!(
            "\n\nRepository: {slug} ({lang})\n{}\nShard {}/{}\n",
            language_hint(lang),
            idx + 1,
            selected.len()
        ));
        if !recent_fixes.is_empty() {
            prompt.push_str("\n=== RECENT MERGED BUGFIXES IN THIS REPO (SZZ STYLE SIGNAL) ===\n");
            for c in &recent_fixes {
                prompt.push_str(c);
                prompt.push('\n');
            }
        }
        prompt.push('\n');
        prompt.push_str(&numbered.join("\n"));
        if !callee_blocks.is_empty() {
            prompt.push_str("\n\n=== RESOLVED LOCAL CALLEES (CHECK BEFORE CLAIMING BUG) ===\n");
            for b in callee_blocks {
                prompt.push_str(b);
                prompt.push_str("\n---\n");
            }
        }
        if !call_sites.is_empty() {
            prompt.push_str("\n\n=== CALL SITES OF FUNCTIONS DEFINED ABOVE ===\n");
            for s in &call_sites {
                prompt.push_str(s);
                prompt.push_str("\n---\n");
            }
        }

        let task_id = format!("{tag}-{:03}", idx + 1);
        let row = format!(
            "{{\"id\":{},\"prompt\":{}}}",
            json::escape_str(&task_id),
            json::escape_str(&prompt)
        );
        jsonl_lines.push(row);
    }

    if let Some(parent) = out_jsonl.parent() {
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    fs::write(out_jsonl, jsonl_lines.join("\n") + "\n").map_err(|e| e.to_string())?;

    Ok(SliceStats {
        files_indexed: files.len(),
        symbols_indexed: indexes.values().map(|index| index.symbols.len()).sum(),
        shards_written: selected.len(),
        shards_with_callees: with_callees,
        shards_with_callsites: with_callsites,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    // Exercise the raw snippet scanner independently of language-specific comment rules.
    fn extract_called_identifiers(lines: &[String]) -> Vec<(Option<String>, String)> {
        let source = SourceFile {
            rel_path: String::new(),
            lang: "",
            lines: lines.to_vec(),
        };
        analyze(&source)
            .calls
            .iter()
            .map(|c| (c.qualifier.map(str::to_owned), c.name.to_owned()))
            .collect()
    }

    fn repo(tag: &str, sources: &[(&str, &str)]) -> PathBuf {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let thread = std::thread::current().id();
        let root = std::env::temp_dir().join(format!("deepbug-slice-{tag}-{thread:?}-{nonce}"));
        for &(path, source) in sources {
            let path = root.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, source).unwrap();
        }
        root
    }

    fn check_resolution(
        lang: &str,
        definitions: (&str, &str),
        caller: (&str, &str),
        expected: &[(&str, usize)],
    ) {
        let root = repo(lang, &[definitions, caller]);
        let mut files = Vec::new();
        collect_all_sources_pub(&root, &mut files);
        assert_eq!(files.len(), 2, "{lang}");
        let symbols = build_symbol_index(&files);
        let sites = build_callsite_index(&files, &symbols);
        let caller_idx = files.iter().position(|f| f.rel_path == caller.0).unwrap();
        let output = root.join("tasks.jsonl");
        let stats = generate_shards(&root, "org/repo", &output, 0).unwrap();
        assert_eq!(stats.shards_with_callees, 1);
        assert_eq!(stats.shards_with_callsites, 1);
        let prompts: Vec<_> = fs::read_to_string(output)
            .unwrap()
            .lines()
            .map(|line| json::extract_str_field(line, "prompt").unwrap())
            .collect();
        let from_caller = &prompts[caller_idx];
        let from_callee = &prompts[1 - caller_idx];
        assert!(from_callee.contains(&format!("org/repo ({lang})")));
        let injected = from_caller
            .split_once("=== RESOLVED LOCAL CALLEES")
            .unwrap()
            .1;
        for &(name, call_line) in expected {
            let def = symbols[name].iter().find(|d| d.has_body).unwrap();
            assert_eq!(def.rel_path, definitions.0);
            assert_eq!(sites[name], [(caller_idx, call_line - 1)], "{name}");
            assert!(injected.contains(&def.snippet), "{name}");
            assert!(from_callee.contains(&format!(
                "Call site of `{name}` in {}:L{call_line}",
                caller.0
            )));
        }
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn typescript_overloads_and_methods_resolve_from_tsx() {
        check_resolution(
            "typescript",
            (
                "service.mts",
                "export function decodeValue(s: string): string;\nexport function decodeValue(s: string) { return s; }\nexport class Service {\n  public async fetchValue() { return 1; }\n}",
            ),
            (
                "page.tsx",
                "export async function displayPage() {\n  const client = new Service();\n  return decodeValue(await client.fetchValue());\n}",
            ),
            &[("Service", 2), ("decodeValue", 3), ("fetchValue", 3)],
        );
    }

    #[test]
    fn javascript_inline_method_and_async_function_link_across_modules() {
        check_resolution(
            "javascript",
            (
                "service.mjs",
                "export default class Service { static readValue() { return 42; } }\nexport async function fetchValue() { return 1; }",
            ),
            (
                "page.js",
                "async function displayPage() { return Service.readValue() + await fetchValue(); }",
            ),
            &[("readValue", 1), ("fetchValue", 1)],
        );
    }

    #[test]
    fn javascript_object_methods_and_arrow_functions_resolve_from_typescript() {
        check_resolution(
            "javascript",
            (
                "api.js",
                "export const decode = x => x;\nexport const api = { async obtain() { return 7; } };",
            ),
            (
                "client.ts",
                "export const client = async () => decode(await api.obtain());",
            ),
            &[("decode", 1), ("obtain", 1)],
        );
    }

    #[test]
    fn python_classes_and_async_methods_inject_into_short_modules() {
        check_resolution(
            "python",
            (
                "service.py",
                "class Service:\n    async def fetch_value(self):\n        return 42\n\ndef decode_value(s): return s",
            ),
            (
                "page.py",
                "async def display_page():\n    client = Service()\n    return decode_value(await client.fetch_value())",
            ),
            &[("Service", 2), ("decode_value", 3), ("fetch_value", 3)],
        );
    }

    #[test]
    fn go_exported_functions_and_receiver_methods_link_to_inline_calls() {
        check_resolution(
            "go",
            (
                "service.go",
                "package service\nfunc DecodeValue(s int) int { return s }\nfunc (c *Client) FetchValue() int { return 42 }",
            ),
            (
                "page.go",
                "package page\nfunc displayPage(c *service.Client) int { return service.DecodeValue(c.FetchValue()) }",
            ),
            &[("DecodeValue", 2), ("FetchValue", 2)],
        );
    }

    #[test]
    fn unicode_identifiers_and_multibyte_punctuation_are_safe() {
        check_resolution(
            "python",
            (
                "모듈.py",
                "def 읽기(값): return 값\ndef café(값): return 값",
            ),
            (
                "호출.py",
                "def 표시():\n    return 모듈.읽기(\"🍐–한글\") + café (1)",
            ),
            &[("읽기", 2), ("café", 2)],
        );
    }

    #[test]
    fn distinguishes_declarations_from_concrete_bodies() {
        for (lang, source) in [
            (
                "typescript",
                "interface Api { convert(value: string): string; }\nclass Impl { convert(value: string) { return value; } }",
            ),
            (
                "python",
                "def convert(value): ...\ndef convert(value): return value",
            ),
            (
                "go",
                "func convert(value string) string\nfunc convert(value string) string { return value }",
            ),
            (
                "go",
                "type Converter interface { convert(value string) string }\nfunc (c Client) convert(value string) string { return value }",
            ),
        ] {
            let files = [SourceFile {
                rel_path: "example".into(),
                lang,
                lines: source.lines().map(str::to_owned).collect(),
            }];
            let symbols = build_symbol_index(&files);
            let defs = &symbols["convert"];
            assert_eq!(defs.len(), 2, "{lang}");
            assert!(!defs[0].has_body && defs[1].has_body, "{lang}");
            assert!(build_callsite_index(&files, &symbols).is_empty(), "{lang}");
        }
    }

    #[test]
    fn excludes_comments_strings_and_declarations_from_call_sites() {
        for (lang, source) in [
            (
                "typescript",
                "/* function fake() { real(); } */\nclass Worker { real() { return 'real()'; } }\nworker?.real<string>();",
            ),
            (
                "go",
                "// func fake() { real() }\nfunc real() string { return `real()` }\nfunc invoke() { real() }",
            ),
            (
                "python",
                "\"\"\"def fake(): real()\"\"\"\ndef real(): return 'real()' # real()\nreal()",
            ),
            (
                "rust",
                "// fn fake() { real() }\nfn real() -> &'static str { \"real()\" }\nfn invoke() { real::<u8>(); }",
            ),
        ] {
            let files = [SourceFile {
                rel_path: "example".into(),
                lang,
                lines: source.lines().map(str::to_owned).collect(),
            }];
            let symbols = build_symbol_index(&files);
            assert!(!symbols.contains_key("fake"), "{lang}");
            assert_eq!(
                build_callsite_index(&files, &symbols)["real"],
                [(0, 2)],
                "{lang}"
            );
        }
    }

    #[test]
    fn mixed_repos_share_web_symbols_but_isolate_other_languages() {
        let root = repo(
            "mixed",
            &[
                (
                    "client.ts",
                    "export function consume() { return shared(); }",
                ),
                ("helper.js", "export function shared() { return 42; }"),
                (
                    "foreign.go",
                    "package other\nfunc shared() int { return 10 }",
                ),
                ("foreign.py", "def shared(): return 15"),
            ],
        );
        let out = root.join("shards.jsonl");
        let stats = generate_shards(&root, "org/mixed", &out, 0).unwrap();
        assert_eq!(stats.files_indexed, 4);
        assert_eq!(stats.symbols_indexed, 4);
        assert_eq!(stats.shards_with_callsites, 1);
        let data = fs::read_to_string(out).unwrap();
        let client = data
            .lines()
            .find(|l| l.contains("TARGET FILE: client.ts"))
            .unwrap();
        assert!(client.contains("// helper.js:L1"));
        assert!(!client.contains("foreign"));
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn rust_impl_and_out_of_window_calls_survive_slicing_and_sampling() {
        let source = format!(
            "fn caller() {{ crate::helper(); }}\n{}impl<T> Trait for Store<T> {{ fn helper() {{}} }}\n#[cfg(test)]\nmod tests {{ fn hidden() {{}} }}",
            "const _: usize = 1;\n".repeat(420)
        );
        let root = repo("rust", &[("src/lib.rs", &source)]);
        let mut files = Vec::new();
        collect_all_sources_pub(&root, &mut files);
        let symbols = build_symbol_index(&files);
        assert!(symbols.contains_key("Store"));
        assert!(!symbols.contains_key("hidden"));
        let out = root.join("shards.jsonl");
        let stats = generate_shards(&root, "org/rust", &out, 1).unwrap();
        assert_eq!(stats.shards_written, 1);
        let data = fs::read_to_string(&out).unwrap();
        assert!(data.contains("lines 1-340"));
        assert!(data.contains("// src/lib.rs:L422-L422"));
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn skips_nonproduction_files_and_dependency_trees() {
        let root = repo("exclude", &[("app.ts", "export function visible() {}")]);
        for path in [
            "node_modules/pkg/index.js",
            "dist/bundle.mjs",
            "build/main.ts",
            "__pycache__/cache.py",
            ".venv/pkg.py",
            "vendor/helper.go",
            "nested/tests/case.tsx",
            "fixtures/sample.mts",
            "generated/lib.ts",
            "src/main_test.go",
            "src/test_foo.py",
            "src/foo_test.py",
            "src/foo.test.tsx",
            "foo.spec.js",
            "types.d.mts",
            "ignore.txt",
        ] {
            let path = root.join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "ignored()\n".repeat(20)).unwrap();
        }
        let mut files = Vec::new();
        collect_all_sources_pub(&root, &mut files);
        assert_eq!(files.len(), 1, "{files:?}");
        assert_eq!(files[0].rel_path, "app.ts");
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn resolves_local_callee_and_call_site() {
        let files = vec![
            SourceFile {
                rel_path: "src/fs_util.rs".into(),
                lang: "rust",
                lines: vec![
                    "pub fn write_safe(p: &str) {".into(),
                    "    create_parent_dirs(p);".into(),
                    "}".into(),
                ],
            },
            SourceFile {
                rel_path: "src/render.rs".into(),
                lang: "rust",
                lines: vec![
                    "pub fn render_404(data: &mut Map) {".into(),
                    "    write_safe(\"404.html\");".into(),
                    "}".into(),
                    "pub fn build(data: &mut Map) {".into(),
                    "    let _c = data.clone();".into(),
                    "    render_404(data);".into(),
                    "}".into(),
                ],
            },
        ];
        let idx = build_symbol_index(&files);
        assert!(idx.contains_key("write_safe"));
        let cs_idx = build_callsite_index(&files, &idx);
        let sites = find_external_call_sites(
            &["render_404".into()],
            "src/render.rs",
            1,
            3,
            &files,
            &cs_idx,
            4,
        );
        assert_eq!(sites.len(), 1);
        assert!(sites[0].contains("data.clone()"));
    }

    #[test]
    fn prioritizes_concrete_impl_body_over_trait_signature() {
        let files = vec![
            SourceFile {
                rel_path: "src/trait_def.rs".into(),
                lang: "rust",
                lines: vec![
                    "pub trait Visit {".into(),
                    "    fn push_back_tracked(&mut self, name: &str);".into(),
                    "}".into(),
                ],
            },
            SourceFile {
                rel_path: "src/recorder.rs".into(),
                lang: "rust",
                lines: vec![
                    "impl Visit for Recorder {".into(),
                    "    fn push_back_tracked(&mut self, name: &str) {".into(),
                    "        self.push_element(name);".into(),
                    "    }".into(),
                    "}".into(),
                ],
            },
        ];
        let idx = build_symbol_index(&files);
        let defs = idx.get("push_back_tracked").unwrap();
        assert_eq!(defs.len(), 2);
        let trait_sig = defs
            .iter()
            .find(|d| d.rel_path == "src/trait_def.rs")
            .unwrap();
        let impl_body = defs
            .iter()
            .find(|d| d.rel_path == "src/recorder.rs")
            .unwrap();
        assert!(!trait_sig.has_body);
        assert!(impl_body.has_body);
    }

    #[test]
    fn handles_multibyte_utf8_preceding_call_without_panicking() {
        let lines = vec![String::from("// range –foo(bar) and 한글helper(1)")];
        let ids = extract_called_identifiers(&lines);
        assert!(ids.iter().any(|(_, n)| n == "foo"));
        assert!(ids.iter().any(|(_, n)| n == "helper"));
    }

    #[test]
    fn skips_demo_sandbox_and_test_graph_directories() {
        let root = std::env::temp_dir().join(format!("deepbug-demo-skip-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join("src/api")).unwrap();
        fs::write(
            root.join("src/api/router.ts"),
            "export function route() { return 1; }\n",
        )
        .unwrap();
        for skipped in [
            "sandbox/server.js",
            "rayon-demo/src/life/mod.rs",
            "my_examples/basic.ts",
            "crates/core/src/utils/test_graphs/directed.rs",
            "src/__testUtils__/spyOn.ts",
        ] {
            let path = root.join(skipped);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "fn dummy() {}\n".repeat(20)).unwrap();
        }
        let mut files = Vec::new();
        collect_all_sources_pub(&root, &mut files);
        assert_eq!(files.len(), 1, "{files:?}");
        assert_eq!(files[0].rel_path, "src/api/router.ts");
        fs::remove_dir_all(root).unwrap();
    }
}
