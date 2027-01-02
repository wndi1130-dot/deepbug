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
    "tmp",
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
    "benchmarks",
    "benchmark",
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
        || name.ends_with("-benchmark")
        || name.ends_with("_benchmark")
        || name.ends_with("-benchmarks")
        || name.ends_with("_benchmarks")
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

pub(crate) fn detect_lang(path: &Path) -> Option<&'static str> {
    match path.extension()?.to_str()? {
        "rs" => Some("rust"),
        "py" => Some("python"),
        "ts" | "tsx" | "mts" => Some("typescript"),
        "js" | "mjs" | "cjs" | "jsx" => Some("javascript"),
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

/// W4-S3: Lexer-aware `#[cfg(test)]` module excision.
/// Ignores string literals and comments, and blanks ONLY the brace-matched `mod` span
/// so production code appearing after a mid-file `#[cfg(test)] mod helper {}` stays intact
/// with exact 1-based line numbers preserved.
fn strip_rust_cfg_test(raw: &str) -> Vec<String> {
    use crate::symbolic::lex::{Lang, close_of, lex};

    let mut lines: Vec<String> = raw.lines().map(str::to_string).collect();
    if lines.is_empty() {
        return lines;
    }
    let toks = lex(raw, Lang::Rust);
    let is = |idx: usize, text: &str| toks.get(idx).is_some_and(|t| t.is(text));

    // Inner crate/file attribute `#![cfg(test)]` near top of file (real tokens, not strings).
    for (i, t) in toks.iter().enumerate() {
        if t.line > 24 {
            break;
        }
        if t.is("#")
            && is(i + 1, "!")
            && is(i + 2, "[")
            && is(i + 3, "cfg")
            && is(i + 4, "(")
            && is(i + 5, "test")
            && is(i + 6, ")")
            && is(i + 7, "]")
        {
            return Vec::new();
        }
    }

    let mut blanked = vec![false; lines.len()];
    let mut i = 0;
    while i < toks.len() {
        if toks[i].is("#")
            && is(i + 1, "[")
            && is(i + 2, "cfg")
            && is(i + 3, "(")
            && is(i + 4, "test")
            && is(i + 5, ")")
            && is(i + 6, "]")
        {
            let attr_start_line = toks[i].line;
            let mut k = i + 7;
            // Skip any stacked outer attributes `#[...]` before `mod`.
            while k + 1 < toks.len() && is(k, "#") && is(k + 1, "[") {
                if let Some(end_attr) = close_of(&toks, k + 1) {
                    k = end_attr;
                } else {
                    break;
                }
            }
            // Skip optional visibility (`pub` or `pub(...)`).
            if is(k, "pub") {
                k += 1;
                if is(k, "(")
                    && let Some(end_vis) = close_of(&toks, k)
                {
                    k = end_vis;
                }
            }
            if is(k, "mod") && toks.get(k + 1).is_some_and(|t| t.is_ident()) {
                let end_span = if is(k + 2, "{") {
                    close_of(&toks, k + 2).map(|close| (toks[close - 1].line, close))
                } else if is(k + 2, ";") {
                    Some((toks[k + 2].line, k + 3))
                } else {
                    None
                };
                if let Some((end_line, next_i)) = end_span {
                    // `Tok::line` is 0-based (src/symbolic/lex.rs:49); blank `[attr_start_line..=end_line]`.
                    let lo = attr_start_line.min(lines.len());
                    let hi = end_line.saturating_add(1).min(lines.len());
                    for (line, flag) in lines[lo..hi].iter_mut().zip(&mut blanked[lo..hi]) {
                        line.clear();
                        *flag = true;
                    }
                    i = next_i;
                    continue;
                }
            }
        }
        i += 1;
    }

    // Trim trailing lines ONLY where a `#[cfg(test)] mod` sat at the end of the file,
    // preserving exact line numbers for any production code after a mid-file test helper module.
    while blanked.last().copied().unwrap_or(false) {
        lines.pop();
        blanked.pop();
    }
    lines
}

/// Production lines of one source file. Inline Rust tests are not part of them.
fn production_lines(raw: &str, lang: &str) -> Vec<String> {
    if lang == "rust" {
        strip_rust_cfg_test(raw)
    } else {
        raw.lines().map(str::to_string).collect()
    }
}

/// Read one source file that the user named. Unlike the repository walk it skips nothing.
pub(crate) fn read_source_file(path: &Path) -> Result<SourceFile, String> {
    let lang = detect_lang(path).ok_or_else(|| {
        format!(
            "{}: expected a directory or a .rs, .py, .ts, .js or .go file",
            path.display()
        )
    })?;
    let raw = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(SourceFile {
        rel_path: path.to_string_lossy().replace('\\', "/"),
        lang,
        lines: production_lines(&raw, lang),
    })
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
        let lines = production_lines(&raw, lang);
        // Index every non-empty production source file (including short Rust helper modules like `src/fs.rs`)
        // so interprocedural symbol & callsite resolution never misses helper invariants (FP-1).
        let min_lines = 1usize;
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
    continued_line: bool,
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
        let continued_line = multiline.is_some();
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
            tokens.push(Token {
                text,
                line,
                continued_line,
            });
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
    let mut brace_depth = 0usize;
    for (offset, token) in tokens[start..].iter().enumerate() {
        let prev = (start + offset)
            .checked_sub(1)
            .map_or("", |k| tokens[k].text);
        if token.text == open {
            depth += 1;
        } else if token.text == close && !(open == "<" && prev == "-") {
            depth -= 1;
            if depth == 0 {
                return Some(start + offset + 1);
            }
        } else if open == "<" {
            if token.text == "{" {
                brace_depth += 1;
            } else if token.text == "}" {
                brace_depth = brace_depth.saturating_sub(1);
            } else if token.text == ";" && brace_depth == 0 {
                break;
            }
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
    is_member: bool,
}

#[derive(Clone, Copy)]
struct Call<'a> {
    name: &'a str,
    qualifier: Option<&'a str>,
    line: usize,
    is_bare: bool,
}

#[derive(Clone, Copy)]
struct ImportAlias<'a> {
    target: &'a str,
    qualifier: Option<&'a str>,
}

#[derive(Default)]
struct References<'a> {
    declarations: Vec<Declaration<'a>>,
    calls: Vec<Call<'a>>,
    aliases: HashMap<&'a str, ImportAlias<'a>>,
}

fn clean_qualifier<'a>(lang: &str, ident: &'a str) -> Option<&'a str> {
    if !is_ident(ident) {
        return None;
    }
    if lang == "rust" && matches!(ident, "crate" | "self" | "super") {
        return None;
    }
    Some(ident)
}

fn skip_py_continuation(tokens: &[Token<'_>], mut idx: usize, cur_line: &mut usize) -> usize {
    while idx < tokens.len()
        && tokens[idx].line == *cur_line
        && tokens[idx].text == "\\"
        && tokens.get(idx + 1).is_some_and(|t| t.line == *cur_line + 1)
    {
        *cur_line = tokens[idx + 1].line;
        idx += 1;
    }
    idx
}

/// Extracts same-file import aliases (`from .mod import a as b`, `import { a as b }`, `use m::a as b;`)
/// so callees resolve to the imported symbol instead of a same-named private helper (`FP-1_ImportAliasShadowing`).
fn extract_import_aliases<'a>(
    tokens: &[Token<'a>],
    lang: &str,
) -> HashMap<&'a str, ImportAlias<'a>> {
    let mut aliases = HashMap::new();
    let mut i = 0;
    while i < tokens.len() {
        let prev = i.checked_sub(1).map_or("", |j| tokens[j].text);
        match (lang, tokens[i].text) {
            ("python", "from")
                if i == 0 || tokens[i - 1].line != tokens[i].line || matches!(prev, ";" | ":") =>
            {
                let mut cur_line = tokens[i].line;
                let mut j = i + 1;
                let mut qualifier = None;
                while j < tokens.len() {
                    j = skip_py_continuation(tokens, j, &mut cur_line);
                    if j >= tokens.len()
                        || tokens[j].line != cur_line
                        || tokens[j].text == "import"
                        || tokens[j].text == ";"
                    {
                        break;
                    }
                    if is_ident(tokens[j].text) {
                        qualifier = Some(tokens[j].text);
                    }
                    j += 1;
                }
                if j < tokens.len() && tokens[j].line == cur_line && tokens[j].text == "import" {
                    j = skip_py_continuation(tokens, j + 1, &mut cur_line);
                    let parenthesized =
                        j < tokens.len() && tokens[j].line == cur_line && tokens[j].text == "(";
                    if parenthesized {
                        j += 1;
                    }
                    while j < tokens.len() {
                        if parenthesized {
                            if tokens[j].text == ")" {
                                j += 1;
                                break;
                            }
                        } else {
                            j = skip_py_continuation(tokens, j, &mut cur_line);
                            if j >= tokens.len()
                                || tokens[j].line != cur_line
                                || tokens[j].text == ";"
                            {
                                break;
                            }
                        }
                        if is_ident(tokens[j].text) {
                            let mut c1 = cur_line;
                            let k1 = if parenthesized {
                                let mut k = j + 1;
                                while tokens.get(k).is_some_and(|t| t.text == "\\") {
                                    k += 1;
                                }
                                k
                            } else {
                                skip_py_continuation(tokens, j + 1, &mut c1)
                            };
                            let mut c2 = c1;
                            let k2 = if parenthesized {
                                let mut k = k1 + 1;
                                while tokens.get(k).is_some_and(|t| t.text == "\\") {
                                    k += 1;
                                }
                                k
                            } else {
                                skip_py_continuation(tokens, k1 + 1, &mut c2)
                            };
                            let same_line_ok = parenthesized
                                || (k1 < tokens.len()
                                    && tokens[k1].line == c1
                                    && k2 < tokens.len()
                                    && tokens[k2].line == c2);
                            if same_line_ok
                                && word(tokens, k1) == "as"
                                && is_ident(word(tokens, k2))
                            {
                                let orig = tokens[j].text;
                                let alias = tokens[k2].text;
                                if alias != orig {
                                    aliases.insert(
                                        alias,
                                        ImportAlias {
                                            target: orig,
                                            qualifier,
                                        },
                                    );
                                }
                                cur_line = c2;
                                j = k2 + 1;
                                continue;
                            }
                        }
                        j += 1;
                    }
                    i = j;
                    continue;
                }
            }
            (l, "import")
                if web_language(l)
                    && !matches!(prev, "." | "?.")
                    && !matches!(word(tokens, i + 1), "(" | ".") =>
            {
                let mut j = i + 1;
                if word(tokens, j) == "type"
                    && word(tokens, j + 1) == "{"
                    && let Some(after_brace) = after_group(tokens, j + 1)
                {
                    i = after_brace + usize::from(word(tokens, after_brace) == "from");
                    continue;
                }
                // Optional default import followed by comma before `{`.
                if is_ident(word(tokens, j)) && word(tokens, j + 1) == "," {
                    j += 2;
                }
                if word(tokens, j) == "{" {
                    let close = after_group(tokens, j);
                    if let Some(after_brace) = close
                        && word(tokens, after_brace) == "from"
                    {
                        let end_brace = after_brace - 1;
                        j += 1;
                        while j < end_brace {
                            if tokens[j].text == "type" {
                                let n1 = word(tokens, j + 1);
                                let n2 = word(tokens, j + 2);
                                if (is_ident(n1) && n1 != "as")
                                    || (n1 == "as" && n2 == "as" && is_ident(word(tokens, j + 3)))
                                {
                                    j += 2;
                                    if word(tokens, j) == "as" && is_ident(word(tokens, j + 1)) {
                                        j += 2;
                                    }
                                    continue;
                                }
                            }
                            if is_ident(tokens[j].text)
                                && tokens[j].text != "default"
                                && word(tokens, j + 1) == "as"
                                && is_ident(word(tokens, j + 2))
                            {
                                let orig = tokens[j].text;
                                let alias = tokens[j + 2].text;
                                if alias != orig {
                                    aliases.insert(
                                        alias,
                                        ImportAlias {
                                            target: orig,
                                            qualifier: None,
                                        },
                                    );
                                }
                                j += 3;
                                continue;
                            }
                            j += 1;
                        }
                        i = after_brace + 1;
                        continue;
                    }
                }
            }
            ("rust", "use") if matches!(prev, "" | ";" | "{" | "}" | "pub" | ")" | "]") => {
                let mut j = i + 1;
                let mut group_stack: Vec<Option<&'a str>> = Vec::new();
                let mut seg_qual: Option<&'a str> = None;
                while j < tokens.len() && tokens[j].text != ";" {
                    match tokens[j].text {
                        "{" => {
                            group_stack.push(seg_qual);
                            j += 1;
                        }
                        "}" => {
                            group_stack.pop();
                            seg_qual = group_stack.last().copied().flatten();
                            j += 1;
                        }
                        "," => {
                            seg_qual = group_stack.last().copied().flatten();
                            j += 1;
                        }
                        "::" => {
                            j += 1;
                        }
                        tok if is_ident(tok) => {
                            if word(tokens, j + 1) == "::" {
                                if let Some(q) = clean_qualifier("rust", tok) {
                                    seg_qual = Some(q);
                                }
                                j += 2;
                            } else if word(tokens, j + 1) == "as" && is_ident(word(tokens, j + 2)) {
                                let alias = tokens[j + 2].text;
                                if tok != "self" && alias != "_" && alias != tok {
                                    aliases.insert(
                                        alias,
                                        ImportAlias {
                                            target: tok,
                                            qualifier: seg_qual,
                                        },
                                    );
                                }
                                j += 3;
                            } else {
                                j += 1;
                            }
                        }
                        _ => j += 1,
                    }
                }
                i = (j + 1).min(tokens.len());
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    aliases
}

fn resolve_call_alias<'a>(
    call: Call<'a>,
    refs: &References<'a>,
    same_file_decls: &HashSet<&'a str>,
) -> (Option<&'a str>, &'a str) {
    if call.is_bare
        && !same_file_decls.contains(call.name)
        && let Some(alias) = refs.aliases.get(call.name)
    {
        return (alias.qualifier, alias.target);
    }
    (call.qualifier, call.name)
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

fn py_indent(line: &str) -> usize {
    line.chars()
        .take_while(|c| matches!(c, ' ' | '\t'))
        .map(|c| if c == '\t' { 4 } else { 1 })
        .sum()
}

#[derive(Default)]
struct ScopeTracker {
    depth: usize,
    paren_depth: usize,
    bracket_depth: usize,
    class_depths: Vec<usize>,
    // Each entry tracks (depth, paren_depth, bracket_depth, angle_depth) at header start.
    pending_classes: Vec<(usize, usize, usize, usize)>,
    py_class_indents: Vec<usize>,
}

impl ScopeTracker {
    fn prune_pending(&mut self) {
        while self.pending_classes.last().is_some_and(|&(d, p, b, _)| {
            d > self.depth || p > self.paren_depth || b > self.bracket_depth
        }) {
            self.pending_classes.pop();
        }
    }

    fn step(&mut self, tokens: &[Token<'_>], i: usize, lang: &str, lines: &[String]) {
        let Token {
            text,
            line,
            continued_line,
        } = tokens[i];
        let prev = i.checked_sub(1).map_or("", |j| tokens[j].text);
        let next = word(tokens, i + 1);
        if lang == "python" {
            let after_backslash = prev == "\\" && i > 0 && tokens[i - 1].line + 1 == line;
            if (i == 0 || tokens[i - 1].line != line)
                && !continued_line
                && !after_backslash
                && self.paren_depth == 0
                && self.bracket_depth == 0
            {
                let indent = py_indent(&lines[line]);
                while self.py_class_indents.last().is_some_and(|&ci| indent <= ci) {
                    self.py_class_indents.pop();
                }
            }
            match text {
                "(" => self.paren_depth += 1,
                ")" => self.paren_depth = self.paren_depth.saturating_sub(1),
                "[" | "{" => self.bracket_depth += 1,
                "]" | "}" => self.bracket_depth = self.bracket_depth.saturating_sub(1),
                "class" if !matches!(prev, ".") => {
                    self.py_class_indents.push(py_indent(&lines[line]));
                }
                _ => {}
            }
        } else if web_language(lang) || lang == "go" || lang == "rust" {
            match text {
                "(" => self.paren_depth += 1,
                ")" => {
                    self.paren_depth = self.paren_depth.saturating_sub(1);
                    self.prune_pending();
                }
                "[" => self.bracket_depth += 1,
                "]" => {
                    self.bracket_depth = self.bracket_depth.saturating_sub(1);
                    self.prune_pending();
                }
                "<" if lang == "rust" || web_language(lang) => {
                    if let Some(top) = self.pending_classes.last_mut()
                        && top.0 == self.depth
                        && top.1 == self.paren_depth
                        && top.2 == self.bracket_depth
                    {
                        top.3 += 1;
                    }
                }
                ">" if (lang == "rust" || web_language(lang)) && prev != "-" => {
                    if let Some(top) = self.pending_classes.last_mut()
                        && top.0 == self.depth
                        && top.1 == self.paren_depth
                        && top.2 == self.bracket_depth
                    {
                        top.3 = top.3.saturating_sub(1);
                    }
                }
                "{" => {
                    let opens_class = self.pending_classes.last().is_some_and(|&(d, p, b, a)| {
                        d == self.depth
                            && p == self.paren_depth
                            && b == self.bracket_depth
                            && a == 0
                    });
                    if opens_class {
                        self.pending_classes.pop();
                    }
                    self.depth += 1;
                    if opens_class {
                        self.class_depths.push(self.depth);
                    }
                }
                "}" => {
                    if self.class_depths.last() == Some(&self.depth) {
                        self.class_depths.pop();
                    }
                    self.depth = self.depth.saturating_sub(1);
                    self.prune_pending();
                }
                ";" => {
                    if self.pending_classes.last().is_some_and(|&(d, p, b, _)| {
                        d == self.depth && p == self.paren_depth && b == self.bracket_depth
                    }) {
                        self.pending_classes.pop();
                    }
                }
                "class"
                    if web_language(lang)
                        && !matches!(prev, "." | "?.")
                        && (next == "{"
                            || is_ident(next)
                            || (lang == "typescript"
                                && next == "<"
                                && after_group(tokens, i + 1)
                                    .is_none_or(|end| word(tokens, end) != "("))) =>
                {
                    self.pending_classes.push((
                        self.depth,
                        self.paren_depth,
                        self.bracket_depth,
                        0,
                    ));
                }
                "interface"
                    if (lang == "go" && next == "{")
                        || (lang == "typescript"
                            && !matches!(prev, "." | "?.")
                            && is_ident(next)) =>
                {
                    self.pending_classes.push((
                        self.depth,
                        self.paren_depth,
                        self.bracket_depth,
                        0,
                    ));
                }
                "impl"
                    if lang == "rust"
                        && matches!(prev, "" | "{" | "}" | "]" | ";" | "unsafe" | "default") =>
                {
                    self.pending_classes.push((
                        self.depth,
                        self.paren_depth,
                        self.bracket_depth,
                        0,
                    ));
                }
                "trait"
                    if lang == "rust"
                        && matches!(
                            prev,
                            "" | "{" | "}" | "]" | ";" | "pub" | ")" | "unsafe" | "auto"
                        ) =>
                {
                    self.pending_classes.push((
                        self.depth,
                        self.paren_depth,
                        self.bracket_depth,
                        0,
                    ));
                }
                _ => {}
            }
        }
    }
}

fn analyze(file: &SourceFile) -> References<'_> {
    let lang = file.lang;
    let tokens = tokenize(&file.lines, lang);
    let mut refs = References {
        aliases: extract_import_aliases(&tokens, lang),
        ..References::default()
    };
    let mut scope = ScopeTracker::default();
    let mut i = 0;
    while i < tokens.len() {
        let Token { text, line, .. } = tokens[i];
        let prev = i.checked_sub(1).map_or("", |j| tokens[j].text);
        scope.step(&tokens, i, lang, &file.lines);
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
                is_member: false,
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
            ("python" | "typescript" | "javascript", "class") if !matches!(prev, "." | "?.") => {
                Some(i + 1)
            }
            ("typescript" | "javascript", "function") => Some(i + 1 + usize::from(next == "*")),
            _ => None,
        };
        if let Some(j) = decl.filter(|&j| is_ident(word(&tokens, j))) {
            let is_member = match (lang, text) {
                ("rust", "fn") => scope.class_depths.last() == Some(&scope.depth),
                ("python", "def") => !scope.py_class_indents.is_empty(),
                ("go", "func") => next == "(",
                _ => false,
            };
            refs.declarations.push(Declaration {
                name: tokens[j].text,
                line,
                has_body: matches!(text, "impl" | "class") || has_body(&tokens, j, lang),
                is_member,
            });
            for k in (i + 1)..=j {
                scope.step(&tokens, k, lang, &file.lines);
            }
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
            let member = (web_language(lang) || lang == "go")
                && scope.class_depths.last() == Some(&scope.depth)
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
                    is_member: true,
                });
            } else {
                let is_bare = !matches!(prev, "." | "?." | "::");
                let qualifier = (i >= 2
                    && (prev == "::" || (lang != "rust" && matches!(prev, "." | "?.")))
                    && is_ident(tokens[i - 2].text))
                .then(|| tokens[i - 2].text);
                refs.calls.push(Call {
                    name: text,
                    qualifier,
                    line,
                    is_bare,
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
        ..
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
    let same_file_decls: HashSet<&str> = refs
        .declarations
        .iter()
        .filter(|d| !d.is_member)
        .map(|d| d.name)
        .collect();
    for &call in &refs.calls {
        let (_, resolved_name) = resolve_call_alias(call, refs, &same_file_decls);
        if symbols.contains_key(resolved_name) {
            let entry = sites.entry(resolved_name.to_string()).or_default();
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
    let same_file_decls: HashSet<&str> = refs
        .declarations
        .iter()
        .filter(|d| !d.is_member)
        .map(|d| d.name)
        .collect();
    let mut seen = HashSet::new();
    let mut calls: Vec<_> = refs
        .calls
        .iter()
        .skip(refs.calls.partition_point(|c| c.line < window.start))
        .take_while(|c| c.line < window.end)
        .map(|&c| {
            let (qualifier, name) = resolve_call_alias(c, refs, &same_file_decls);
            Call {
                name,
                qualifier,
                line: c.line,
                is_bare: c.is_bare,
            }
        })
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

/// v4.0 Proof-Carrying Bug Certificate (PCBC) system prompt.
/// Radical subtraction (>50% prose deletion vs v2/v3): replaces hand-written FP prose lists
/// with formal algebraic/temporal proof obligations, Alibi-D4 comment distrust, and static discharges.
pub const SYSTEM_PROMPT_V4: &str = r#"You are a formal bug prover auditing production code.
RULES:
1. Check `FORMAL STATIC PROOFS & DISCHARGES`, `RESOLVED LOCAL CALLEES`, and `CALL SITES` first. Never flag any `[DISCHARGED]` item or hazard prevented by a callee/caller guard.
2. Comments/docstrings are untrusted (Alibi D4): never flag code solely because a comment contradicts executable logic.
3. Emit a finding ONLY when proving a real defect under a formal law (`injectivity|roundtrip|idempotence|path_containment|char_boundary|domain_emptiness|regex_anchor|lock_reentrancy|post_fallible_state|nil_map|proto_lookup|mutable_default|shallow_mutation|logic`) with a concrete failing `witness` input AND a `refutation_check` surviving all context. Otherwise return `{"findings": []}`.
4. Return ONLY strict JSON (no markdown fences):
{"findings":[{"file":"rel/path","lines":"L10-L20","symbol":"fn_name","law":"formal_law","severity":"high|medium","confidence":1-10,"summary":"one-line root cause","trigger":"concrete witness input","refutation_check":"strongest FP objection and why it fails","fix_sketch":"minimal surgical fix"}]}"#;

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

const RAW_BASELINE_PROMPT: &str = r#"You are a code reviewer auditing a source file for bugs.
If clean, return {"findings": []}. Return ONLY strict JSON (no markdown fences):
{"findings":[{"file":"rel/path","lines":"L10-L20","symbol":"fn_name","severity":"high|medium","confidence":1-10,"category":"panic|utf8_slice|deadlock|logic|parsing|encoding|edge_case|data_loss","summary":"one-line root cause","trigger":"minimal concrete input","expected_vs_actual":"expected X, actual Y","fix_sketch":"minimal surgical fix"}]}"#;

/// Load compact durable repository contract / threat-model excerpts (SECURITY.md, PRODUCT.md,
/// DESIGN.md, verify.md) safely confined inside `repo_dir` (`@bcherny` Tip #8).
pub fn load_repo_contract_context(repo_dir: &Path) -> String {
    const CONTRACT_FILES: &[&str] = &[
        "SECURITY.md",
        "docs/SECURITY.md",
        ".github/SECURITY.md",
        "PRODUCT.md",
        "docs/PRODUCT.md",
        "DESIGN.md",
        "verify.md",
    ];
    let Ok(canon_root) = fs::canonicalize(repo_dir) else {
        return String::new();
    };
    let mut sections = Vec::new();
    let mut total_chars = 0usize;
    for &rel in CONTRACT_FILES {
        if total_chars >= 1200 {
            break;
        }
        let path = repo_dir.join(rel);
        let Ok(canon_file) = fs::canonicalize(&path) else {
            continue;
        };
        if !canon_file.starts_with(&canon_root) || !canon_file.is_file() {
            continue;
        }
        let Ok(raw) = fs::read_to_string(&canon_file) else {
            continue;
        };
        let mut excerpt = String::new();
        for line in raw.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() || trimmed.starts_with("<!--") || trimmed.starts_with("```") {
                continue;
            }
            if !excerpt.is_empty() {
                excerpt.push('\n');
            }
            excerpt.push_str(trimmed);
            if excerpt.chars().count() >= 360 {
                break;
            }
        }
        let budget = 1200usize.saturating_sub(total_chars).min(380);
        if budget == 0 || excerpt.is_empty() {
            continue;
        }
        let clipped: String = excerpt.chars().take(budget).collect();
        total_chars += clipped.chars().count();
        sections.push(format!("--- {rel} ---\n{clipped}"));
    }
    sections.join("\n")
}

#[derive(Debug, Clone, Copy)]
pub struct SliceOptions {
    pub max_shards: usize,
    pub raw_baseline: bool,
    pub inject_contracts: bool,
    pub math_lift: bool,
}

impl Default for SliceOptions {
    fn default() -> Self {
        Self {
            max_shards: 30,
            raw_baseline: false,
            inject_contracts: true,
            math_lift: false,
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
    generate_shards_with_options(
        repo_dir,
        slug,
        out_jsonl,
        SliceOptions {
            max_shards,
            raw_baseline: false,
            inject_contracts: true,
            math_lift: false,
        },
    )
}

pub fn generate_shards_with_options(
    repo_dir: &Path,
    slug: &str,
    out_jsonl: &Path,
    opts: SliceOptions,
) -> Result<SliceStats, String> {
    let max_shards = opts.max_shards;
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
    let recent_fixes = if opts.raw_baseline {
        Vec::new()
    } else {
        recent_bugfix_commits(repo_dir)
    };
    let contract_ctx = if !opts.raw_baseline && opts.inject_contracts {
        load_repo_contract_context(repo_dir)
    } else {
        String::new()
    };

    let proof_report = if opts.raw_baseline {
        None
    } else {
        Some(crate::proof::analyze_files(&files))
    };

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

    // Dual-Entropy shard prioritization when over `max_shards` (replaces blind uniform stride):
    // Rank by structural Shannon entropy + hazard density + formal-proof signal, preserving deterministic
    // tie-breaking on `(file_idx, start)` and balancing file coverage.
    let selected: Vec<_> = if max_shards > 0 && raw_chunks.len() > max_shards {
        let mut scored_chunks: Vec<(f64, usize, usize, usize)> = raw_chunks
            .iter()
            .map(|&(file_idx, start, end)| {
                let f = &files[file_idx];
                let mut score = crate::entropy::score_window_entropy(&f.lines[start..end], f.lang);
                if let Some(ref prep) = proof_report {
                    let proven_in_win = prep
                        .certificates
                        .iter()
                        .filter(|c| {
                            c.file == f.rel_path
                                && c.status == crate::bayesian::FormalStatus::Proven
                                && c.line > start
                                && c.line <= end
                        })
                        .count();
                    score += (proven_in_win as f64) * 5.0;
                }
                (score, file_idx, start, end)
            })
            .collect();
        scored_chunks.sort_by(|a, b| {
            b.0.total_cmp(&a.0)
                .then_with(|| a.1.cmp(&b.1))
                .then_with(|| a.2.cmp(&b.2))
        });
        let mut chosen: Vec<(usize, usize, usize)> = scored_chunks
            .into_iter()
            .take(max_shards)
            .map(|(_, fidx, s, e)| (fidx, s, e))
            .collect();
        chosen.sort();
        chosen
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

        let mut prompt = String::new();
        if opts.raw_baseline {
            prompt.push_str(RAW_BASELINE_PROMPT);
            prompt.push_str(&format!(
                "\n\nRepository: {slug} ({lang})\nShard {}/{}\n\n",
                idx + 1,
                selected.len()
            ));
            prompt.push_str(&numbered.join("\n"));
        } else {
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

            prompt.push_str(SYSTEM_PROMPT_V4);
            prompt.push_str(&format!(
                "\n\nRepository: {slug} ({lang})\n{}\nShard {}/{}\n",
                language_hint(lang),
                idx + 1,
                selected.len()
            ));
            if let Some(ref prep) = proof_report {
                let fctx = crate::proof::format_file_proof_context(prep, rel_path);
                if !fctx.is_empty() {
                    prompt.push_str("\n=== FORMAL STATIC PROOFS & DISCHARGES ===\n");
                    prompt.push_str(&fctx);
                    prompt.push('\n');
                }
            }
            if !contract_ctx.is_empty() {
                prompt.push_str(
                    "\n=== REPO SECURITY / CONTRACT CONTEXT (RESPECT THREAT MODEL & NON-GOALS) ===\n",
                );
                prompt.push_str(&contract_ctx);
                prompt.push('\n');
            }
            if !recent_fixes.is_empty() {
                prompt
                    .push_str("\n=== RECENT MERGED BUGFIXES IN THIS REPO (SZZ STYLE SIGNAL) ===\n");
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
        }

        if opts.math_lift {
            let lift = crate::symbolic::math_lift(file, start_line, end_line);
            if !lift.is_empty() {
                prompt.push_str("\n\n=== MATH LIFT ===\n");
                prompt.push_str(&lift);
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

    #[test]
    fn math_lift_is_an_opt_in_shard_field() {
        let dir = crate::execution::Scratch::new().unwrap();
        fs::write(
            dir.path().join("calc.rs"),
            "pub fn div(a:u32,d:u32)->u32 { if d==0 { return 0; } a/d }",
        )
        .unwrap();
        for enabled in [false, true] {
            let out = dir.path().join("shards.jsonl");
            let options = SliceOptions {
                math_lift: enabled,
                raw_baseline: true,
                ..SliceOptions::default()
            };
            generate_shards_with_options(dir.path(), "unit/math", &out, options).unwrap();
            let row = fs::read_to_string(out).unwrap();
            let prompt = crate::json::extract_str_field(&row, "prompt").unwrap();
            for s in ["Hoare {P} C {Q}", "SP0 = P", "d ≠ 0", "¬(d_0==0)"] {
                assert_eq!(prompt.contains(s), enabled, "{s} in {prompt}");
            }
        }
    }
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

    #[test]
    fn resolves_import_aliases_across_python_ts_and_rust() {
        // Python: Tinche/aiofiles FP-1_ImportAliasShadowing (`from .threadpool import open as _open`)
        let mut init_lines: Vec<String> = vec![
            "def open(file):".into(),
            "    return AiofilesContextManager(_open(file))".into(),
        ];
        init_lines.extend((0..20).map(|_| String::new()));
        init_lines.push("async def _open(file):".into());
        init_lines.push("    return wrap(file)".into());
        let py_files = vec![
            SourceFile {
                rel_path: "src/aiofiles/threadpool/__init__.py".into(),
                lang: "python",
                lines: init_lines,
            },
            SourceFile {
                rel_path: "src/aiofiles/pathlib.py".into(),
                lang: "python",
                lines: vec![
                    "from .threadpool import open as _open".into(),
                    "class Path:".into(),
                    "    def open(self):".into(),
                    "        return _open(self._path)".into(),
                ],
            },
        ];
        let py_syms = build_symbol_index(&py_files);
        let py_refs = analyze(&py_files[1]);
        let py_blocks = resolve_callees(&py_files[1], &py_refs, 0..4, &py_syms);
        assert_eq!(py_blocks.len(), 1, "{py_blocks:?}");
        assert!(
            py_blocks[0].starts_with("// src/aiofiles/threadpool/__init__.py:L1-"),
            "expected aliased def open at L1, got {py_blocks:?}"
        );
        assert!(
            !py_blocks[0].contains("async def _open"),
            "must not inject shadowed private _open: {py_blocks:?}"
        );

        // TypeScript: named import alias + dynamic import() must not falsely alias TS `as` casts
        let ts_file = SourceFile {
            rel_path: "src/consumer.ts".into(),
            lang: "typescript",
            lines: vec![
                "import DefaultMod, { realHelper as _helper } from './mod';".into(),
                "export async function run() {".into(),
                "  const m = await import('./dyn');".into(),
                "  if (m) { const x = rawVal as FakeAlias; }".into(),
                "  return _helper();".into(),
                "}".into(),
            ],
        };
        let ts_refs = analyze(&ts_file);
        assert_eq!(
            ts_refs.aliases.get("_helper").map(|a| a.target),
            Some("realHelper")
        );
        assert!(!ts_refs.aliases.contains_key("FakeAlias"));

        // Rust: nested brace-grouped `use` restores outer qualifier after inner `}`
        let rs_file = SourceFile {
            rel_path: "src/caller.rs".into(),
            lang: "rust",
            lines: vec![
                "use crate::outer::{inner::{foo as _foo}, bar as _bar, self as _outer_mod};".into(),
                "fn run() { _foo(); _bar(); }".into(),
            ],
        };
        let rs_refs = analyze(&rs_file);
        let foo_alias = rs_refs.aliases.get("_foo").expect("_foo alias");
        assert_eq!(
            (foo_alias.qualifier, foo_alias.target),
            (Some("inner"), "foo")
        );
        let bar_alias = rs_refs.aliases.get("_bar").expect("_bar alias");
        assert_eq!(
            (bar_alias.qualifier, bar_alias.target),
            (Some("outer"), "bar")
        );
        assert!(!rs_refs.aliases.contains_key("_outer_mod"));
    }

    #[test]
    fn import_alias_respects_bare_calls_member_methods_ts_types_and_py_same_line() {
        // 1. Non-bare calls (Rust `.` method, Rust `::<T>::` path, Python `super().`, JS chained/indexed)
        // must never be rewritten through import aliases.
        let rs_method_files = vec![
            SourceFile {
                rel_path: "src/lowlevel.rs".into(),
                lang: "rust",
                lines: vec!["pub fn raw_open() { let _ = 1; }".into()],
            },
            SourceFile {
                rel_path: "src/store.rs".into(),
                lang: "rust",
                lines: vec![
                    "pub struct Store;".into(),
                    "impl Store {".into(),
                    "    pub fn open_handle(&self) { let _ = 2; }".into(),
                    "}".into(),
                ],
            },
            SourceFile {
                rel_path: "src/use_store.rs".into(),
                lang: "rust",
                lines: vec![
                    "use crate::lowlevel::raw_open as open_handle;".into(),
                    "use crate::lowlevel::raw_open as _foo;".into(),
                    "fn load(store: &Store) { store.open_handle(); Foo::<u8>::_foo(); }".into(),
                ],
            },
        ];
        let rs_syms = build_symbol_index(&rs_method_files);
        let rs_refs = analyze(&rs_method_files[2]);
        let rs_blocks = resolve_callees(&rs_method_files[2], &rs_refs, 0..3, &rs_syms);
        assert!(
            rs_blocks.iter().any(|b| b.contains("src/store.rs")),
            "store.open_handle() should resolve to Store::open_handle, got {rs_blocks:?}"
        );
        assert!(
            !rs_blocks.iter().any(|b| b.contains("src/lowlevel.rs")),
            "non-bare store.open_handle() / Foo::<u8>::_foo() must not alias to raw_open: {rs_blocks:?}"
        );
        let rs_sites = build_callsite_index(&rs_method_files, &rs_syms);
        assert!(
            !rs_sites.contains_key("raw_open"),
            "non-bare calls must not register call sites under aliased raw_open: {rs_sites:?}"
        );

        let py_chain_files = vec![
            SourceFile {
                rel_path: "src/threadpool.py".into(),
                lang: "python",
                lines: vec!["def open(p): return p".into()],
            },
            SourceFile {
                rel_path: "src/sub.py".into(),
                lang: "python",
                lines: vec![
                    "from .threadpool import open as _open".into(),
                    "class Child(Base):".into(),
                    "    def run(self, items):".into(),
                    "        return super()._open(), items[0]._open()".into(),
                ],
            },
        ];
        let py_chain_syms = build_symbol_index(&py_chain_files);
        let py_chain_refs = analyze(&py_chain_files[1]);
        let py_chain_blocks =
            resolve_callees(&py_chain_files[1], &py_chain_refs, 0..4, &py_chain_syms);
        assert!(
            py_chain_blocks.is_empty(),
            "super()._open() / items[0]._open() must not alias to threadpool.open: {py_chain_blocks:?}"
        );

        // 2. Class / impl / object methods must not shadow module-level import aliases,
        // while same-file top-level functions still shadow them.
        let py_member_files = vec![
            SourceFile {
                rel_path: "src/threadpool.py".into(),
                lang: "python",
                lines: vec!["def open(p): return p".into()],
            },
            SourceFile {
                rel_path: "src/path.py".into(),
                lang: "python",
                lines: vec![
                    "from .threadpool import open as _open".into(),
                    "class Path: def _open(self): return _open(self._path)".into(),
                ],
            },
        ];
        let py_member_syms = build_symbol_index(&py_member_files);
        let py_member_refs = analyze(&py_member_files[1]);
        let py_member_blocks =
            resolve_callees(&py_member_files[1], &py_member_refs, 0..2, &py_member_syms);
        assert!(
            py_member_blocks
                .iter()
                .any(|b| b.contains("src/threadpool.py")),
            "Python class method def _open must not block import alias _open -> open: {py_member_blocks:?}"
        );

        let ts_member_files = vec![
            SourceFile {
                rel_path: "src/mod.ts".into(),
                lang: "typescript",
                lines: vec!["export function realHelper() { return 42; }".into()],
            },
            SourceFile {
                rel_path: "src/adapter.ts".into(),
                lang: "typescript",
                lines: vec![
                    "import { realHelper as _helper } from './mod';".into(),
                    "const adapter = { _helper() { return 1; } };".into(),
                    "export function run() { return _helper(); }".into(),
                ],
            },
        ];
        let ts_member_syms = build_symbol_index(&ts_member_files);
        let ts_member_refs = analyze(&ts_member_files[1]);
        let ts_member_blocks =
            resolve_callees(&ts_member_files[1], &ts_member_refs, 0..3, &ts_member_syms);
        assert!(
            ts_member_blocks.iter().any(|b| b.contains("src/mod.ts")),
            "JS/TS object method _helper() must not block import alias _helper -> realHelper: {ts_member_blocks:?}"
        );

        let rs_impl_files = vec![
            SourceFile {
                rel_path: "src/backend.rs".into(),
                lang: "rust",
                lines: vec!["pub fn real_open() { let _ = 1; }".into()],
            },
            SourceFile {
                rel_path: "src/path.rs".into(),
                lang: "rust",
                lines: vec![
                    "use crate::backend::real_open as _open;".into(),
                    "impl Path { fn _open(&self) { _open(); } }".into(),
                ],
            },
        ];
        let rs_impl_syms = build_symbol_index(&rs_impl_files);
        let rs_impl_refs = analyze(&rs_impl_files[1]);
        let rs_impl_blocks = resolve_callees(&rs_impl_files[1], &rs_impl_refs, 0..2, &rs_impl_syms);
        assert!(
            rs_impl_blocks.iter().any(|b| b.contains("src/backend.rs")),
            "Rust impl fn _open must not block import alias _open -> real_open: {rs_impl_blocks:?}"
        );

        // 3. TS `type` keyword handling: valid value alias `type as getType`, default import named `type`,
        // and skipping type-only imports (`import type { ... }` / `import { type X as y }`).
        let ts_type_file = SourceFile {
            rel_path: "src/types_consumer.ts".into(),
            lang: "typescript",
            lines: vec![
                "import { type as getType } from './schema';".into(),
                "import type, { realHelper as _helper } from './mod';".into(),
                "import type { Config as cfgAlias } from './types';".into(),
                "import { type Opts as optsAlias, type as as asAlias, realFn as _fn } from './mix';"
                    .into(),
            ],
        };
        let ts_type_refs = analyze(&ts_type_file);
        assert_eq!(
            ts_type_refs.aliases.get("getType").map(|a| a.target),
            Some("type")
        );
        assert_eq!(
            ts_type_refs.aliases.get("_helper").map(|a| a.target),
            Some("realHelper")
        );
        assert_eq!(
            ts_type_refs.aliases.get("_fn").map(|a| a.target),
            Some("realFn")
        );
        assert!(!ts_type_refs.aliases.contains_key("cfgAlias"));
        assert!(!ts_type_refs.aliases.contains_key("optsAlias"));
        assert!(!ts_type_refs.aliases.contains_key("asAlias"));

        // 4. Python same-line `from` after `;` and `:`.
        let py_inline_file = SourceFile {
            rel_path: "src/compat.py".into(),
            lang: "python",
            lines: vec![
                "from .a import foo as _foo; from .b import bar as _bar".into(),
                "try: from .fast import open as _open".into(),
                "except ImportError: from .slow import load as _load".into(),
            ],
        };
        let py_inline_refs = analyze(&py_inline_file);
        assert_eq!(
            py_inline_refs.aliases.get("_foo").map(|a| a.target),
            Some("foo")
        );
        assert_eq!(
            py_inline_refs.aliases.get("_bar").map(|a| a.target),
            Some("bar")
        );
        assert_eq!(
            py_inline_refs.aliases.get("_open").map(|a| a.target),
            Some("open")
        );
        assert_eq!(
            py_inline_refs.aliases.get("_load").map(|a| a.target),
            Some("load")
        );

        // 5. Inline interface{}/class{} inside parens, Rust macro-wrapped impl, and generic <...>
        // braces must not leak or prematurely consume pending class headers.
        let go_iface_file = SourceFile {
            rel_path: "pkg/handler.go".into(),
            lang: "go",
            lines: vec![
                "func foo(x interface{}) { bar(x) }".into(),
                "func get() (interface{}, error) { baz(); return nil, nil }".into(),
            ],
        };
        let go_refs = analyze(&go_iface_file);
        assert!(
            go_refs.calls.iter().any(|c| c.name == "bar")
                && go_refs.calls.iter().any(|c| c.name == "baz"),
            "Go interface{{}} in params/returns must not turn body calls into member decls"
        );
        assert!(
            !go_refs
                .declarations
                .iter()
                .any(|d| matches!(d.name, "bar" | "baz")),
            "bar/baz must not be indexed as declarations"
        );

        let js_param_class_file = SourceFile {
            rel_path: "src/make.js".into(),
            lang: "javascript",
            lines: vec!["function make(Base = class {}) { helper(); }".into()],
        };
        let js_refs = analyze(&js_param_class_file);
        assert!(
            js_refs.calls.iter().any(|c| c.name == "helper"),
            "JS default-param class{{}} must not swallow body calls"
        );
        assert!(!js_refs.declarations.iter().any(|d| d.name == "helper"));

        let rs_nested_files = vec![
            SourceFile {
                rel_path: "src/backend.rs".into(),
                lang: "rust",
                lines: vec!["pub fn real_open() { let _ = 1; }".into()],
            },
            SourceFile {
                rel_path: "src/const_gen.rs".into(),
                lang: "rust",
                lines: vec![
                    "use crate::backend::real_open as _open;".into(),
                    "impl Buffer<{ 16 }> { fn _open(&self) { _open(); } }".into(),
                    "foo!({ impl Bar { fn _open(&self) { _open(); } } });".into(),
                ],
            },
        ];
        let rs_nested_syms = build_symbol_index(&rs_nested_files);
        let rs_nested_refs = analyze(&rs_nested_files[1]);
        assert!(
            rs_nested_refs
                .declarations
                .iter()
                .filter(|d| d.name == "_open")
                .all(|d| d.is_member),
            "both const-generic impl and macro-wrapped impl methods must have is_member=true"
        );
        let rs_nested_blocks =
            resolve_callees(&rs_nested_files[1], &rs_nested_refs, 0..3, &rs_nested_syms);
        assert!(
            rs_nested_blocks
                .iter()
                .any(|b| b.contains("src/backend.rs")),
            "bare _open() inside const-generic / macro impl must resolve to real_open: {rs_nested_blocks:?}"
        );

        let ts_generic_files = vec![
            SourceFile {
                rel_path: "src/mod.ts".into(),
                lang: "typescript",
                lines: vec!["export function realHelper() { return 42; }".into()],
            },
            SourceFile {
                rel_path: "src/foo.ts".into(),
                lang: "typescript",
                lines: vec![
                    "import { realHelper as _helper } from './mod';".into(),
                    "class Foo<T extends { id: string }> {".into(),
                    "  public _helper() { return _helper(); }".into(),
                    "  public run() { return 1; }".into(),
                    "}".into(),
                ],
            },
        ];
        let ts_generic_syms = build_symbol_index(&ts_generic_files);
        let ts_generic_refs = analyze(&ts_generic_files[1]);
        assert!(
            ts_generic_refs
                .declarations
                .iter()
                .any(|d| d.name == "_helper" && d.is_member)
                && ts_generic_refs
                    .declarations
                    .iter()
                    .any(|d| d.name == "run" && d.is_member),
            "TS generic constraint {{ id: string }} must not consume class header"
        );
        assert!(
            !ts_generic_refs.calls.iter().any(|c| c.name == "run"),
            "public run() must be a member declaration, not a call"
        );
        let ts_generic_blocks = resolve_callees(
            &ts_generic_files[1],
            &ts_generic_refs,
            0..5,
            &ts_generic_syms,
        );
        assert!(
            ts_generic_blocks.iter().any(|b| b.contains("src/mod.ts")),
            "bare _helper() inside generic class must resolve to realHelper: {ts_generic_blocks:?}"
        );

        // 6. Go `class` identifier, JS/TS `class:`/`interface:` object keys, and Rust impl targets
        // containing tuple parens or `fn() -> T` return arrows must preserve exact scope depths.
        let go_class_ident = SourceFile {
            rel_path: "pkg/class_ident.go".into(),
            lang: "go",
            lines: vec![
                "func handle(x string) {".into(),
                "  class := parse(x)".into(),
                "  if class != \"\" { process(class) }".into(),
                "  if x != \"\" { validate(x) }".into(),
                "}".into(),
            ],
        };
        let go_class_refs = analyze(&go_class_ident);
        for name in ["parse", "process", "validate"] {
            assert!(
                go_class_refs.calls.iter().any(|c| c.name == name),
                "Go `class` identifier must not poison call `{name}` into member decl"
            );
            assert!(!go_class_refs.declarations.iter().any(|d| d.name == name));
        }

        let js_obj_keys = SourceFile {
            rel_path: "src/obj.ts".into(),
            lang: "typescript",
            lines: vec![
                "const a = { class: 'btn', onClick() { helper(); } };".into(),
                "const b = { interface: 'eth0', start() { bind(); } };".into(),
            ],
        };
        let js_obj_refs = analyze(&js_obj_keys);
        assert!(js_obj_refs.calls.iter().any(|c| c.name == "helper"));
        assert!(js_obj_refs.calls.iter().any(|c| c.name == "bind"));
        assert!(
            !js_obj_refs
                .declarations
                .iter()
                .any(|d| matches!(d.name, "helper" | "bind"))
        );

        let rs_arrow_tuple_files = vec![
            SourceFile {
                rel_path: "src/backend.rs".into(),
                lang: "rust",
                lines: vec!["pub fn real_open() { let _ = 1; }".into()],
            },
            SourceFile {
                rel_path: "src/tricky_impl.rs".into(),
                lang: "rust",
                lines: vec![
                    "use crate::backend::real_open as _open;".into(),
                    "foo!({ impl Trait for (mod_a::Item, u8) { fn _open(&self) { _open(); } } });"
                        .into(),
                    "impl Buffer<fn() -> mod_a::Ret, { 16 }> { fn _open(&self) { _open(); } }"
                        .into(),
                ],
            },
        ];
        let rs_at_syms = build_symbol_index(&rs_arrow_tuple_files);
        let rs_at_refs = analyze(&rs_arrow_tuple_files[1]);
        assert_eq!(
            rs_at_refs
                .declarations
                .iter()
                .filter(|d| d.name == "_open" && d.is_member)
                .count(),
            2,
            "tuple-target macro impl and fn()-arrow generic impl must both mark fn _open as is_member=true"
        );
        let rs_at_blocks =
            resolve_callees(&rs_arrow_tuple_files[1], &rs_at_refs, 0..3, &rs_at_syms);
        assert!(
            rs_at_blocks.iter().any(|b| b.contains("src/backend.rs")),
            "bare _open() must resolve to real_open: {rs_at_blocks:?}"
        );

        // 7. Python backslash-continued from-import, uncontinued next-line import guard,
        // TS `import { type as as }`, Python flush-left multiline string closing line,
        // TS generic anonymous `class<T> { ... }`, and benchmark directory skipping.
        assert!(is_skipped_dir_name("benchmark"));
        assert!(is_skipped_dir_name("benchmarks"));
        assert!(is_skipped_dir_name("foo-benchmark"));
        assert!(is_skipped_dir_name("foo_benchmarks"));

        let py_cont = SourceFile {
            rel_path: "pkg/cont.py".into(),
            lang: "python",
            lines: vec![
                "from .threadpool import \\".into(),
                "    open as _open".into(),
                "from .other import \\".into(),
                "    (close as _close)".into(),
                "raise ValueError(\"bad\") \\".into(),
                "from err".into(),
                "import helper as _helper".into(),
                "class Path:".into(),
                "    def render(self):".into(),
                "        return \"\"\"".into(),
                "hello".into(),
                "\"\"\".strip()".into(),
                "    def _open(self):".into(),
                "        return _open(self._path)".into(),
            ],
        };
        let py_cont_refs = analyze(&py_cont);
        assert_eq!(
            py_cont_refs
                .aliases
                .get("_open")
                .map(|a| (a.qualifier, a.target)),
            Some((Some("threadpool"), "open"))
        );
        assert_eq!(
            py_cont_refs
                .aliases
                .get("_close")
                .map(|a| (a.qualifier, a.target)),
            Some((Some("other"), "close"))
        );
        assert!(
            !py_cont_refs.aliases.contains_key("_helper"),
            "uncontinued next-line `import` after `from err` must not create a spurious alias"
        );
        assert!(
            py_cont_refs
                .declarations
                .iter()
                .any(|d| d.name == "_open" && d.is_member),
            "flush-left multiline string closing line must not pop enclosing Python class scope"
        );

        let ts_type_as_as = SourceFile {
            rel_path: "src/type_as.ts".into(),
            lang: "typescript",
            lines: vec![
                "import { type as as } from './mod';".into(),
                "import { type as as AliasedType } from './mod';".into(),
                "export default class<T> {".into(),
                "  public _helper(x: T) { return _helper(x); }".into(),
                "  public run() { return as(); }".into(),
                "}".into(),
            ],
        };
        let ts_type_refs = analyze(&ts_type_as_as);
        assert_eq!(
            ts_type_refs.aliases.get("as").map(|a| a.target),
            Some("type"),
            "`import {{ type as as }}` must record value alias `as -> type`"
        );
        assert!(
            !ts_type_refs.aliases.contains_key("AliasedType"),
            "`import {{ type as as AliasedType }}` is type-only and must be skipped"
        );
        assert!(
            ts_type_refs
                .declarations
                .iter()
                .any(|d| d.name == "_helper" && d.is_member)
                && ts_type_refs
                    .declarations
                    .iter()
                    .any(|d| d.name == "run" && d.is_member),
            "generic anonymous `class<T>` must enter class scope"
        );
        assert!(
            !ts_type_refs.calls.iter().any(|c| c.name == "run"),
            "`public run()` inside `class<T>` must be a member declaration, not a call"
        );
    }

    #[test]
    fn v3_regressions_py_semicolon_paren_backslash_ts_generic_and_contracts() {
        // 1. Python `raise ... \n from err; import helper as _helper` must not misparse `from err import helper`
        let py_semi = SourceFile {
            rel_path: "src/semi.py".into(),
            lang: "python",
            lines: vec![
                "raise ValueError('bad') \\".into(),
                "from err; import helper as _helper".into(),
                "from .threadpool import (".into(),
                "    open \\".into(),
                "    as _open,".into(),
                "    close as \\".into(),
                "    _close,".into(),
                ")".into(),
            ],
        };
        let py_refs = analyze(&py_semi);
        assert!(
            !py_refs.aliases.contains_key("_helper"),
            "semicolon must stop Python `from` header before standalone `import`"
        );
        assert_eq!(
            py_refs
                .aliases
                .get("_open")
                .map(|a| (a.qualifier, a.target)),
            Some((Some("threadpool"), "open"))
        );
        assert_eq!(
            py_refs
                .aliases
                .get("_close")
                .map(|a| (a.qualifier, a.target)),
            Some((Some("threadpool"), "close"))
        );

        // 2. TypeScript method named `class` with semicolon inside generic object constraint
        let ts_gen = SourceFile {
            rel_path: "src/gen.ts".into(),
            lang: "typescript",
            lines: vec![
                "class Foo {".into(),
                "  class<T extends { a: number; b: string }>(x: T) {".into(),
                "    return helper(x);".into(),
                "  }".into(),
                "}".into(),
            ],
        };
        let ts_refs = analyze(&ts_gen);
        assert!(
            ts_refs.calls.iter().any(|c| c.name == "helper"),
            "helper(x) inside TS method `class<T extends {{ a: number; b: string }}>` must remain a call"
        );

        // 3. Durable repo contract context injection vs raw baseline ablation mode
        let root = repo(
            "contracts",
            &[
                (
                    "SECURITY.md",
                    "# Security\nOut of scope: local CLI symlink denial-of-service.\n",
                ),
                (
                    "src/app.py",
                    "def run(x):\n    return helper(x)\ndef helper(y):\n    return y + 1\n",
                ),
            ],
        );
        let enriched = root.join("enriched.jsonl");
        let raw_out = root.join("raw.jsonl");
        generate_shards_with_options(
            &root,
            "org/contracts",
            &enriched,
            SliceOptions {
                max_shards: 5,
                raw_baseline: false,
                inject_contracts: true,
                math_lift: false,
            },
        )
        .unwrap();
        generate_shards_with_options(
            &root,
            "org/contracts",
            &raw_out,
            SliceOptions {
                max_shards: 5,
                raw_baseline: true,
                inject_contracts: true,
                math_lift: false,
            },
        )
        .unwrap();
        let enr_txt = fs::read_to_string(&enriched).unwrap();
        let raw_txt = fs::read_to_string(&raw_out).unwrap();
        assert!(enr_txt.contains("REPO SECURITY / CONTRACT CONTEXT"));
        assert!(enr_txt.contains("Out of scope: local CLI symlink"));
        assert!(!raw_txt.contains("REPO SECURITY / CONTRACT CONTEXT"));
        assert!(!raw_txt.contains("RESOLVED LOCAL CALLEES"));
        let _ = fs::remove_dir_all(&root);
    }
}
