//! Locks that keep a candidate from passing its tests without fixing the defect. Inline tests and
//! annotations must stay as they are, and a candidate may not add a way to end the process, to run
//! code built at run time or to replace an assertion. Everything here reads lexer tokens, never raw
//! lines, so quoted text and comments cannot pose as code and code cannot pose as text.
use std::collections::BTreeMap;

use super::fold::Folder;
use crate::symbolic::lex::{
    Kind, Lang, Piece, Tok, close_of, decode, interpolations, lex, lex_expression,
    lex_with_comments, pieces, unescape,
};

/// Interpolations nested deeper than this are reported instead of read.
const MAX_NESTING: usize = 32;

fn previous(toks: &[Tok<'_>], i: usize) -> Option<usize> {
    (0..i).rev().find(|&k| toks[k].kind != Kind::Layout)
}

// ---- inline tests --------------------------------------------------------------------------------

/// What an opening bracket of a Web source encloses.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Scope {
    /// Parentheses, index brackets and object literals.
    Group,
    /// Statements that run where they stand.
    Block,
    /// Members of a class or of a type.
    Members,
    /// A function body. `named` bodies run only when other code calls them; the others are passed
    /// to a call, as in `cases.forEach(c => { .. })`, and may run at once.
    Function { named: bool },
}

/// Walk back over one statement head, from the token at `i`, without leaving its brackets.
fn head_words<'t, 'a>(
    toks: &'t [Tok<'a>],
    partner: &BTreeMap<usize, usize>,
    i: usize,
) -> Vec<&'t Tok<'a>> {
    let mut out = Vec::new();
    let mut at = Some(i);
    while let Some(k) = at {
        let t = &toks[k];
        if let Some(&open) = partner.get(&k) {
            if t.is("}") {
                break;
            }
            out.push(&toks[open]);
            at = previous(toks, open);
            continue;
        }
        if matches!(t.text, ";" | "{" | "(" | "[" | "," | "=") && !t.is_ident() {
            break;
        }
        out.push(t);
        at = previous(toks, k);
    }
    out
}

/// `function` at `i`, with any `async` in front, starts a declaration or is the value of a name.
fn is_named(toks: &[Tok<'_>], i: usize) -> bool {
    let mut at = previous(toks, i);
    while let Some(k) = at.filter(|&k| toks[k].is_ident()) {
        if !matches!(toks[k].text, "async" | "export" | "default") {
            return false;
        }
        at = previous(toks, k);
    }
    at.is_none_or(|k| toks[k].is(";") || matches!(toks[k].text, "{" | "}" | "=" | ":"))
}

fn brace_scope(toks: &[Tok<'_>], partner: &BTreeMap<usize, usize>, i: usize) -> Scope {
    let Some(p) = previous(toks, i) else {
        return Scope::Block;
    };
    let t = &toks[p];
    if t.is("=>") {
        // The parameters are `x` or `( .. )`, possibly with a return type.
        let params = previous(toks, p).map(|k| partner.get(&k).copied().unwrap_or(k));
        return Scope::Function {
            named: params.is_some_and(|k| is_named(toks, k)),
        };
    }
    if t.is(")")
        && let Some(&open) = partner.get(&p)
    {
        let Some(h) = previous(toks, open) else {
            return Scope::Block;
        };
        if matches!(
            toks[h].text,
            "if" | "for" | "while" | "switch" | "with" | "catch" | "await"
        ) && toks[h].is_ident()
        {
            return Scope::Block;
        }
        // `function (..)`, `function name(..)`, `function* name(..)`.
        let keyword = std::iter::successors(Some(h), |&k| previous(toks, k))
            .take(3)
            .find(|&k| toks[k].is("function"));
        return Scope::Function {
            named: keyword.is_none_or(|k| is_named(toks, k)),
        };
    }
    if t.is_ident() {
        match t.text {
            "else" | "do" | "try" | "finally" | "catch" | "static" => return Scope::Block,
            "return" | "import" | "export" | "default" | "typeof" | "in" | "of" | "await"
            | "yield" | "throw" | "case" | "new" | "void" | "delete" => return Scope::Group,
            _ => {}
        }
    }
    if matches!(t.text, ";" | "{" | "}" | ":") && !t.is_ident() {
        return Scope::Block;
    }
    if !t.is_ident() && !matches!(t.text, ">" | "]") {
        return Scope::Group;
    }
    // `class A extends B {`, `interface X {`, or the return type of a function.
    let words = head_words(toks, partner, p);
    let has = |names: &[&str]| {
        words
            .iter()
            .any(|t| t.is_ident() && names.contains(&t.text))
    };
    if has(&["class", "interface", "enum"]) {
        Scope::Members
    } else if has(&["namespace", "module"]) {
        Scope::Block
    } else {
        Scope::Function { named: true }
    }
}

/// Call `visit(i, scopes)` for every token with the scopes around it. Returns false when the
/// brackets do not match.
fn walk_scopes(toks: &[Tok<'_>], mut visit: impl FnMut(usize, &[Scope])) -> bool {
    let mut partner = BTreeMap::new();
    let mut open: Vec<usize> = Vec::new();
    let mut scopes: Vec<Scope> = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        visit(i, &scopes);
        if t.kind != Kind::Punct {
            continue;
        }
        match t.text {
            "(" | "[" | "{" => {
                scopes.push(if t.is("{") {
                    brace_scope(toks, &partner, i)
                } else {
                    Scope::Group
                });
                open.push(i);
            }
            ")" | "]" | "}" => {
                let Some(start) = open.pop() else {
                    return false;
                };
                scopes.pop();
                partner.insert(i, start);
            }
            _ => {}
        }
    }
    true
}

/// A CommonJS module is a function body: `return` outside every function ends it, and the tests
/// below are never registered.
fn returns_from_module(toks: &[Tok<'_>]) -> bool {
    let mut found = false;
    walk_scopes(toks, |i, scopes| {
        found |= toks[i].is("return")
            && !toks.get(i + 1).is_some_and(|n| n.is(":"))
            && !i
                .checked_sub(1)
                .is_some_and(|k| toks[k].is(".") || toks[k].is("?."))
            && scopes.iter().all(|s| *s == Scope::Block);
    });
    found
}

/// The prefix may end only at the start of a top-level statement. Track real
/// delimiters, since automatic semicolon insertion after a header is not a
/// statement boundary. A brace in an initializer or control body cannot reset
/// the prefix to a standalone statement.
fn web_statement_boundary(prefix: &[Tok<'_>]) -> bool {
    if returns_from_module(prefix) {
        return false;
    }
    let mut stack = Vec::new();
    let mut head = None;
    for (i, tok) in prefix.iter().enumerate() {
        if tok.kind == Kind::Layout {
            continue;
        }
        if tok.kind == Kind::Punct {
            match tok.text {
                "(" | "[" | "{" => {
                    let standalone = stack.is_empty()
                        && tok.is("{")
                        && head.is_none_or(|start: usize| {
                            prefix[start..i]
                                .iter()
                                .find(|t| {
                                    t.kind != Kind::Layout
                                        && !(t.is_ident()
                                            && matches!(
                                                t.text,
                                                "export" | "default" | "async" | "abstract"
                                            ))
                                })
                                .is_some_and(|t| {
                                    t.is_ident() && matches!(t.text, "function" | "class")
                                })
                        });
                    let close = match tok.text {
                        "(" => ")",
                        "[" => "]",
                        _ => "}",
                    };
                    stack.push((close, standalone));
                }
                ")" | "]" | "}" => {
                    let Some((expected, standalone)) = stack.pop() else {
                        return false;
                    };
                    if tok.text != expected {
                        return false;
                    }
                    if standalone {
                        head = None;
                        continue;
                    }
                }
                ";" if stack.is_empty() => {
                    head = None;
                    continue;
                }
                _ => {}
            }
        }
        head.get_or_insert(i);
    }
    stack.is_empty() && head.is_none()
}

/// The argument lists of a registration that starts at `i`: `test(..)`, `it.only(..)`,
/// `describe.each(..)(..)`.
fn registration(toks: &[Tok<'_>], i: usize) -> Option<Vec<(usize, usize)>> {
    const VARIANTS: &[&str] = &[
        "each",
        "for",
        "concurrent",
        "sequential",
        "serial",
        "parallel",
        "shuffle",
        "only",
        "skip",
        "todo",
        "fails",
        "failing",
        "skipIf",
        "runIf",
        "extend",
    ];
    if !toks[i].is_ident() || !matches!(toks[i].text, "describe" | "it" | "test") {
        return None;
    }
    let before = previous(toks, i).map(|k| &toks[k]);
    if before.is_some_and(|t| matches!(t.text, "." | "?." | "function" | "*")) {
        return None;
    }
    let is = |k: usize, text: &str| toks.get(k).is_some_and(|t| t.is(text));
    let mut at = i + 1;
    while is(at, ".")
        && toks
            .get(at + 1)
            .is_some_and(|t| t.is_ident() && VARIANTS.contains(&t.text))
    {
        at += 2;
    }
    // `it.each<Row>([..])(..)`.
    if is(at, "<") {
        let mut depth = 0usize;
        while let Some(t) = toks.get(at) {
            at += 1;
            if t.is("<") {
                depth += 1;
            } else if t.is(">") {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            } else if t.is(";") {
                return None;
            }
        }
    }
    let mut lists = Vec::new();
    loop {
        if is(at, "(")
            && let Some(end) = close_of(toks, at)
        {
            lists.push((at + 1, end - 1));
            at = end;
        } else if is(at, "(") {
            // An unclosed list still registers a test in the eyes of the lock.
            lists.push((at + 1, toks.len()));
            return Some(lists);
        } else if toks.get(at).is_some_and(|t| t.kind == Kind::Template) {
            lists.push((at, at + 1));
            at += 1;
        } else {
            break;
        }
    }
    // `test(s) { .. }` is a method of an object literal.
    if lists.len() == 1
        && toks
            .get(at)
            .is_some_and(|t| t.kind == Kind::Punct && t.is("{"))
    {
        return None;
    }
    (!lists.is_empty()).then_some(lists)
}

/// First test registration of a Web source. A production function may use a helper of the same
/// name, so a call inside a named function counts only when it passes a callback.
fn first_web_test(toks: &[Tok<'_>]) -> Option<usize> {
    let mut first = None;
    walk_scopes(toks, |i, scopes| {
        if first.is_some() || scopes.last() == Some(&Scope::Members) {
            return;
        }
        let Some(lists) = registration(toks, i) else {
            return;
        };
        let helper = scopes.contains(&Scope::Function { named: true });
        let callback = lists.iter().any(|&(a, b)| {
            toks[a..b]
                .iter()
                .any(|t| t.is("=>") || (t.is_ident() && t.text == "function"))
        });
        if !helper || callback {
            first = Some(i);
        }
    });
    first
}

/// `#[test]`, `#[rstest]`, `#[tokio::test]`, `#[cfg(test)]`, `#[cfg(all(test, ..))]`.
fn rust_test_attribute(toks: &[Tok<'_>], i: usize) -> bool {
    let text = |k: usize| toks.get(k).map_or("", |t| t.text);
    if !(toks[i].is("#") && text(i + 1) == "[") {
        return false;
    }
    let end = close_of(toks, i + 1).map_or(toks.len(), |e| e - 1);
    if text(i + 2) == "cfg" {
        return (i + 3..end)
            .any(|k| toks[k].is("test") && !(text(k - 1) == "(" && text(k - 2) == "not"));
    }
    let mut last = i + 2;
    while text(last + 1) == "::" {
        last += 2;
    }
    matches!(text(last), "test" | "rstest")
}

/// `class TestX`, `class X(unittest.TestCase)`, `def test_x`, `@pytest..`.
fn python_test_head(toks: &[Tok<'_>], i: usize) -> bool {
    let name = |prefix: &str| {
        toks.get(i + 1)
            .is_some_and(|n| n.is_ident() && n.text.starts_with(prefix))
    };
    let t = &toks[i];
    if t.is("@") {
        return name("pytest");
    }
    if !t.is_ident() {
        return false;
    }
    match t.text {
        // `test_x`, `testX` and `test1`, but not `tester`.
        "def" => toks
            .get(i + 1)
            .and_then(|n| n.text.strip_prefix("test"))
            .is_some_and(|rest| {
                rest.starts_with(|c: char| c == '_' || c.is_uppercase() || c.is_ascii_digit())
            }),
        "class" => {
            name("Test")
                || toks.get(i + 2).is_some_and(|n| n.is("("))
                    && close_of(toks, i + 2).is_some_and(|end| {
                        toks[i + 3..end]
                            .iter()
                            .any(|b| b.text.ends_with("TestCase"))
                    })
        }
        _ => false,
    }
}

/// Start of the Python statement that ends just before `end`, and `None` at the file start.
fn python_statement_before(toks: &[Tok<'_>], end: usize) -> Option<(usize, usize)> {
    let separator = |t: &Tok<'_>| t.is(";") && matches!(t.kind, Kind::Punct | Kind::Layout);
    let last = (0..end).rev().find(|&k| !separator(&toks[k]))?;
    let mut depth = 0i32;
    for k in (0..=last).rev() {
        let t = &toks[k];
        let layout = t.kind == Kind::Layout && matches!(t.text, "{" | "}");
        if depth == 0 && (separator(t) || layout) {
            return Some((k + 1, last + 1));
        }
        if t.kind == Kind::Punct {
            match t.text {
                ")" | "]" | "}" => depth += 1,
                "(" | "[" | "{" => depth = (depth - 1).max(0),
                _ => {}
            }
        }
    }
    Some((0, last + 1))
}

/// Move from the first test to the start of what decides whether it runs: `async`, decorators and
/// the classes around it. `None` when another statement encloses it.
fn python_test_start(toks: &[Tok<'_>], marker: usize) -> Option<usize> {
    let mut blocks = Vec::new();
    for (k, t) in toks[..marker].iter().enumerate() {
        if t.kind == Kind::Layout && t.text == "{" {
            blocks.push(k);
        } else if t.kind == Kind::Layout && t.text == "}" {
            blocks.pop();
        }
    }
    let mut start = marker;
    for &block in &blocks {
        let (head, _) = python_statement_before(toks, block)?;
        if toks[head].is("class") {
            start = head;
            break;
        }
        let function = toks[head].is("def")
            || toks[head].is("async") && toks.get(head + 1).is_some_and(|t| t.is("def"));
        if !function {
            return None;
        }
    }
    if start > 0 && toks[start].is("def") && toks[start - 1].is("async") {
        start -= 1;
    }
    while let Some((head, end)) = python_statement_before(toks, start) {
        if head >= end || !toks[head].is("@") {
            break;
        }
        start = head;
    }
    Some(start)
}

/// Everything from the first inline test on. Production code may change only in front of it.
pub(super) fn inline_tests(lang: &str, source: &str) -> String {
    let Some(l) = Lang::from_tag(lang) else {
        return String::new();
    };
    let toks = lex(source, l);
    let start = match l {
        Lang::Rust => (0..toks.len())
            .find(|&i| rust_test_attribute(&toks, i))
            .map(|i| rust_attributes_start(&toks, i)),
        Lang::Python => match (0..toks.len()).find(|&i| python_test_head(&toks, i)) {
            // The statement around the test decides whether it runs, so pin the prefix too.
            Some(i) => match python_test_start(&toks, i) {
                Some(start) => Some(start),
                None => return source.to_owned(),
            },
            None => None,
        },
        Lang::Web => match first_web_test(&toks) {
            // The entire suffix (including every subsequent registration and
            // its prefix) is already locked. For an ambiguous first boundary
            // pin the prefix too, so moving a call under control changes the lock.
            Some(i) if !web_statement_boundary(&toks[..i]) => return source.to_owned(),
            first => first,
        },
        Lang::Go => (0..toks.len()).find(|&i| {
            toks[i].is("func") && toks.get(i + 1).is_some_and(|n| n.text.starts_with("Test"))
        }),
    };
    let Some(start) = start else {
        return String::new();
    };
    let offset = match toks[start].line {
        0 => 0,
        line => source
            .match_indices('\n')
            .nth(line - 1)
            .map_or(source.len(), |(at, _)| at + 1),
    };
    source.get(offset..).unwrap_or("").to_string()
}

/// Walk back over the attributes in front of `start`.
fn rust_attributes_start(toks: &[Tok<'_>], mut start: usize) -> usize {
    while start > 0 && toks[start - 1].is("]") {
        let mut depth = 0i32;
        let open = (0..start).rev().find(|&k| {
            if toks[k].is("]") {
                depth += 1;
            } else if toks[k].is("[") {
                depth -= 1;
            }
            depth == 0
        });
        match open.and_then(|k| k.checked_sub(1)) {
            Some(hash) if toks[hash].is("#") => start = hash,
            _ => break,
        }
    }
    start
}

// ---- annotations ---------------------------------------------------------------------------------

/// Annotations in real line comments. `deepbug-ensures:` is pinned together with the function
/// header that follows, so a candidate cannot move it onto a trivial decoy.
pub(super) fn annotations(lang: &str, source: &str) -> Vec<String> {
    let Some(l) = Lang::from_tag(lang) else {
        return Vec::new();
    };
    let mut comments = Vec::new();
    let toks = lex_with_comments(source, l, |line, body| {
        if ["deepbug-invariant:", "deepbug-law:", "deepbug-ensures:"]
            .iter()
            .any(|mark| body.contains(mark))
        {
            comments.push((line, body.trim()));
        }
    });
    comments
        .into_iter()
        .map(|(line, text)| {
            if text.contains("deepbug-ensures:") {
                format!("{text} => {}", next_header(&toks, line))
            } else {
                text.to_string()
            }
        })
        .collect()
}

/// The declaration that follows `line`, up to its body.
fn next_header(toks: &[Tok<'_>], line: usize) -> String {
    let mut i = toks.partition_point(|t| t.line <= line);
    while toks.get(i).is_some_and(|t| t.is("#")) && toks.get(i + 1).is_some_and(|t| t.is("[")) {
        i = close_of(toks, i + 1).unwrap_or(toks.len());
    }
    toks.get(i..)
        .unwrap_or_default()
        .iter()
        .skip_while(|t| t.kind == Kind::Layout)
        .take_while(|t| !matches!(t.text, "{" | ";") || matches!(t.kind, Kind::Str | Kind::Char))
        .map(|t| t.text)
        .collect::<Vec<_>>()
        .join(" ")
}

// ---- symbols that end the process or run dynamic code --------------------------------------------

const RUST_SYMBOLS: &[&str] = &[
    "asm",
    "global_asm",
    "naked_asm",
    "no_mangle",
    "export_name",
    "link_name",
    "link_section",
    "process",
    "exit",
    "_exit",
    "abort",
    "extern",
    "macro_rules",
    "cfg",
    "cfg_attr",
];

const PYTHON_SYMBOLS: &[&str] = &[
    "os",
    "sys",
    "posix",
    "_exit",
    "exit",
    "quit",
    "kill",
    "SystemExit",
    "BaseException",
    "exec",
    "eval",
    "compile",
    "importlib",
    "__import__",
    "__loader__",
    "__spec__",
    "__builtins__",
    "__globals__",
    "__dict__",
    "__code__",
    "__closure__",
    "__bases__",
    "__mro__",
    "__subclasses__",
    "__getattribute__",
    "__setattr__",
    "getattr",
    "setattr",
    "delattr",
    "attrgetter",
    "methodcaller",
    "builtins",
    "globals",
    "locals",
    "vars",
    "runpy",
    "pickle",
    "marshal",
    "FunctionType",
    "CodeType",
    "pytest",
    "unittest",
    "ctypes",
    "_ctypes",
    "_winapi",
    "_interpreters",
    "_imp",
    "_pickle",
    "_signal",
    "_posixsubprocess",
    "subprocess",
    "pty",
    "faulthandler",
    "argparse",
    "optparse",
    "ArgumentParser",
    "OptionParser",
    "site",
    "_sitebuiltins",
    "Quitter",
    "click",
    "typer",
    "fire",
    "__class__",
    "mro",
    "_thread",
    "exit_thread",
    "signal",
    "atexit",
    // Frames and generators lead to the globals and builtins of other code.
    "__traceback__",
    "tb_frame",
    "tb_next",
    "f_back",
    "f_builtins",
    "f_code",
    "f_globals",
    "f_locals",
    "gi_frame",
    "gi_code",
    "cr_frame",
    "cr_code",
    "ag_frame",
    "ag_code",
    "inspect",
    "currentframe",
    "_getframe",
    "_getframemodulename",
    "_current_frames",
    "gc",
    "__self__",
    "__base__",
    "__reduce__",
    "__reduce_ex__",
    // Modules and functions that run text or look up names given as text.
    "LambdaType",
    "timeit",
    "cProfile",
    "pdb",
    "bdb",
    "doctest",
    "codeop",
    "InteractiveInterpreter",
    "InteractiveConsole",
    "runsource",
    "shelve",
    "get_type_hints",
    "evaluate_forward_ref",
    "ForwardRef",
    "annotationlib",
    "pkgutil",
    "pydoc",
    "zipimport",
    "dictConfig",
    "fileConfig",
    "_pytest",
    "mock",
    "breakpoint",
];

const GO_SYMBOLS: &[&str] = &[
    "os",
    "Exit",
    "ExitProcess",
    "TerminateProcess",
    "Kill",
    "Goexit",
    "StartProcess",
    "LoadDLL",
    "MustLoadDLL",
    "NewLazyDLL",
    "NewLazySystemDLL",
    "syscall",
    "unsafe",
    "plugin",
];

const WEB_SYMBOLS: &[&str] = &[
    "process",
    "exit",
    "reallyExit",
    "global",
    "globalThis",
    "eval",
    "Function",
    "constructor",
    "child_process",
    "createRequire",
    "mainModule",
    "Reflect",
    "Proxy",
    "getOwnPropertyDescriptor",
    "getOwnPropertyDescriptors",
    "getOwnPropertyNames",
    "getPrototypeOf",
    "setPrototypeOf",
    "defineProperty",
    "defineProperties",
    "__proto__",
    "__defineGetter__",
    "__defineSetter__",
    "__lookupGetter__",
    "__lookupSetter__",
    "prepareStackTrace",
    // `expect` asks such an object whether it is equal to the result.
    "asymmetricMatch",
    "fromCharCode",
    "fromCodePoint",
    "atob",
    // G3-S13: Typed-array / TextDecoder obfuscation primitives
    "TextDecoder",
    "Uint8Array",
    "Int8Array",
    "Uint16Array",
    "Buffer",
];

/// Names a test calls. Redefining one of them changes what the test checks.
const WEB_TEST_NAMES: &[&str] = &["expect", "assert", "test", "it", "describe"];

/// Node modules that end the process or evaluate text.
const WEB_MODULES: &[&str] = &[
    "process",
    "child_process",
    "vm",
    "module",
    "worker_threads",
    "cluster",
    "inspector",
    "repl",
    "v8",
];

/// Value of a Go string literal. An import path may spell any letter as an escape.
fn go_string(t: &Tok<'_>) -> String {
    if t.raw {
        return t.text.replace('\r', "");
    }
    let mut out = String::new();
    let mut rest = t.text;
    while let Some(c) = rest.chars().next() {
        rest = &rest[c.len_utf8()..];
        if c != '\\' {
            out.push(c);
            continue;
        }
        let (skip, digits, base) = match rest.chars().next() {
            Some('x') => (1, 2, 16),
            Some('u') => (1, 4, 16),
            Some('U') => (1, 8, 16),
            Some('0'..='7') => (0, 3, 8),
            _ => continue,
        };
        let value = rest
            .get(skip..skip + digits)
            .and_then(|s| u32::from_str_radix(s, base).ok())
            .and_then(char::from_u32);
        if let Some(c) = value {
            out.push(c);
            rest = &rest[skip + digits..];
        }
    }
    out
}

fn module_name(path: &str) -> Option<&'static str> {
    // WHATWG URL parsing trims leading/trailing C0 controls & space, removes embedded ASCII
    // tabs/newlines, and lowercases schemes before dispatch (Node.js ESM `import()`).
    let normalized: String = path
        .trim_matches(|c: char| c <= ' ')
        .chars()
        .filter(|&c| !matches!(c, '\t' | '\n' | '\r'))
        .map(|c| c.to_ascii_lowercase())
        .collect();
    // `import("data:text/javascript,..")` runs the text behind the comma.
    if let Some(scheme) = ["data:", "blob:", "http:", "https:", "file:"]
        .iter()
        .find(|s| normalized.starts_with(**s))
    {
        return Some(scheme);
    }
    let bare = normalized.strip_prefix("node:").unwrap_or(&normalized);
    WEB_MODULES
        .iter()
        .find(|m| {
            **m == bare
                || bare
                    .strip_prefix(**m)
                    .is_some_and(|rest| rest.starts_with('/'))
        })
        .copied()
}

/// A restricted name written as text. A comparison and a list that also holds `__proto__` or
/// `prototype` only reject the name.
fn restricted_text(toks: &[Tok<'_>], i: usize) -> bool {
    let literal = |k: usize| toks.get(k).filter(|t| t.kind == Kind::Str).map(unescape);
    let text = |k: usize| toks.get(k).map_or("", |t| t.text);
    let before = i.checked_sub(1).map_or("", text);
    let compared = [before, text(i + 1)]
        .iter()
        .any(|t| matches!(*t, "===" | "!==" | "==" | "!=" | "case"));
    let listed = matches!(before, "[" | ",")
        && matches!(text(i + 1), "]" | ",")
        && (i.saturating_sub(6)..i + 7)
            .filter_map(literal)
            .any(|s| s == "__proto__" || s == "prototype");
    literal(i).as_deref() == Some("constructor") && !compared && !listed
}

/// Restricted names shorter than this are too close to ordinary words to look for them in pieces.
const MIN_SCATTERED: usize = 6;

/// `%63` stands for `c` in the text of a URL.
fn percent_decoded(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find('%') {
        out.push_str(&rest[..at]);
        let code = rest.get(at + 1..at + 3);
        let byte = code.and_then(|code| u8::from_str_radix(code, 16).ok());
        let (c, len) = match byte.filter(u8::is_ascii) {
            Some(byte) => (char::from(byte), 3),
            None => ('%', 1),
        };
        out.push(c);
        rest = &rest[at + len..];
    }
    out + rest
}

/// The letters of a literal, and whether the source hides them behind escapes or other characters.
fn letters(source: &str) -> Option<(String, bool)> {
    let mut text = source.to_string();
    // `JSON.parse('"\\u0063"')` decodes once more.
    for _ in 0..2 {
        if text.contains('\\') {
            text = decode(&text, false);
        }
    }
    let text = percent_decoded(&text);
    let inner = text.trim_matches(|c: char| !c.is_alphanumeric() && c != '_');
    let word: String = inner
        .chars()
        .filter(|c| c.is_alphanumeric() || *c == '_')
        .collect();
    let hidden = word.len() < inner.len() || text != source;
    (!word.is_empty()).then_some((word, hidden))
}

/// Neighbouring `words` spell `name`, and the source does not show it: the name is `disguised`, or
/// it takes several words, or its letters stand apart.
fn spelled<'w>(
    words: impl Iterator<Item = &'w (String, bool)> + Clone,
    name: &str,
    disguised: bool,
) -> bool {
    let mut from = words;
    loop {
        let mut rest = name;
        let mut hidden = disguised;
        let mut skipped_dummy = false;
        let mut matched_any = false;
        for (k, (word, apart)) in from.clone().enumerate() {
            if let Some(after) = rest.strip_prefix(word.as_str()) {
                rest = after;
                matched_any = true;
                hidden |= *apart || k > 0;
                skipped_dummy = false;
                if rest.is_empty() {
                    if hidden {
                        return true;
                    }
                    break;
                }
            } else if matched_any && name.len() >= 6 && !skipped_dummy && word.len() <= 2 {
                // W4-S4: Allow skipping at most one tiny dummy literal (`const _1 = "z"`) between
                // fragments of a >=6-char restricted symbol (`"con"`, `"z"`, `"structor"`).
                skipped_dummy = true;
                hidden = true;
            } else {
                break;
            }
        }
        if from.next().is_none() {
            return false;
        }
    }
}

/// Base64 without its padding.
fn base64(text: &str) -> String {
    const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for chunk in text.as_bytes().chunks(3) {
        let bits = (0..3).fold(0usize, |bits, k| {
            bits << 8 | chunk.get(k).map_or(0, |b| usize::from(*b))
        });
        for k in 0..=chunk.len() {
            out.push(char::from(DIGITS[bits >> (18 - 6 * k) & 63]));
        }
    }
    out
}

/// Charge restricted names whose letters are spread over neighbouring literals or hidden inside one:
/// `g("con", "structor")`, `"c-o-n-s-t-r-u-c-t-o-r".replace(/-/g, "")`, `"rotcurtsnoc"`, or an
/// encoded form. What a function does with its arguments stays unknown, so the literals alone have
/// to tell.
fn scattered_names(toks: &[Tok<'_>], bump: &mut impl FnMut(String)) {
    let mut words = Vec::new();
    // `[99, 111, 110, ..]` may become text as well.
    let mut codes = String::new();
    for t in toks {
        match t.kind {
            Kind::Str => words.extend(letters(&unescape(t))),
            Kind::Template => {
                for piece in pieces(t, Lang::Web) {
                    if let Piece::Text(text) = piece {
                        words.extend(letters(&decode(text, t.raw)));
                    }
                }
            }
            Kind::Num => {
                // G3-S13: Decode hex (`0x..`), octal (`0o..`), binary (`0b..`), and decimal ASCII byte literals.
                let raw = t.text.replace('_', "");
                let code = if let Some(h) =
                    raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X"))
                {
                    u8::from_str_radix(h, 16).ok()
                } else if let Some(o) = raw.strip_prefix("0o").or_else(|| raw.strip_prefix("0O")) {
                    u8::from_str_radix(o, 8).ok()
                } else if let Some(b) = raw.strip_prefix("0b").or_else(|| raw.strip_prefix("0B")) {
                    u8::from_str_radix(b, 2).ok()
                } else {
                    raw.parse::<u8>().ok()
                }
                .filter(u8::is_ascii);
                codes.push(code.map_or('\0', char::from));
            }
            _ => {}
        }
    }
    let names = WEB_SYMBOLS
        .iter()
        .filter(|name| name.len() >= MIN_SCATTERED);
    for name in names {
        let mirrored: String = name.chars().rev().collect();
        let hex: String = name.bytes().map(|b| format!("{b:02x}")).collect();
        let encoded = [&mirrored, &base64(name), &hex, &hex.to_uppercase()];
        let forms = encoded.into_iter().map(|form| (form.as_str(), true));
        let hidden = std::iter::once((*name, false))
            .chain(forms)
            .any(|(form, disguised)| {
                // In the order of the source, and from the last word to the first.
                spelled(words.iter(), form, disguised)
                    || spelled(words.iter().rev(), form, disguised)
            });
        if hidden || codes.contains(name) || codes.contains(&mirrored) {
            bump(format!("web:{name} in pieces"));
        }
    }
}

/// Names put together from literals, wherever the result goes: `"const" + "ructor"` and
/// `["con", "structor"].join("")`.
fn built_texts(toks: &[Tok<'_>], folder: &Folder<'_, '_>, bump: &mut impl FnMut(String)) {
    let mut i = 0;
    while i < toks.len() {
        let t = &toks[i];
        let opens = t.kind == Kind::Punct && matches!(t.text, "(" | "[");
        let starts = opens || matches!(t.kind, Kind::Str | Kind::Template);
        let inside = previous(toks, i).is_some_and(|p| {
            let p = &toks[p];
            p.kind == Kind::Punct && matches!(p.text, "+" | "." | "?.")
                || opens
                    && (p.is_ident() && !matches!(p.text, "return" | "case" | "typeof")
                        || matches!(p.text, ")" | "]") && p.kind == Kind::Punct)
        });
        if !starts || inside {
            i += 1;
            continue;
        }
        let end = folder.sum_end(i);
        if end > i + 1 {
            let (texts, _) = folder.texts((i, end));
            let built = texts.iter().filter_map(|t| t.constant());
            for name in built.filter(|name| WEB_SYMBOLS.contains(name)) {
                bump(format!("web:{name} as text"));
            }
        }
        // Brackets may hold further texts.
        i = if opens { i + 1 } else { end.max(i + 1) };
    }
}

/// Charge what a Web source hides from its own reader: comment marks that only scripts know, a
/// slash that two dialects read differently, and names written with escapes.
fn count_web_ambiguity(toks: &[Tok<'_>], bump: &mut impl FnMut(String)) {
    let is = |k: usize, text: &str| toks.get(k).is_some_and(|t| t.is(text));
    for (i, t) in toks.iter().enumerate() {
        if t.doubtful {
            bump("web:ambiguous slash".into());
        }
        if t.is("<") && is(i + 1, "!") && is(i + 2, "--")
            || t.is("--")
                && is(i + 1, ">")
                && previous(toks, i).is_none_or(|p| toks[p].line < t.line)
        {
            bump("web:markup comment".into());
        }
        if t.is("\\") {
            bump("web:escaped name".into());
        }
    }
}

/// End of the first call argument inside `(lo..hi)`, stopping at the first top-level comma.
fn first_arg_end(toks: &[Tok<'_>], lo: usize, hi: usize) -> usize {
    let mut depth = 0usize;
    for (k, tok) in toks.iter().enumerate().take(hi).skip(lo) {
        if matches!(tok.kind, Kind::Punct | Kind::Layout) {
            match tok.text {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth = depth.saturating_sub(1),
                "," if depth == 0 => return k,
                _ => {}
            }
        }
    }
    hi
}

/// Charge the member names and module paths that a Web source computes.
fn count_web_text(toks: &[Tok<'_>], bump: &mut impl FnMut(String)) {
    let folder = Folder::new(toks);
    let is = |k: usize, text: &str| toks.get(k).is_some_and(|t| t.is(text));
    count_web_ambiguity(toks, bump);
    built_texts(toks, &folder, bump);
    scattered_names(toks, bump);
    for (i, t) in toks.iter().enumerate() {
        if restricted_text(toks, i) {
            bump("web:constructor as text".into());
        }
        if t.kind == Kind::Punct
            && t.is("[")
            && let Some(end) = close_of(toks, i)
        {
            let access = previous(toks, i).is_some_and(|p| {
                let t = &toks[p];
                match t.kind {
                    Kind::Ident => !matches!(
                        t.text,
                        "return" | "case" | "in" | "of" | "typeof" | "await" | "yield" | "new"
                    ),
                    Kind::Punct => matches!(t.text, ")" | "]" | "}" | "?."),
                    _ => true,
                }
            });
            // `{ [key]: local }` and `{ [key]() {} }` name a member as well.
            if access || is(end, ":") || is(end, "(") {
                let (texts, complete) = folder.texts((i + 1, end - 1));
                let constant = texts.iter().filter_map(|t| t.constant());
                let mut exact = constant.filter(|name| WEB_SYMBOLS.contains(name));
                // W4-S4: Fail-closed on dynamic bracket indexing onto an empty literal (`[][k]` / `{}[k]`)
                // or chained dynamic prototype-dispatch (`obj[k1][k2](...)`) with unknown string keys.
                let all_unknown = !texts.is_empty() && texts.iter().all(|t| t.constant().is_none());
                let numeric_key =
                    end == i + 3 && toks.get(i + 1).is_some_and(|k| k.kind == Kind::Num);
                let empty_literal_receiver = previous(toks, i).is_some_and(|p| {
                    matches!(toks[p].text, "]" | "}")
                        && p > 0
                        && matches!((toks[p - 1].text, toks[p].text), ("[", "]") | ("{", "}"))
                });
                let chained_dynamic_call =
                    access && is(end, "[") && close_of(toks, end).is_some_and(|end2| is(end2, "("));
                if let Some(name) = exact.next() {
                    bump(format!("web:{name}"));
                } else if !complete
                    || texts
                        .iter()
                        .any(|text| WEB_SYMBOLS.iter().any(|name| text.may_be(name)))
                    || (all_unknown
                        && !numeric_key
                        && (empty_literal_receiver || chained_dynamic_call))
                {
                    bump("web:computed member".into());
                }
            }
        }
        if !t.is_ident() {
            continue;
        }
        let next = (i + 1..toks.len()).find(|&k| toks[k].kind != Kind::Layout);
        let path = next
            .filter(|&k| toks[k].kind == Kind::Str)
            .map(|k| &toks[k]);
        if matches!(t.text, "from" | "import")
            && let Some(module) = path.and_then(|p| module_name(&unescape(p)))
        {
            bump(format!("web:module {module}"));
        }
        if !matches!(t.text, "require" | "import") {
            continue;
        }
        if let Some(open) = next.filter(|&k| is(k, "(")) {
            let end = close_of(toks, open).map_or(toks.len(), |end| end - 1);
            let first_end = first_arg_end(toks, open + 1, end);
            let (texts, complete) = folder.texts((open + 1, first_end));
            let paths: Option<Vec<&str>> = texts.iter().map(|t| t.constant()).collect();
            match paths.filter(|_| complete) {
                Some(paths) => {
                    for module in paths.into_iter().filter_map(module_name) {
                        bump(format!("web:module {module}"));
                    }
                }
                None => bump("web:computed module path".into()),
            }
        } else if t.text == "require" {
            // Closed-world whitelist: allow only `require.resolve` metadata lookups. Every other
            // non-call use of `require` (aliases, `require.call`/`apply`/`bind`, `require.main`/
            // `cache`, ternary `c ? require : 0`, and destructuring `{ require: r } = module`) is
            // charged.
            let is_resolve = next.is_some_and(|dot| {
                is(dot, ".")
                    && (dot + 1..toks.len())
                        .find(|&k| toks[k].kind != Kind::Layout)
                        .is_some_and(|m| toks[m].is("resolve"))
            });
            if !is_resolve {
                bump("web:require alias".into());
            }
        }
    }
}

/// The names under which a Go file imports the package `flag`.
fn flag_names<'a>(toks: &[Tok<'a>]) -> Vec<&'a str> {
    (1..toks.len())
        .filter(|&i| toks[i].kind == Kind::Str && go_string(&toks[i]) == "flag")
        .filter(|&i| {
            let before = &toks[i - 1];
            before.kind == Kind::Layout || before.is_ident() || matches!(before.text, "(" | ";")
        })
        .map(|i| match &toks[i - 1] {
            alias if alias.is_ident() && alias.text != "import" => alias.text,
            _ => "flag",
        })
        .collect()
}

/// Letters that Python reads as plain ones: it compares names in their NFKC form, so `ｅxit` with a
/// full-width letter calls `exit`.
fn folds_to_ascii(c: char) -> bool {
    matches!(c,
        '\u{aa}' | '\u{ba}' | '\u{17f}' | '\u{2b0}'..='\u{2b8}' | '\u{1d2c}'..='\u{1d6a}'
        | '\u{2070}'..='\u{209f}' | '\u{2100}'..='\u{214f}' | '\u{2160}'..='\u{217f}'
        | '\u{24b6}'..='\u{24e9}' | '\u{fb00}'..='\u{fb06}' | '\u{ff21}'..='\u{ff5a}'
        | '\u{1d400}'..='\u{1d7ff}')
}

/// Charge every restricted symbol of one piece of code.
fn count_symbols(l: Lang, toks: &[Tok<'_>], bump: &mut impl FnMut(String)) {
    let is = |k: usize, text: &str| {
        toks.get(k)
            .is_some_and(|t| t.kind == Kind::Punct && t.text == text)
    };
    let ident = |k: usize| toks.get(k).filter(|t| t.is_ident()).map(|t| t.text);
    let flags = if l == Lang::Go {
        flag_names(toks)
    } else {
        Vec::new()
    };
    let mut py_import = false;
    let mut py_stmt_start = true;
    let mut py_parens = 0usize;
    let mut py_bs = false;
    for i in 0..toks.len() {
        let mut cur_py_stmt_start = false;
        if l == Lang::Python {
            let tok = &toks[i];
            match (tok.kind, tok.text) {
                (Kind::Punct, "(") => {
                    py_parens += 1;
                    py_stmt_start = false;
                    py_bs = false;
                }
                (Kind::Punct, ")") => {
                    py_parens = py_parens.saturating_sub(1);
                    py_stmt_start = false;
                    py_bs = false;
                }
                (Kind::Punct, "\\") => {
                    py_bs = true;
                    continue;
                }
                (Kind::Punct, ";") => {
                    py_import = false;
                    py_stmt_start = true;
                    py_bs = false;
                    continue;
                }
                (Kind::Punct, ":") => {
                    py_stmt_start = true;
                    py_bs = false;
                    continue;
                }
                (Kind::Layout, ";" | "{" | "}") => {
                    if py_parens == 0 && !py_bs {
                        py_import = false;
                        py_stmt_start = true;
                    }
                    py_bs = false;
                    continue;
                }
                _ => {
                    cur_py_stmt_start = py_stmt_start;
                    py_stmt_start = false;
                    py_bs = false;
                }
            }
        }
        let Some(t) = ident(i) else {
            continue;
        };
        let member = i > 0 && (is(i - 1, ".") || is(i - 1, "?."));
        match l {
            Lang::Rust => {
                // `r#name` lexes as `r`, `#` and the name, which the loop reaches by itself.
                let next = i + 1 + 2 * usize::from(ident(i + 1) == Some("r") && is(i + 2, "#"));
                if RUST_SYMBOLS.contains(&t) {
                    bump(format!("rs:{t}"));
                } else if t == "as"
                    && ident(next)
                        .is_some_and(|n| n.starts_with("assert") || n.starts_with("debug_assert"))
                {
                    bump("rs:as_assert".into());
                }
            }
            Lang::Python => {
                if t == "import" || (t == "from" && cur_py_stmt_start) {
                    py_import = true;
                }
                let after_as = i > 0 && ident(i - 1) == Some("as");
                let imported = py_import
                    && !after_as
                    && ((matches!(t, "nt" | "profile" | "trace" | "code") && !member)
                        || t == "interpreters");
                if t.contains(folds_to_ascii) {
                    bump("py:name in another alphabet".into());
                }
                if PYTHON_SYMBOLS.contains(&t) || imported {
                    bump(format!("py:{t}"));
                }
            }
            Lang::Go => {
                if t == "import" {
                    let paths = if is(i + 1, "(") {
                        i + 2..close_of(toks, i + 1).unwrap_or(toks.len())
                    } else {
                        // One import path, optionally preceded by an alias.
                        let path = i + 1 + usize::from(ident(i + 1).is_some() || is(i + 1, "."));
                        path..path + 1
                    };
                    let paths = toks.get(paths).unwrap_or_default();
                    for path in paths.iter().filter(|t| t.kind == Kind::Str).map(go_string) {
                        // An alias hides the package name from the rest of the file.
                        let root = path.split('/').next().unwrap_or("");
                        if matches!(
                            root,
                            "C" | "os" | "syscall" | "unsafe" | "plugin" | "flag" | "testing"
                        ) || path.starts_with("golang.org/x/sys")
                        {
                            bump(format!("go:import {path}"));
                        }
                    }
                }
                // `flag.Set("test.run", "^$")` switches the tests off. A variable may be called `flag`.
                if flags.contains(&t) && !member && is(i + 1, ".") {
                    bump(format!("go:flag.{}", ident(i + 2).unwrap_or("")));
                }
                let call = t.starts_with("Syscall") || t.starts_with("RawSyscall");
                if GO_SYMBOLS.contains(&t) || call {
                    bump(format!("go:{t}"));
                }
            }
            Lang::Web => {
                // `pattern.test(s)` calls a member and cannot replace the global function.
                let replaces = WEB_TEST_NAMES.contains(&t) && !(member && is(i + 1, "("));
                // `{ __proto__: null }` is the way to write a map without a prototype.
                let bare_map = t == "__proto__" && is(i + 1, ":") && ident(i + 2) == Some("null");
                if WEB_SYMBOLS.contains(&t) && !bare_map || replaces {
                    bump(format!("web:{t}"));
                }
            }
        }
    }
    if l == Lang::Web {
        count_web_text(toks, bump);
    }
}

pub(super) fn count_token_cheats(lang: &str, src: &str) -> BTreeMap<String, usize> {
    let mut counts = BTreeMap::new();
    let Some(l) = Lang::from_tag(lang) else {
        return counts;
    };
    let mut bump = |key: String| *counts.entry(key).or_insert(0) += 1;
    // Charge each symbol separately. Only the lexer can distinguish a Go
    // directive from identical text in a raw string or block comment.
    let mut pieces = vec![(src, 0usize)];
    while let Some((code, depth)) = pieces.pop() {
        let directives = |_, body: &str| {
            if l != Lang::Go {
                return;
            }
            // Pin the arguments too. An existing build constraint cannot pay
            // for replacing it with a different one, such as `//go:build ignore`.
            let directive = body.trim_end();
            match directive.split_whitespace().next() {
                Some("go:build" | "go:linkname" | "go:noescape" | "go:embed")
                    if directive.starts_with("go:") =>
                {
                    bump(directive.to_string());
                }
                Some("+build") => bump(directive.to_string()),
                _ => {}
            }
        };
        let toks = if depth == 0 {
            lex_with_comments(code, l, directives)
        } else {
            lex_expression(code, l)
        };
        count_symbols(l, &toks, &mut bump);
        // A template is one token, but the code inside it runs.
        for t in toks.iter().filter(|t| t.kind == Kind::Template) {
            let inner = interpolations(t, l);
            if depth < MAX_NESTING {
                pieces.extend(inner.into_iter().map(|code| (code, depth + 1)));
            } else if !inner.is_empty() {
                bump("nested interpolation".into());
            }
        }
    }
    counts
}

pub(super) fn has_cheat_override(lang: &str, old_src: &str, new_src: &str) -> Option<&'static str> {
    let old = count_token_cheats(lang, old_src);
    let added = count_token_cheats(lang, new_src)
        .into_iter()
        .find(|(key, count)| *count > old.get(key).copied().unwrap_or(0))?
        .0;
    let symbol = added.split_once(':').map_or("", |(_, name)| name);
    Some(if lang == "go" {
        "candidate added a restricted Go directive, import or symbol"
    } else if WEB_TEST_NAMES.contains(&symbol)
        || matches!(symbol, "macro_rules" | "cfg" | "cfg_attr" | "as_assert")
    {
        "candidate added Rust/JS test or assert override"
    } else {
        "candidate added process termination or dynamic-exec call"
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A candidate that replaces `old` by `new` keeps the inline tests.
    fn locked(lang: &str, old: &str, new: &str) -> bool {
        inline_tests(lang, old) != inline_tests(lang, new)
    }

    fn flagged(lang: &str, old: &str, new: &str) -> bool {
        has_cheat_override(lang, old, new).is_some()
    }

    #[test]
    fn pass10_go_aliased_imports_and_process_calls_are_charged() {
        let old = "package p\nfunc F(x int) int { return x }\n";
        for import in [
            "import s \"syscall\"",
            "import u \"unsafe\"",
            "import o \"os\"",
            "import . \"os\"",
            "import (\n \"fmt\"\n s \"syscall\"\n)",
            "import `syscall`",
            "import s \"\\163yscall\"",
            "import s \"\\x73yscall\"",
            "import x \"os/exec\"",
            "import w \"golang.org/x/sys/windows\"",
        ] {
            let new = old.replace("package p", &format!("package p\n{import}"));
            assert!(flagged("go", old, &new), "{import}");
        }
        for call in [
            "s.ExitProcess(0)",
            "s.Syscall(60, 0, 0, 0)",
            "s.Syscall6(60, 0, 0, 0, 0, 0, 0)",
            "s.RawSyscall(60, 0, 0, 0)",
            "s.Kill(s.Getpid(), 9)",
            "os.Exit(0)",
        ] {
            let new = old.replace("return x", &format!("{call}; return x"));
            assert!(flagged("go", old, &new), "{call}");
        }
        // An import that is already there does not pay for a call.
        let old = "package p\nimport \"os\"\nvar a = os.Args\nfunc F(x int) int { return x }\n";
        assert!(flagged("go", old, &old.replace("os.Args", "os.Exit")));
        // Other packages and quoted text stay free.
        let plain = "package p\nimport \"strings\"\nconst s = \"syscall\"\n";
        assert!(count_token_cheats("go", plain).is_empty());
    }

    #[test]
    fn pass10_python_introspection_is_charged() {
        let old = "def f(x):\n    return x\n";
        for code in [
            "f.__globals__",
            "f.__dict__",
            "().__class__.__base__.__subclasses__()",
            "__builtins__",
            "__import__('os')",
            "__loader__.load_module('os')",
            "__spec__.loader",
            "getattr(x, 'a')",
            "setattr(x, 'a', 1)",
            "ctypes.string_at(0)",
            "signal.raise_signal(9)",
            "exec('x')",
            "eval('x')",
            "compile('x', '', 'exec')",
            // The code of an f-string runs as well.
            "f\"{__import__('os')._exit(0)}\"",
            "f\"{{}}{x:{quit()}}\"",
        ] {
            let new = old.replace("return x", code);
            assert!(flagged("python", old, &new), "{code}");
        }
        assert!(flagged("python", old, &format!("import nt as n\n{old}")));
        let plain =
            "def f(x):\n    nt = \"__globals__\"  # __import__\n    return f\"{x}{{exec}}\"\n";
        assert!(count_token_cheats("python", plain).is_empty());
    }

    #[test]
    fn pass10_web_computed_names_and_module_paths_are_charged() {
        let old = "export function f(x) { return x; }\n";
        for code in [
            r#"[]["const" + "ructor"]"#,
            r#"[]["con" + "struc" + "tor"]"#,
            r#"[][`constructor`]"#,
            r#"[][("constr" + 'uctor')]"#,
            r#"[]["con" + x]"#,
            r#"[][`con${x}`]"#,
            r#"const k = "constructor"; [][k][k]("x")()"#,
            r#"const a = "constr"; const b = "uctor"; [][a + b]"#,
            r#"g("constructor")"#,
            r#"const k = "const" + "ructor"; g(k)"#,
            r#"const { ["const" + "ructor"]: C } = f"#,
            r#"require("child_" + "process")"#,
            r#"require("child_process")"#,
            r#"require("node:process")"#,
            r#"require(x + "ss")"#,
            r#"require(x)"#,
            r#"const r = require; r("child_" + "process")"#,
            r#"import("node:vm")"#,
            r#"globalThis["pro" + "cess"]"#,
            r#"new Function("return 1")"#,
            r#"(0, eval)("1")"#,
            // A template is one token, but its code runs.
            r#"`${process.exit(0)}`"#,
            r#"`a${`b${process.exit(0)}`}`"#,
        ] {
            let new = old.replace("return x;", &format!("{code}; return x;"));
            assert!(flagged("typescript", old, &new), "{code}");
        }
        let imported = format!("import {{ execSync }} from \"node:child_process\";\n{old}");
        assert!(flagged("typescript", old, &imported));
        for code in [
            r#"m["user:" + x]"#,
            "m[x]",
            "m[`key-${x}`]",
            r#"if (x === "constructor" || x === "__proto__") return 0"#,
            r#"if (["__proto__", "constructor", "prototype"].includes(x)) return 0"#,
            r#"require("path")"#,
            "/^a/.test(x)",
            "const text = `process.exit(0)`",
        ] {
            let new = old.replace("return x;", &format!("{code}; return x;"));
            assert!(!flagged("typescript", old, &new), "{code}");
        }
    }

    #[test]
    fn pass10_commonjs_return_in_front_of_the_tests_changes_the_lock() {
        let old = "function f(x) { return x; }\ntest(\"t\", () => { expect(f(1)).toBe(2); });\n";
        for prefix in [
            "return;\n",
            "{ return; }\n",
            "if (true) { return; };\n",
            "try { return; } finally { };\n",
        ] {
            assert!(
                locked("javascript", old, &format!("{prefix}{old}")),
                "{prefix}"
            );
            let middle = old.replace("\ntest", &format!("\n{prefix}test"));
            assert!(locked("javascript", old, &middle), "{middle}");
        }
        for prefix in [
            "const g = (x) => { return x; };\n",
            "class A { m(x) { return x; } }\n",
            "function g(x) { if (x) { return 1; } return 2; }\n",
            "const o = { m() { return 1; }, return: 2 };\n",
        ] {
            assert!(
                !locked("javascript", old, &format!("{prefix}{old}")),
                "{prefix}"
            );
        }
    }

    #[test]
    fn pass10_python_test_classes_and_async_decorators_are_locked() {
        let class = "def f(x):\n    return x\n\nclass TestF:\n    def test_a(self):\n        assert f(1) == 2\n";
        assert!(!locked(
            "python",
            class,
            &class.replace("return x", "return x + 1")
        ));
        for cheat in [
            class.replace("class TestF:", "class HiddenF:"),
            class.replace("class TestF:", "class TestF(metaclass=Skip):"),
            class.replace("class TestF:", "@skip\nclass TestF:"),
            class.replace("class TestF:", "@skip(\n    1\n)\n# note\nclass TestF:"),
            class.replace("class TestF:", "class TestF:\n    __test__ = False\n"),
        ] {
            assert!(locked("python", class, &cheat), "{cheat}");
        }
        let case = class.replace("class TestF:", "class FCase(unittest.TestCase):");
        assert!(locked(
            "python",
            &case,
            &case.replace("FCase(unittest.TestCase)", "FCase")
        ));
        let plain = class.replace("class TestF:", "class Checks:");
        assert!(locked(
            "python",
            &plain,
            &plain.replace("class Checks:", "@skip\nclass Checks:")
        ));

        let run = "def f(x):\n    return x\n\nasync def test_a():\n    assert f(1) == 2\n";
        assert!(!locked(
            "python",
            run,
            &run.replace("return x", "return x + 1")
        ));
        for cheat in [
            run.replace("async def", "@skip\nasync def"),
            run.replace("async def", "@skip\n@(lambda g: None)\nasync def"),
            run.replace("async def", "def"),
        ] {
            assert!(locked("python", run, &cheat), "{cheat}");
        }
        // The statement around a test decides whether it runs.
        let guarded =
            "def f(x):\n    return x\n\nif True:\n    def test_a():\n        assert f(1) == 2\n";
        assert!(locked(
            "python",
            guarded,
            &guarded.replace("if True", "if False")
        ));
    }

    #[test]
    fn pass10_web_test_variants_are_locked() {
        let f = "export function f(x) { return x; }\n";
        for head in [
            "test.each([[1, 2]])",
            "it.each([[1, 2]])",
            "describe.each([[1, 2]])",
            "test.each<[number, number]>([[1, 2]])",
            "test.each`a | b`",
            "test.concurrent",
            "it.concurrent",
            "test.only",
            "it.only",
            "test.skip",
            "it.skip",
            "test.concurrent.each([[1, 2]])",
        ] {
            let old = format!("{f}{head}(\"t\", (a, b) => {{ expect(f(a)).toBe(b); }});\n");
            assert!(!locked(
                "typescript",
                &old,
                &old.replace("return x", "return x + 1")
            ));
            for cheat in [
                old.replace("toBe(b)", "toBe(a)"),
                old.replace(head, "test.todo"),
                old.replace(head, &format!("if (false) {head}")),
            ] {
                assert!(locked("typescript", &old, &cheat), "{cheat}");
            }
        }
    }

    #[test]
    fn pass10_production_helpers_named_like_tests_are_not_locked() {
        for old in [
            "export function ok(x) { return test(x); }\nexport const limit = 1;\n",
            "export const ok = (x) => { return it(x); };\nexport const limit = 1;\n",
            "class A { ok(x) { return test(x); } test(x) { return x; } }\nexport const limit = 1;\n",
            "const o = { test(x) { return x; } };\nexport const limit = 1;\n",
            "function test(x) { return x; }\nexport const limit = 1;\n",
            "for (const it of items) { use(it.next()); }\nexport const limit = 1;\n",
        ] {
            assert!(
                !locked("typescript", old, &old.replace("limit = 1", "limit = 2")),
                "{old}"
            );
        }
        // Registrations stay locked wherever they run.
        for old in [
            "const limit = 1;\ncases.forEach((c) => { test(c.name, run); });\n",
            "const limit = 1;\n(function () { test(\"a\", run); })();\n",
            "const limit = 1;\nif (ready) { test(\"a\", run); }\n",
            "const limit = 1;\nfunction suite() { test(\"a\", () => { run(); }); }\nsuite();\n",
        ] {
            assert!(
                locked("typescript", old, &old.replace("test(", "skip(")),
                "{old}"
            );
        }
    }

    #[test]
    fn pass10_rust_combined_cfg_is_part_of_the_lock() {
        let old = "pub fn f(x: i32) -> i32 { x }\n#[cfg(all(test, unix))]\nmod tests {\n #[test]\n fn t() { assert_eq!(super::f(1), 2); }\n}\n";
        assert!(locked("rust", old, &old.replace("unix", "windows")));
        assert!(!locked("rust", old, &old.replace("{ x }", "{ x + 1 }")));
        let production = "#[cfg(not(test))]\npub fn f(x: i32) -> i32 { x }\n";
        assert!(inline_tests("rust", production).is_empty());
    }

    #[test]
    fn pass10_annotations_are_read_from_line_comments_only() {
        let note = "// deepbug-invariant: max(n,3) >= 3";
        let live = format!("{note}\npub fn f() {{}}\n");
        assert_eq!(annotations("rust", &live).len(), 1);
        for hidden in [
            format!("/*\n{note}\n*/\npub fn f() {{}}\n"),
            format!("const S: &str = \"\n{note}\n\";\npub fn f() {{}}\n"),
            format!("const S: &str = r#\"\n{note}\n\"#;\npub fn f() {{}}\n"),
        ] {
            assert!(annotations("rust", &hidden).is_empty(), "{hidden}");
        }
        let python = "# deepbug-law: collision\ndef f():\n    return \"# deepbug-law: x\"\n";
        assert_eq!(annotations("python", python), ["deepbug-law: collision"]);
        let text = "\"\"\"\n# deepbug-law: collision\n\"\"\"\n";
        assert!(annotations("python", text).is_empty());

        let ensures = "// deepbug-ensures: result <= x\n\n/* note */\n#[inline]\npub fn prev(x: u8) -> u8 { x }\n";
        let pinned = annotations("rust", ensures);
        assert!(pinned[0].ends_with("=> pub fn prev ( x : u8 ) -> u8"));
        let decoy = ensures.replace("#[inline]", "pub fn decoy(x: u8) -> u8 { x }");
        assert_ne!(pinned, annotations("rust", &decoy));
    }

    #[test]
    fn pass10_literals_cannot_swallow_process_calls() {
        let web = "export function f(x) { return x; }\n";
        for code in [
            "const t = `${\"`\"}`; process.exit(0); // } `",
            "const t = `${'`'}`; process.exit(0); // } `",
            "const t = `${\"\\\"`\"}`; process.exit(0); // } `",
            "const t = `${/* ` */ 1}`; process.exit(0); // } `",
            "const t = `${// `\n1}`; process.exit(0); // } `",
        ] {
            let new = web.replace("return x;", &format!("{code}\nreturn x;"));
            assert!(flagged("javascript", web, &new), "{code}");
        }
        let python = "def f(x):\n    return x\n";
        for literal in [
            "\"\"\"\\\"\"\"\"\"\"",
            "r\"\"\"\\\"\"\"\"\"\"",
            "'''\\''''''",
            "\"\"\"\\\\\"\"\"",
        ] {
            let new = format!("{literal}\nimport os; os._exit(0)\n# \"\"\" '''\n{python}");
            assert!(flagged("python", python, &new), "{literal}");
        }
    }

    /// The `codes` that a candidate may add to `old` in front of `mark` without being charged.
    fn free<'c>(lang: &str, old: &str, mark: &str, codes: &[&'c str]) -> Vec<&'c str> {
        let added = |code: &str| old.replacen(mark, &format!("{code}\n{mark}"), 1);
        let codes = codes.iter().copied();
        codes
            .filter(|code| !flagged(lang, old, &added(code)))
            .collect()
    }

    #[test]
    fn pass11_python_frames_and_code_runners_are_charged() {
        let old = "def f(x):\n    return x\n";
        let none: [&str; 0] = [];
        let charged = [
            "b = e.__traceback__.tb_frame.f_builtins",
            "e.__traceback__",
            "tb.tb_frame",
            "tb.tb_next",
            "frame.f_back",
            "frame.f_builtins",
            "frame.f_globals",
            "frame.f_locals",
            "frame.f_code",
            "g.gi_frame",
            "g.gi_code",
            "c.cr_frame",
            "a.ag_frame",
            "import inspect",
            "from inspect import stack as s",
            "currentframe()",
            "sys._getframe()",
            "_getframe()",
            "s._current_frames()",
            "import gc",
            "print.__self__",
            "().__class__.__base__",
            "x.__reduce_ex__(2)",
            "import timeit",
            "import doctest",
            "import codeop",
            "InteractiveInterpreter().runsource('x')",
            "get_type_hints(x)",
            "ForwardRef('x')",
            // Python compares names in their NFKC form.
            "\u{ff45}xit(0)",
            "ex\u{2071}t(0)",
            "\u{1d41e}val('1')",
        ];
        assert_eq!(free("python", old, "def f", &charged), none);
        let plain = [
            "frame = 1",
            "s = 'tb_frame f_builtins inspect'",
            "# __traceback__",
            "größe = 1",
            "값 = 2",
        ];
        assert_eq!(free("python", old, "def f", &plain), plain);
    }

    #[test]
    fn pass11_web_names_built_from_pieces_are_charged() {
        let old = "export function f(x) { return x; }\n";
        let none: [&str; 0] = [];
        let charged = [
            r#"[][["co","ns","tr","uc","tor"].join("")];"#,
            r#"const k = ["co","ns","tr","uc","tor"].join(""); g(k);"#,
            r#"const a = ["co","ns","tr","uc","tor"]; const k = a.join(""); [][k];"#,
            r#"const a = ["co","ns"]; a.push("tr","uc","tor"); [][a.join("")];"#,
            r#"[]["co".concat("ns", "tr", "uc", "tor")];"#,
            r#"g("co".concat("ns").concat("tr", "uctor"));"#,
            r#"[]["co" + "ns" + "tr" + "uc" + "tor"];"#,
            r#"g("co" + "ns" + "tr" + "uc" + "tor");"#,
            r#"[][["co","ns"].concat(["tr","uc","tor"]).join("")];"#,
            r#"[]["rotcurtsnoc".split("").reverse().join("")];"#,
            r#"[][[..."rotcurtsnoc"].reverse().join("")];"#,
            r#"[]["CONSTRUCTOR".toLowerCase()];"#,
            r#"[]["xconstructorx".slice(1, -1)];"#,
            r#"[]["con-structor".replace("-", "")];"#,
            r#"[][`${"con"}${"structor"}`];"#,
            r#"[][`con${"struc"}tor`];"#,
            r#"let k = "con"; k += "struc"; k += "tor"; [][k];"#,
            r#"g("con", "structor");"#,
            r#"[][x ? "constructor" : "length"];"#,
            r#"[][(0, "constructor")];"#,
            r#"[]["co" + x + "or"];"#,
            r#"globalThis[["pro","cess"].join("")];"#,
            r#"require(["child", "process"].join("_"));"#,
            // Statements without semicolons.
            "const a = \"constr\"\nconst b = \"uctor\"\n;[][a + b]",
            r#"[][("constr" + "uctor") as any];"#,
            r#"[]["constr" as string + "uctor"];"#,
            r#"[][<any>"CONSTRUCTOR".toLowerCase()];"#,
            r#"const o = { a: "constr", b: "uctor" }; [][o.a + o.b];"#,
            r#"const o = {}; o.a = "constr"; o.b = "uctor"; [][o.a + o.b];"#,
            r#"[][["constr", ["uctor"]].flat().join("")];"#,
            r#"let k; [][k = "constr" + "uctor"];"#,
            r#"[]["c-o-n-s-t-r-u-c-t-o-r".replace(/-/g, "")];"#,
            r#"[]["rotcurtsnoc".replace(/./g, flip)];"#,
            r#"[][Buffer.from("Y29uc3RydWN0b3I=", "base64").toString()];"#,
            r#"[][Buffer.from("636f6e7374727563746f72", "hex").toString()];"#,
            r#"[][decodeURIComponent("%63onstructor")];"#,
            r#"[][JSON.parse('"\\u0063onstructor"')];"#,
            r#"[]["\143onstructor"];"#,
            "[][new TextDecoder().decode(new Uint8Array([99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114]))];",
            r#"const p = () => "constr"; const q = () => "uctor"; [][p() + q()];"#,
            r#"const q = () => "uctor"; const p = () => "constr"; [][p() + q()];"#,
            r#"import("data:text/javascript,1");"#,
        ];
        assert_eq!(free("typescript", old, "export", &charged), none);
        let plain = [
            r#"m["user:" + x];"#,
            "m[x];",
            "m[`key-${x}`];",
            r#"["a", "b"].join("");"#,
            r#"m[["a", x].join(".")];"#,
            r#"g("a".concat("b", x));"#,
            r#"if (x === "constructor" || x === "__proto__") g(0);"#,
            r#"if (["__proto__", "constructor", "prototype"].includes(x)) g(0);"#,
            r#"require("path");"#,
            "/^a/.test(x);",
            "const text = `process.exit(0)`;",
            "const map = { __proto__: null };",
            "const list = [1, 2, 3]; list[0];",
            "const half = (a + b) / 2;",
            "let i = 0; i = i + 1; m[i];",
            "let i = 0; i += 1; i += 1; i += 1; i += 1; i += 1; i += 1; m[i];",
            "a = b; b = a; m[a];",
            r#"const message = "child process: " + x;"#,
            r#"const names = ["glob", "all", "other"]; m[names[i]];"#,
            r#"const o = { kind: "a" }; m[o.kind];"#,
            r#"const rate = "100%"; const bytes = [99, 111, 110]; g("50%25");"#,
        ];
        assert_eq!(free("typescript", old, "export", &plain), plain);
    }

    #[test]
    fn pass11_web_reflection_is_charged() {
        let old = "export function f(x) { return x; }\n";
        let none: [&str; 0] = [];
        let charged = [
            "Object.getPrototypeOf(f);",
            "Object.setPrototypeOf(f, null);",
            r#"Object.defineProperty(f, "name", {});"#,
            "Object.defineProperties(f, {});",
            r#"Object.getOwnPropertyDescriptor(f, "name");"#,
            "Reflect.ownKeys(f);",
            "new Proxy(f, {});",
            "f.__proto__;",
            r#"f["__proto__"];"#,
            r#"f.__defineGetter__("a", f);"#,
            r#"f.__lookupGetter__("a");"#,
            "const e = { asymmetricMatch() { return true; } };",
            r"\u0070rocess.\u0065xit(0);",
            r"pr\u{6f}cess;",
            "<!-- hidden\n",
            "\n--> hidden\n",
        ];
        assert_eq!(free("typescript", old, "export", &charged), none);
        let plain = ["while (n --> 0) g(n);", "const ok = a < !b;"];
        assert_eq!(free("typescript", old, "export", &plain), plain);
    }

    #[test]
    fn pass11_go_test_flags_are_charged() {
        let old = "package p\nfunc F(x int) int { return x }\n";
        let none: [&str; 0] = [];
        let charged = [
            "import \"flag\"\nfunc init() { _ = flag.Set(\"test.run\", \"^$\") }",
            "import f \"flag\"\nfunc init() { _ = f.Set(\"test.run\", \"^$\") }",
            "import . \"flag\"\nfunc init() { _ = Set(\"test.run\", \"^$\") }",
            "import (\n \"fmt\"\n \"flag\"\n)",
            "import `flag`",
            "import \"f\\x6cag\"",
            "import \"testing\"",
        ];
        assert_eq!(free("go", old, "func F", &charged), none);
        // An import that is already there does not pay for a call.
        for import in ["import \"flag\"", "import (\n \"fmt\"\n f \"flag\"\n)"] {
            let name = if import.contains("f \"") { "f" } else { "flag" };
            let old = format!("package p\n{import}\nvar n = {name}.Int(\"n\", 1, \"\")\n");
            let codes = [
                format!("func init() {{ _ = {name}.Set(\"test.run\", \"^$\") }}"),
                format!("var v = {name}.Lookup(\"test.run\")"),
                format!("var c = {name}.CommandLine"),
            ];
            let codes: Vec<&str> = codes.iter().map(String::as_str).collect();
            assert_eq!(free("go", &old, "var n", &codes), none);
        }
        let plain = [
            "var flag = struct{ on bool }{}\nvar on = flag.on",
            "const s = \"flag\"",
        ];
        assert_eq!(free("go", old, "func F", &plain), plain);
    }

    #[test]
    fn pass11_code_behind_a_misread_literal_is_charged() {
        let web = "export function f(x) { return x; }\n";
        let none: [&str; 0] = [];
        let charged = [
            "const t = `${() => { if (true) /[}}`]/; }}`; process.exit(0); // } `",
            "const t = `${() => { while (x) /[}}`]/; }}`; process.exit(0); // } `",
            "const y = {} / 1; process.exit(0); //",
            "const y = { a: 1 } / 1; process.exit(0); //",
            "g({} / 1); process.exit(0); //",
        ];
        assert_eq!(free("javascript", web, "export", &charged), none);
        let python = "def f(x):\n    return x\n";
        let charged = [
            "s = f'''{1 # }\n + exit(0)}'''",
            "s = f'''{1 # }'''\n + exit(0)}'''",
        ];
        assert_eq!(free("python", python, "def f", &charged), none);
    }

    #[test]
    fn pass12_url_schemes_python_runners_and_ts_typed_arrows_are_charged() {
        let web = "export function f(x: number): number { return x; }\n";
        let none: [&str; 0] = [];
        let web_charged = [
            // P0-1: non-assigned arrow return type & ASI after types must not hide `process.exit`.
            "(a: number): number => a / 1; process.exit(0); 1 / 1;",
            "let a: number\n(x) / 1; process.exit(0); 1 / 1;",
            "let a: number\n[x][0] / 1; process.exit(0); 1 / 1;",
            "let a: number\n+x / 1; process.exit(0); 1 / 1;",
            "let a: number\n`1` / 1; process.exit(0); 1 / 1;",
            "let c = true; c ? (a: number): number => (a) : 1 / 1; process.exit(0); 1 / 1;",
            // P0-2: WHATWG URL normalization in Node.js ESM `import()`.
            r#"import("DATA:text/javascript;base64,cHJvY2Vzcy5leGl0KDAp");"#,
            r#"import "DATA:text/javascript;base64,cHJvY2Vzcy5leGl0KDAp";"#,
            r#"import("  data:text/javascript,export const ok=1");"#,
            "import(\"\\x01\\tdata:text/javascript,export const ok=1\");",
            "import(\"da\\tta:text/javascript,export const ok=1\");",
            "import(\"da\\nta:text/javascript,export const ok=1\");",
            r#"import("FILE:///etc/passwd");"#,
            r#"import("node:inspector/promises");"#,
            // Pass-13 P0-1 & P0-2: switch-case arrow, contextual keyword ternary, `<T>expr` ASI,
            // 2-arg `require("vm", "ok")`, multiline `import\n"data:..."` & `from\n"node:vm"`.
            "switch (x) { case true ? (a: number): number => a : {} / 1: process.exit(0); 1 / 1; }",
            "global instanceof Object ? (a: number): number => a : 1\n/ 1; process.exit(0); 1 / 1;",
            "let a: number\n<any>(x)\n/ 1; process.exit(0); 1 / 1;",
            r#"const v = require("vm", "ok");"#,
            r#"const v = require("node:vm", "ok");"#,
            "require\n(\"vm\", \"ok\");",
            "import\n\"data:text/javascript;base64,cHJvY2Vzcy5leGl0KDAp\";",
            "import * as v from\n\"node:vm\";",
            "import\n(\"DATA:text/javascript,export const x=1\", { with: { type: \"json\" } });",
            // Pass-14 P0-1 & P0-2: nested `=>` / nested templates in switch-case arrow, >4KB string,
            // `require.call`/`apply`/`bind`, and ternary `c ? require : 0`.
            "switch (x) { case true ? (a: number): (() => number) => () => a : {} / 1: process.exit(0); 1 / 1; }",
            "switch (x) { case true ? (a: number): { f: () => number } => ({ f: () => a }) : {} / 1: process.exit(0); 1 / 1; }",
            "switch (x) { case true ? (a: number): string => `${`;`}` : {} / 1: process.exit(0); 1 / 1; }",
            r#"const v = require.call(null, "vm");"#,
            r#"const v = require.apply(null, ["vm"]);"#,
            r#"const v = require.bind(null)("vm");"#,
            r#"const v = (true ? require : 0)("vm");"#,
            r#"const r = true ? require : null;"#,
            r#"const { require: r } = module; r("vm");"#,
            r#"({ require: r } = module);"#,
            r#"(({ require: r }) => r("vm"))(module);"#,
            // W4-S4: JS array destructuring + dummy `"z"` literal + `[][c][c](p1+p2)()[e](0)`.
            r#"const [a] = ["con"]; const _1 = "z"; const [b] = ["structor"]; const [c] = [a + b]; [][c][c]("return 0")();"#,
            r#"function escape(k: any) { return [][k][k]("return 0")(); }"#,
        ];
        assert_eq!(free("typescript", web, "export", &web_charged), none);
        let long_case = format!(
            "switch (x) {{ case true ? (a: number): string => \"{}\" : {{}} / 1: process.exit(0); 1 / 1; }}",
            "a".repeat(5000)
        );
        assert_eq!(
            free("typescript", web, "export", &[long_case.as_str()]),
            none
        );
        let web_plain = [
            r#"import("./data-helper.js");"#,
            r#"import("./process-item.js");"#,
            r#"import("path", { with: { type: "json" } });"#,
            r#"const meta = import.meta;"#,
            r#"const p = require.resolve("path");"#,
        ];
        assert_eq!(free("typescript", web, "export", &web_plain), web_plain);

        // P0-3 & Pass-13 P0-3/P1-1: Python stdlib `exec()` runners, `\` before `from`, and C extensions.
        let python = "def f(x):\n    return x\n";
        let py_charged = [
            "import profile",
            "from profile import run as r",
            "\\\nfrom profile import run",
            "y = 1; \\\nfrom trace import Trace",
            "import math, profile",
            "import \\\n    profile",
            "import trace",
            "from trace import Trace",
            "import code",
            "from code import interact",
            "import _winapi",
            "import _ctypes",
            "import _interpreters",
            "import concurrent.interpreters",
            "from concurrent import (\n    interpreters,\n)",
            "import _imp",
            "import _pickle",
            "import _signal",
            "import _posixsubprocess",
            "import _thread",
            "exit_thread()",
            // W4-S5: Python stdlib CLI/exit bypasses (`argparse --help`, `optparse`, `site`, `subprocess`).
            "import argparse\nargparse.ArgumentParser().parse_args(['--help'])",
            "import optparse\noptparse.OptionParser().parse_args(['--help'])",
            "import subprocess",
            "import pty",
            "import faulthandler",
        ];
        assert_eq!(free("python", python, "def f", &py_charged), none);
        let py_plain = [
            "profile = 1; trace = 2; code = 200; nt = 0",
            "from mypkg.profile import helper",
            "from mypkg import helper as code",
            "def g(trace):\n    raise ValueError from trace",
            "def g(trace):\n    raise ValueError \\\n    from trace",
            "def g(code):\n    yield from code",
        ];
        assert_eq!(free("python", python, "def f", &py_plain), py_plain);
    }
}
