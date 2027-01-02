//! Syntactic facts about a token range: where control can leave it and what it can write.
//!
//! The replay executes only the constructs it models. Everything it skips is summarised here, and
//! every summary errs towards "may leave" and "may write". An unknown macro may return, a method
//! that is not known to be read-only may mutate its receiver, and a captured variable may change
//! whenever its closure runs.

use std::collections::{HashMap, HashSet};

use crate::symbolic::lex::{Kind, Lang, close_of, interpolations, lex_expression};
use crate::symbolic::module::{Module, split_commas};

pub type Range = (usize, usize);

pub fn block_open(m: &Module<'_>, from: usize) -> Option<usize> {
    let mut i = from;
    // Only genuine Go control headers can span a statement separator.
    let mut separators = match (m.lang, m.text(from.wrapping_sub(1))) {
        (Lang::Go, "for") => 2,
        (Lang::Go, "if" | "switch") => 1,
        _ => 0,
    };
    while i < m.toks.len() {
        match m.text(i) {
            "{" if m.lang != Lang::Python || m.toks[i].kind == Kind::Layout => return Some(i),
            "(" | "[" | "{" => i = close_of(&m.toks, i)?,
            "}" | ")" | "]" => return None,
            ";" if separators > 0 => {
                separators -= 1;
                i += 1;
            }
            ";" => return None,
            _ => i += 1,
        }
    }
    None
}

pub fn statement_end(m: &Module<'_>, from: usize, hi: usize) -> usize {
    let mut i = from;
    while i < hi {
        match m.text(i) {
            ";" => return i,
            "(" | "[" | "{" => i = close_of(&m.toks, i).unwrap_or(hi),
            _ => i += 1,
        }
    }
    hi
}

/// End of an expression that is not wrapped in brackets: a separator or an unmatched closer.
fn expression_end(m: &Module<'_>, from: usize, hi: usize) -> usize {
    let mut i = from;
    while i < hi {
        match m.text(i) {
            ";" | "," | ")" | "]" | "}" => return i,
            "(" | "[" | "{" => i = close_of(&m.toks, i).unwrap_or(hi),
            _ => i += 1,
        }
    }
    hi
}

/// First top-level token in `r` that satisfies `test`.
pub fn top_level(m: &Module<'_>, r: Range, test: impl Fn(&str) -> bool) -> Option<usize> {
    let mut i = r.0;
    while i < r.1 {
        let t = m.text(i);
        if test(t) {
            return Some(i);
        }
        i = match t {
            "(" | "[" | "{" => close_of(&m.toks, i).unwrap_or(r.1),
            _ => i + 1,
        };
    }
    None
}

pub fn declaration_modifier(lang: Lang, word: &str) -> bool {
    matches!(
        (lang, word),
        (Lang::Rust, "let" | "mut" | "ref" | "const")
            | (Lang::Go, "var" | "const")
            | (Lang::Web, "let" | "var" | "const")
    )
}

/// Return the operator and first RHS token. Shift assignments are combined
/// only in expression position, never while consuming an annotation.
pub fn assignment_at<'a>(m: &Module<'a>, i: usize, hi: usize) -> Option<(&'a str, usize)> {
    if i >= hi {
        return None;
    }
    let op = m.text(i);
    match op {
        "=" | ":=" | "+=" | "-=" | "*=" | "/=" | "%=" | "|=" | "&=" | "^=" | "<<=" | "&&="
        | "||=" | "??=" | "**=" | "//=" | "&^=" | "@=" => Some((op, i + 1)),
        ">" if i + 2 < hi && m.text(i + 1) == ">" => match m.text(i + 2) {
            "=" => Some((">>=", i + 3)),
            ">" if m.lang == Lang::Web && i + 3 < hi && m.text(i + 3) == "=" => {
                Some((">>>=", i + 4))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Names whose storage is written. Index expressions and member selectors
/// are reads, while a renamed binding inside a pattern is a real target.
pub fn target_names<'a>(m: &Module<'a>, (lo, hi): Range) -> Vec<&'a str> {
    let mut names = Vec::new();
    let mut i = lo;
    while i < hi {
        let prev = m.text(i.wrapping_sub(1));
        if m.text(i) == "[" && i > lo && (m.ident(i - 1).is_some() || prev == "]") {
            i = close_of(&m.toks, i).unwrap_or(hi);
            continue;
        }
        if let Some(n) = m.ident(i)
            && !matches!(prev, "." | "?." | "::")
            && n != "_"
            && !declaration_modifier(m.lang, n)
            && !(i + 1 < hi && matches!(m.text(i + 1), ":" | "{" | "(" | "::"))
        {
            names.push(n);
        }
        i += 1;
    }
    names
}

/// Calls that mutate their receiver in every language that has them.
fn known_mutator(name: &str) -> bool {
    matches!(
        name,
        "push"
            | "append"
            | "extend"
            | "insert"
            | "add"
            | "push_str"
            | "retain"
            | "truncate"
            | "clear"
            | "pop"
            | "update"
            | "remove"
            | "unshift"
            | "set"
    )
}

/// A write may end after sibling targets and nested patterns. Walk complete
/// bracket groups so arbitrary index expressions cannot hide a later '='.
pub fn writes(m: &Module<'_>, i: usize, hi: usize) -> bool {
    if i >= hi || matches!(m.text(i.wrapping_sub(1)), "." | "?.") {
        return false;
    }
    let next = m.text(i + 1);
    if matches!(next, "++" | "--") || matches!(m.text(i.wrapping_sub(1)), "++" | "--") {
        return true;
    }
    // A call whose arguments are still being evaluated has changed nothing yet.
    let called = i + 3 < hi || m.text(i + 3) != "(";
    if next == "." && known_mutator(m.text(i + 2)) && called || borrows_mutably(m, i) {
        return true;
    }
    let mut k = i + 1;
    while k < hi {
        if assignment_at(m, k, hi).is_some() {
            return true;
        }
        match m.text(k) {
            "in" | "of" => {
                return (0..i)
                    .rev()
                    .take_while(|&j| !matches!(m.text(j), ";" | "}" | "=" | "if" | "return"))
                    .any(|j| m.text(j) == "for");
            }
            "[" => k = close_of(&m.toks, k).unwrap_or(hi),
            // `...rest`, `..` and `x @ pattern` stay inside the same pattern.
            "," | ")" | "]" | "}" | "." | "_" | "*" | "&" | ":" | "..." | ".." | "@" => k += 1,
            "(" | "{" if k > i + 1 && matches!(m.text(k - 1), "," | ":" | "...") => {
                k = close_of(&m.toks, k).unwrap_or(hi);
            }
            _ if m.ident(k).is_some()
                && matches!(
                    m.text(k - 1),
                    "," | "." | ":" | "*" | "&" | "mut" | "ref" | "..." | "@"
                ) =>
            {
                k += 1
            }
            _ => return false,
        }
    }
    false
}

/// True when the token at `i` begins an operand, so that `&x`, `|x|` and `||` are prefix forms.
fn starts_operand(m: &Module<'_>, i: usize) -> bool {
    let Some(prev) = i.checked_sub(1).and_then(|k| m.toks.get(k)) else {
        return true;
    };
    match prev.kind {
        Kind::Num | Kind::Str | Kind::Template | Kind::Regex | Kind::Char => false,
        Kind::Ident => matches!(
            prev.text,
            "return"
                | "move"
                | "else"
                | "in"
                | "match"
                | "if"
                | "while"
                | "async"
                | "break"
                | "static"
                | "case"
                | "range"
                | "go"
                | "defer"
        ),
        _ => !matches!(prev.text, ")" | "]" | "?" | ">"),
    }
}

/// `&mut x` in Rust, including `&mut x.field`, and `&x` in Go: from here on `x` can change through
/// another name.
fn borrows_mutably(m: &Module<'_>, i: usize) -> bool {
    match m.lang {
        Lang::Rust => {
            m.text(i.wrapping_sub(1)) == "mut" && matches!(m.text(i.wrapping_sub(2)), "&" | "&&")
        }
        // `&T{..}` allocates a value and borrows no variable.
        Lang::Go => {
            i > 0 && m.text(i - 1) == "&" && starts_operand(m, i - 1) && m.text(i + 1) != "{"
        }
        _ => false,
    }
}

/// Methods that leave their receiver unchanged. Everything else may mutate it.
fn read_only_method(name: &str, lang: Lang) -> bool {
    let shared = matches!(
        name,
        "len"
            | "length"
            | "size"
            | "count"
            | "get"
            | "first"
            | "last"
            | "contains"
            | "includes"
            | "has"
            | "chars"
            | "bytes"
            | "starts_with"
            | "ends_with"
            | "startswith"
            | "endswith"
            | "startsWith"
            | "endsWith"
            | "rfind"
            | "index"
            | "indexOf"
            | "lastIndexOf"
            | "join"
            | "split"
            | "trim"
            | "strip"
            | "lower"
            | "upper"
            | "toLowerCase"
            | "toUpperCase"
            | "toString"
            | "format"
            | "keys"
            | "values"
            | "items"
            | "entries"
            | "copy"
            | "clone"
            | "map"
            | "filter"
            | "iter"
            | "max"
            | "min"
            | "sum"
            | "abs"
            | "concat"
    );
    shared
        || match lang {
            Lang::Rust => {
                // S-05 / N-02: Any `*_mut*` method, `split_off`/`split_to`, or `&mut self` iterator
                // advancement method (`nth`, `find`, `position`, `fold`, `any`, `all`, `for_each`)
                // mutates the receiver in place — use closed exact immutable whitelists only.
                if name.contains("_mut") {
                    return false;
                }
                let prefix = |p: &str| name.starts_with(p);
                (prefix("is_") || prefix("to_") || prefix("into_") || prefix("try_into"))
                    || prefix("checked_")
                    || prefix("saturating_")
                    || prefix("wrapping_")
                    || prefix("overflowing_")
                    || (prefix("unwrap") || prefix("expect"))
                    || prefix("binary_search")
                    || matches!(
                        name,
                        "as_str"
                            | "as_bytes"
                            | "as_slice"
                            | "as_ref"
                            | "as_deref"
                            | "as_path"
                            | "as_os_str"
                            | "as_ptr"
                            | "split"
                            | "rsplit"
                            | "splitn"
                            | "rsplitn"
                            | "split_once"
                            | "rsplit_once"
                            | "split_at"
                            | "split_whitespace"
                            | "split_ascii_whitespace"
                            | "split_inclusive"
                            | "split_terminator"
                            | "rsplit_terminator"
                            | "trim"
                            | "trim_start"
                            | "trim_end"
                            | "trim_matches"
                            | "trim_start_matches"
                            | "trim_end_matches"
                            | "trim_ascii"
                            | "trim_ascii_start"
                            | "trim_ascii_end"
                            | "into"
                            | "cloned"
                            | "copied"
                            | "contains_key"
                            | "char_indices"
                            | "lines"
                            | "windows"
                            | "chunks"
                            | "repeat"
                            | "enumerate"
                            | "rev"
                            | "zip"
                            | "skip"
                            | "collect"
                            | "filter_map"
                            | "flat_map"
                            | "and_then"
                            | "map_or"
                            | "map_or_else"
                            | "map_err"
                            | "ok"
                            | "err"
                            | "ok_or"
                            | "ok_or_else"
                            | "or"
                            | "or_else"
                            | "clamp"
                            | "pow"
                            | "powi"
                            | "powf"
                            | "sqrt"
                            | "floor"
                            | "ceil"
                            | "round"
                            | "trunc"
                            | "fract"
                            | "exp"
                            | "ln"
                            | "log2"
                            | "log10"
                            | "signum"
                            | "mul_add"
                            | "cmp"
                            | "partial_cmp"
                            | "total_cmp"
                            | "eq"
                            | "ne"
                            | "lt"
                            | "le"
                            | "gt"
                            | "ge"
                            | "abs_diff"
                            | "rem_euclid"
                            | "div_euclid"
                            | "div_ceil"
                            | "count_ones"
                            | "count_zeros"
                            | "leading_zeros"
                            | "trailing_zeros"
                            | "floor_char_boundary"
                            | "ceil_char_boundary"
                            | "borrow"
                            | "display"
                    )
            }
            Lang::Python => matches!(
                name,
                "find"
                    | "isascii"
                    | "isdigit"
                    | "isalpha"
                    | "isspace"
                    | "rstrip"
                    | "lstrip"
                    | "encode"
                    | "decode"
                    | "splitlines"
                    | "issubset"
                    | "issuperset"
                    | "isdisjoint"
                    | "union"
                    | "intersection"
                    | "difference"
                    | "title"
                    | "replace"
            ),
            Lang::Web => matches!(
                name,
                "forEach"
                    | "reduce"
                    | "some"
                    | "every"
                    | "findIndex"
                    | "flat"
                    | "flatMap"
                    | "slice"
                    | "at"
                    | "charAt"
                    | "charCodeAt"
                    | "codePointAt"
                    | "toFixed"
                    | "replace"
                    | "replaceAll"
                    | "match"
                    | "test"
                    | "hasOwnProperty"
            ),
            Lang::Go => matches!(name, "Len" | "String" | "Error"),
        }
}

/// Functions that do not mutate a container passed to them.
fn read_only_function(name: &str, lang: Lang) -> bool {
    match lang {
        Lang::Python => matches!(
            name,
            "len"
                | "sum"
                | "fsum"
                | "min"
                | "max"
                | "sorted"
                | "reversed"
                | "list"
                | "tuple"
                | "set"
                | "frozenset"
                | "dict"
                | "str"
                | "repr"
                | "print"
                | "enumerate"
                | "zip"
                | "any"
                | "all"
                | "isinstance"
                | "type"
                | "id"
                | "bool"
                | "int"
                | "float"
                | "abs"
                | "round"
                | "range"
                | "iter"
                | "callable"
                | "hasattr"
                | "deepcopy"
                | "copy"
                | "Counter"
                | "dumps"
                | "debug"
                | "info"
                | "warning"
                | "error"
        ),
        Lang::Web => matches!(
            name,
            "String"
                | "Number"
                | "Boolean"
                | "isArray"
                | "keys"
                | "values"
                | "entries"
                | "from"
                | "stringify"
                | "freeze"
                | "log"
                | "debug"
                | "info"
                | "warn"
                | "error"
                | "hasOwn"
        ),
        Lang::Go => matches!(
            name,
            "len"
                | "cap"
                | "append"
                | "string"
                | "Println"
                | "Printf"
                | "Print"
                | "Sprintf"
                | "Sprint"
                | "Errorf"
                | "Len"
        ),
        Lang::Rust => matches!(name, "Some" | "Ok" | "Err" | "drop"),
    }
}

/// A method that is not known to be read-only is called on the object named at `i` or on one of its
/// fields. Whether the value is mutable at all is for the caller to decide.
pub fn calls_mutator(m: &Module<'_>, i: usize, hi: usize) -> bool {
    if matches!(m.text(i.wrapping_sub(1)), "." | "?." | "::") {
        return false;
    }
    let mut j = i + 1;
    while j + 1 < hi && matches!(m.text(j), "." | "?.") {
        let name = m.text(j + 1);
        let mut open = j + 2;
        if m.text(open) == "::" {
            while open < hi && m.text(open) != "(" {
                open += 1;
            }
        }
        // A call whose arguments are still being evaluated has changed nothing yet.
        if open < hi && m.text(open) == "(" {
            return !read_only_method(name, m.lang);
        }
        j += 2;
    }
    false
}

/// The object named at `i` is handed to a callee that may change it, or stored where others reach it.
pub fn passed_on(m: &Module<'_>, i: usize) -> bool {
    if matches!(m.text(i.wrapping_sub(1)), "." | "?." | "::")
        || !matches!(m.text(i + 1), ")" | "," | "]" | "}")
    {
        return false;
    }
    let mut depth = 0i32;
    for k in (0..i).rev() {
        match m.text(k) {
            ")" | "]" | "}" => depth += 1,
            "(" if depth == 0 => {
                // `write!(out, ..)` changes its first argument.
                if m.text(k.wrapping_sub(1)) == "!" {
                    return k + 1 == i && matches!(m.text(k.wrapping_sub(2)), "write" | "writeln");
                }
                let Some(callee) = k.checked_sub(1).and_then(|c| m.ident(c)) else {
                    // `make()(xs)` and `table[k](xs)` are calls as well.
                    return matches!(m.text(k.wrapping_sub(1)), ")" | "]");
                };
                let keyword = matches!(
                    callee,
                    "if" | "for"
                        | "while"
                        | "switch"
                        | "match"
                        | "catch"
                        | "return"
                        | "and"
                        | "or"
                        | "not"
                        | "in"
                        | "is"
                        | "else"
                        | "elif"
                        | "assert"
                        | "yield"
                        | "await"
                        | "typeof"
                        | "case"
                );
                let method = m.text(k.wrapping_sub(2)) == ".";
                // N-03: Only free builtins (or explicit `Object.<fn>`) are read-only;
                // `evil.keys(m)` is a method on an unknown receiver and must NOT be trusted!
                let web_object_ro = method
                    && m.lang == Lang::Web
                    && m.text(k.wrapping_sub(3)) == "Object"
                    && matches!(
                        callee,
                        "hasOwn" | "keys" | "values" | "entries" | "freeze" | "isArray"
                    );
                return !(keyword
                    || (!method && read_only_function(callee, m.lang))
                    || web_object_ro
                    || method && compares(callee));
            }
            // Stored inside another container, from where anything can reach it.
            "[" | "{" if depth == 0 => {
                return m.toks[k].kind == Kind::Punct && starts_operand(m, k);
            }
            "(" | "[" | "{" => depth -= 1,
            ";" if depth == 0 => return false,
            _ => {}
        }
    }
    false
}

/// Methods that only compare their argument with the receiver.
fn compares(name: &str) -> bool {
    matches!(
        name,
        "startswith"
            | "startsWith"
            | "starts_with"
            | "endswith"
            | "endsWith"
            | "ends_with"
            | "includes"
            | "indexOf"
            | "lastIndexOf"
    )
}

/// The call at `i` may run code of this program: an unknown function, or a callback that a library
/// function is given.
pub fn runs_other_code(m: &Module<'_>, i: usize) -> bool {
    let computed = m.text(i) == "(" && matches!(m.text(i.wrapping_sub(1)), ")" | "]");
    let tagged =
        m.ident(i).is_some() && m.toks.get(i + 1).is_some_and(|t| t.kind == Kind::Template);
    if computed || tagged {
        return true;
    }
    if called(m, i).is_none() {
        return false;
    }
    let name = m.text(i);
    let takes_callback = matches!(
        name,
        "forEach"
            | "map"
            | "filter"
            | "reduce"
            | "some"
            | "every"
            | "find"
            | "findIndex"
            | "flatMap"
            | "from"
            | "replace"
            | "replaceAll"
    );
    let known = if matches!(m.text(i.wrapping_sub(1)), "." | "?.") {
        read_only_method(name, m.lang) || read_only_function(name, m.lang)
    } else {
        read_only_function(name, m.lang)
    };
    takes_callback || !known
}

/// A nested function: its parameter tokens and its body.
pub struct Closure {
    pub head: Range,
    pub body: Range,
}

/// The nested function that starts at token `i`. Arrow functions start at their `=>`.
pub fn closure_at(m: &Module<'_>, i: usize, hi: usize) -> Option<Closure> {
    let member = matches!(m.text(i.wrapping_sub(1)), "." | "?.");
    let block = |from: usize| {
        let open = block_open(m, from)?;
        let close = close_of(&m.toks, open)?;
        Some((open + 1, close - 1))
    };
    let group = |from: usize| {
        let open = (from..from + 3).find(|&k| m.text(k) == "(")?;
        Some((open + 1, close_of(&m.toks, open)? - 1))
    };
    let code = |from: usize| match m.text(from) {
        "{" => block(from),
        _ => Some((from, expression_end(m, from, hi))),
    };
    match (m.lang, m.text(i)) {
        (Lang::Rust, "|") if starts_operand(m, i) => {
            let close = top_level(m, (i + 1, hi), |t| t == "|")?;
            let from = close + 1;
            Some(Closure {
                head: (i + 1, close),
                body: if m.text(from) == "->" {
                    block(from)?
                } else {
                    code(from)?
                },
            })
        }
        (Lang::Rust, "||") if starts_operand(m, i) => Some(Closure {
            head: (i + 1, i + 1),
            body: code(i + 1)?,
        }),
        (Lang::Rust, "async") => {
            let from = i + 1 + usize::from(m.text(i + 1) == "move");
            (m.text(from) == "{")
                .then(|| block(from))
                .flatten()
                .map(|body| Closure { head: (i, i), body })
        }
        (Lang::Rust, "fn") if m.ident(i + 1).is_some() => Some(Closure {
            head: group(i + 1).unwrap_or((i, i)),
            body: block(i + 1)?,
        }),
        (Lang::Web, "=>") => Some(Closure {
            head: arrow_params(m, i),
            body: code(i + 1)?,
        }),
        (Lang::Web, "function") if !member => Some(Closure {
            head: group(i + 1).unwrap_or((i, i)),
            body: block(i + 1)?,
        }),
        // `{ name(args) { .. } }` in an object literal or class body.
        (Lang::Web, name)
            if !member
                && m.ident(i).is_some()
                && m.text(i + 1) == "("
                && !matches!(
                    name,
                    "if" | "for" | "while" | "switch" | "catch" | "with" | "function" | "await"
                ) =>
        {
            let close = close_of(&m.toks, i + 1)?;
            (m.text(close) == "{")
                .then(|| block(close))
                .flatten()
                .map(|body| Closure {
                    head: (i + 2, close - 1),
                    body,
                })
        }
        (Lang::Python, "def") => Some(Closure {
            head: group(i + 1).unwrap_or((i, i)),
            body: block(i + 1)?,
        }),
        (Lang::Python, "lambda") => {
            let colon = top_level(m, (i + 1, hi), |t| t == ":")?;
            Some(Closure {
                head: (i + 1, colon),
                body: (colon + 1, expression_end(m, colon + 1, hi)),
            })
        }
        (Lang::Go, "func") if m.text(i + 1) == "(" => Some(Closure {
            head: group(i + 1)?,
            body: block(i + 1)?,
        }),
        _ => None,
    }
}

/// Parameters in front of `=>`: a name, `(..)` or `(..): Type`.
fn arrow_params(m: &Module<'_>, arrow: usize) -> Range {
    if arrow > 0 && m.ident(arrow - 1).is_some() && m.text(arrow.wrapping_sub(2)) != ":" {
        return (arrow - 1, arrow);
    }
    (arrow.saturating_sub(60)..arrow)
        .rev()
        .find(|&k| {
            m.text(k) == "(" && close_of(&m.toks, k).is_some_and(|c| c == arrow || m.text(c) == ":")
        })
        .and_then(|open| close_of(&m.toks, open).map(|close| (open + 1, close - 1)))
        .unwrap_or((arrow, arrow))
}

/// The repository defines or imports `name`, so it is not the builtin of that name.
pub fn rebound(m: &Module<'_>, name: &str) -> bool {
    m.funcs.iter().any(|f| f.name == name)
        || m.occurrences(name, (0, m.toks.len())).iter().any(|&i| {
            matches!(m.text(i.wrapping_sub(1)), "import" | "as")
                || (matches!(m.text(i.wrapping_sub(1)), "," | "(" | "{") && {
                    let head = (0..i)
                        .rev()
                        .find(|&k| m.text(k) == ";")
                        .map_or(0, |k| k + 1);
                    matches!(m.text(head), "from" | "import")
                })
        })
}

/// A call or macro that never returns. The name must not belong to a function of the repository.
pub fn terminates_at(m: &Module<'_>, i: usize) -> bool {
    if matches!(m.text(i.wrapping_sub(1)), "." | "?.") || m.ident(i).is_none() {
        return false;
    }
    let (word, next, member) = (m.text(i), m.text(i + 1), m.text(i + 2));
    let call = m.text(i + 3) == "(";
    let named = match m.lang {
        Lang::Rust => {
            let path = |at: usize| {
                m.text(at) == "process"
                    && m.text(at + 1) == "::"
                    && matches!(m.text(at + 2), "exit" | "abort")
            };
            (next == "!"
                && matches!(
                    word,
                    "panic" | "bail" | "unreachable" | "todo" | "unimplemented"
                ))
                || (next == "("
                    && matches!(word, "exit" | "abort")
                    && m.text(i.wrapping_sub(1)) != "::")
                || path(i)
                || (word == "std" && next == "::" && path(i + 2))
        }
        Lang::Go => {
            (word == "panic" && next == "(")
                || (next == "."
                    && call
                    && matches!(
                        (word, member),
                        ("os" | "syscall", "Exit")
                            | ("runtime", "Goexit")
                            | (
                                "log",
                                "Fatal" | "Fatalf" | "Fatalln" | "Panic" | "Panicf" | "Panicln"
                            )
                    ))
        }
        Lang::Web => word == "process" && next == "." && call && matches!(member, "exit" | "abort"),
        Lang::Python => {
            (next == "(" && matches!(word, "exit" | "quit"))
                || (next == "."
                    && call
                    && matches!((word, member), ("sys", "exit") | ("os", "_exit" | "abort")))
        }
    };
    named && !m.funcs.iter().any(|f| f.name == word)
}

/// `return`, `throw`, `raise`, `goto`, a loop jump or a Rust `?`.
fn jumps_at(m: &Module<'_>, i: usize) -> bool {
    if matches!(m.text(i.wrapping_sub(1)), "." | "?.") {
        return false;
    }
    match m.text(i) {
        "return" | "break" | "continue" => true,
        "?" => m.lang == Lang::Rust,
        "goto" => m.lang == Lang::Go,
        "throw" => m.lang == Lang::Web,
        "raise" => m.lang == Lang::Python,
        _ => false,
    }
}

pub fn assertion_at(m: &Module<'_>, i: usize) -> bool {
    match m.lang {
        Lang::Python => m.text(i) == "assert",
        Lang::Rust => {
            m.text(i + 1) == "!"
                && matches!(
                    m.text(i),
                    "assert"
                        | "debug_assert"
                        | "assert_eq"
                        | "debug_assert_eq"
                        | "assert_ne"
                        | "debug_assert_ne"
                        | "ensure"
                        | "invariant"
                )
        }
        Lang::Web => {
            m.text(i + 1) == "("
                && matches!(m.text(i), "assert" | "invariant")
                && m.text(i.wrapping_sub(1)) != "."
        }
        Lang::Go => false,
    }
}

/// A macro whose expansion is not known can contain `return`.
fn opaque_macro(m: &Module<'_>, i: usize) -> bool {
    m.lang == Lang::Rust
        && m.text(i + 1) == "!"
        && matches!(m.text(i + 2), "(" | "[" | "{")
        && m.ident(i).is_some_and(|name| {
            !matches!(
                name,
                "vec"
                    | "format"
                    | "print"
                    | "println"
                    | "eprint"
                    | "eprintln"
                    | "write"
                    | "writeln"
                    | "dbg"
                    | "matches"
                    | "concat"
                    | "stringify"
                    | "include_str"
                    | "include_bytes"
                    | "env"
                    | "option_env"
                    | "cfg"
                    | "line"
                    | "file"
                    | "column"
                    | "module_path"
                    | "format_args"
                    | "trace"
                    | "debug"
                    | "info"
                    | "warn"
                    | "error"
                    | "log"
                    | "json"
                    | "thread_local"
            )
        })
}

/// Argument list `(open, close)` of a call whose callee is named by token `i`.
fn called(m: &Module<'_>, i: usize) -> Option<Range> {
    m.ident(i)?;
    let keyword = matches!(
        m.text(i),
        "if" | "for"
            | "while"
            | "switch"
            | "match"
            | "catch"
            | "return"
            | "and"
            | "or"
            | "not"
            | "in"
            | "is"
            | "else"
            | "elif"
            | "assert"
            | "yield"
            | "await"
            | "typeof"
            | "case"
            | "with"
            | "except"
            | "lambda"
            | "del"
            | "raise"
            | "throw"
            | "go"
            | "defer"
            | "select"
            | "func"
            | "fn"
            | "function"
            | "let"
    );
    if keyword
        || matches!(
            m.text(i.wrapping_sub(1)),
            "fn" | "def" | "func" | "function"
        )
    {
        return None;
    }
    let mut open = i + 1;
    if m.text(open) == "::" && m.text(open + 1) == "<" {
        open = (open..(open + 40).min(m.toks.len())).find(|&k| m.text(k) == "(")?;
    }
    if m.text(open) != "(" {
        return None;
    }
    close_of(&m.toks, open).map(|close| (open, close))
}

/// A library call that comes back whatever it is given.
fn returns(m: &Module<'_>, i: usize) -> bool {
    let name = m.text(i);
    let dotted = matches!(m.text(i.wrapping_sub(1)), "." | "?." | "::");
    let receiver = if dotted {
        m.ident(i.wrapping_sub(2))
            .unwrap_or("")
            .to_ascii_lowercase()
    } else {
        String::new()
    };
    let lower = name.to_ascii_lowercase();
    if ["fatal", "panic", "exit", "abort"]
        .iter()
        .any(|word| lower.contains(word))
    {
        return false;
    }
    let logger = ["log", "logger", "logging"]
        .iter()
        .any(|word| receiver.ends_with(word))
        || matches!(receiver.as_str(), "console" | "fmt" | "tracing");
    if logger {
        return true;
    }
    // `parser.error(..)` and a free `error(..)` leave in several frameworks.
    if matches!(name, "error" | "exception") {
        return false;
    }
    let constructor = m.lang == Lang::Rust && name.starts_with(char::is_uppercase);
    constructor
        || read_only_function(name, m.lang)
        || (dotted && read_only_method(name, m.lang) && !may_panic_method(name, m.lang))
        || matches!(
            name,
            "Add"
                | "Done"
                | "Fprint"
                | "Fprintf"
                | "Fprintln"
                | "Lock"
                | "RLock"
                | "RUnlock"
                | "Store"
                | "Unlock"
                | "WriteString"
                | "add"
                | "append"
                | "clear"
                | "debug"
                | "delete"
                | "emit"
                | "entry"
                | "extend"
                | "flush"
                | "info"
                | "insert"
                | "log"
                | "or_default"
                | "or_insert"
                | "or_insert_with"
                | "print"
                | "println"
                | "push"
                | "push_back"
                | "push_str"
                | "reverse"
                | "set"
                | "setdefault"
                | "sort"
                | "sort_by"
                | "sort_unstable"
                | "trace"
                | "unshift"
                | "update"
                | "warn"
                | "warning"
                | "write"
                | "write_all"
                | "write_str"
        )
}

/// W3-S4: Read-only (non-mutating) methods that can still panic or raise at runtime
/// must NEVER be treated as unconditionally returning (`Some(false)`) by `halts()`.
fn may_panic_method(name: &str, lang: Lang) -> bool {
    match lang {
        Lang::Rust => matches!(
            name,
            "unwrap"
                | "expect"
                | "unwrap_err"
                | "expect_err"
                | "split_at"
                | "clamp"
                | "chunks"
                | "chunks_exact"
                | "rchunks"
                | "rchunks_exact"
                | "windows"
                | "rem_euclid"
                | "div_euclid"
                | "div_ceil"
        ),
        Lang::Python => matches!(name, "index" | "rindex" | "encode" | "decode"),
        _ => false,
    }
}

/// Whether the call named at `i` may end the program or raise. `None`: nothing is known about it.
pub fn halts(m: &Module<'_>, i: usize) -> Option<bool> {
    let name = m.text(i);
    if matches!(m.text(i.wrapping_sub(1)), "." | "?.") {
        if may_panic_method(name, m.lang) {
            return None;
        }
        if read_only_method(name, m.lang) {
            return Some(false);
        }
    }
    match m.halts.get(name) {
        Some(&known) => Some(known),
        None => returns(m, i).then_some(false),
    }
}

/// For every function name of the repository: whether a call may fail to come back. A function that
/// calls another one of these may fail as well.
pub fn halting<'a>(modules: &[Module<'a>], lang: Lang) -> HashMap<&'a str, bool> {
    let mut known: HashMap<&'a str, bool> = HashMap::new();
    let mut callers: HashMap<&'a str, Vec<&'a str>> = HashMap::new();
    for m in modules.iter().filter(|m| m.lang == lang) {
        for f in &m.funcs {
            let fails = (lang == Lang::Rust && f.ret.trim() == "!")
                || (f.body.0..f.body.1).any(|k| stops_at(m, k));
            *known.entry(f.name).or_default() |= fails;
            for k in (f.body.0..f.body.1).filter(|&k| called(m, k).is_some()) {
                callers.entry(m.text(k)).or_default().push(f.name);
            }
        }
    }
    let mut work: Vec<&'a str> = known.iter().filter(|(_, v)| **v).map(|(k, _)| *k).collect();
    while let Some(name) = work.pop() {
        for caller in callers.remove(name).unwrap_or_default() {
            if let Some(known) = known.get_mut(caller).filter(|known| !**known) {
                *known = true;
                work.push(caller);
            }
        }
    }
    known
}

/// Token `k` ends the program, raises, or calls something outside the repository that is named
/// after doing so.
fn stops_at(m: &Module<'_>, k: usize) -> bool {
    let member = matches!(m.text(k.wrapping_sub(1)), "." | "?.");
    if terminates_at(m, k)
        || assertion_at(m, k)
        || (!member
            && matches!(
                (m.lang, m.text(k)),
                (Lang::Web, "throw") | (Lang::Python, "raise")
            ))
        || (m.lang == Lang::Rust && member && matches!(m.text(k), "unwrap" | "expect"))
    {
        return true;
    }
    let lower = m.text(k).to_ascii_lowercase();
    called(m, k).is_some()
        && [
            "fatal", "panic", "exit", "abort", "assert", "ensure", "require", "must", "check",
            "verify", "valid", "fail", "die", "raise", "throw",
        ]
        .iter()
        .any(|word| lower.starts_with(word))
}

/// Calls in `r` that may not come back. `decided` names the inputs whose value is fixed, because a
/// call that does not see them fails or returns independently of the witness. The result of an
/// unknown call says that it returned; a call whose result is dropped may be a check.
pub fn may_halt(
    m: &Module<'_>,
    r: Range,
    dropped: bool,
    decided: &dyn Fn(&str) -> bool,
    reached: &dyn Fn(usize) -> bool,
) -> bool {
    let mut depth = 0i32;
    (r.0..r.1).any(|i| {
        match m.text(i) {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            _ => {}
        }
        let Some((open, close)) = called(m, i) else {
            return false;
        };
        let suspect = halts(m, i).unwrap_or(dropped && depth == 0);
        let sees = |k: usize| m.text(k.wrapping_sub(1)) != "." && m.ident(k).is_some_and(decided);
        suspect
            && ((open + 1..close).any(sees)
                || (m.text(i.wrapping_sub(1)) == "." && sees(i.wrapping_sub(2))))
            && reached(i)
    })
}

/// The statement is a call whose result is dropped, and nothing says that it comes back.
pub fn ends_in_exit(m: &Module<'_>, r: Range) -> bool {
    let mut depth = 0i32;
    (r.0..r.1).any(|i| {
        match m.text(i) {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            _ => {}
        }
        depth == 0 && called(m, i).is_some() && halts(m, i) != Some(false)
    })
}

/// Whether evaluating `r` may end somewhere other than its end. A closure keeps its own `return`,
/// but a panic or exception inside one escapes when it is handed to a call that may run it.
pub fn exits(m: &Module<'_>, r: Range) -> bool {
    leaves(m, r, false)
}

/// Like [`exits`], for the body of a loop: its own `break` and `continue` stay inside.
pub fn escapes(m: &Module<'_>, r: Range) -> bool {
    leaves(m, r, true)
}

/// A failure at `site` may end inside `scope`: in a handler around it, in a `finally` that leaves
/// on its own, or in a deferred call. `recovers` tells whether a named Go function stops a panic.
pub fn handled(m: &Module<'_>, scope: Range, site: usize, recovers: &dyn Fn(&str) -> bool) -> bool {
    match m.lang {
        Lang::Rust => (scope.0..scope.1).any(|k| m.ident(k) == Some("catch_unwind")),
        Lang::Python => (scope.0..site)
            .filter(|&k| m.text(k) == "try")
            .any(|k| python_handler(m, k, site)),
        Lang::Go => (scope.0..site).filter(|&k| m.text(k) == "defer").any(|k| {
            if m.text(k + 1) == "func" {
                let body = block_open(m, k + 2).and_then(|o| Some((o, close_of(&m.toks, o)?)));
                return body.is_none_or(|(a, b)| (a..b).any(|i| m.ident(i) == Some("recover")));
            }
            (k + 1..scope.1)
                .find(|&i| m.text(i) == "(")
                .and_then(|open| m.ident(open - 1))
                .is_none_or(recovers)
        }),
        Lang::Web => false,
    }
}

/// The `try` at `at` surrounds `site`, and one of its clauses may take an arithmetic error.
fn python_handler(m: &Module<'_>, at: usize, site: usize) -> bool {
    let block = |from: usize| {
        let open = block_open(m, from)?;
        Some((open, close_of(&m.toks, open)?))
    };
    let Some((open, mut end)) = block(at + 1) else {
        return false;
    };
    if site <= open || end <= site {
        return false;
    }
    while matches!(m.text(end), "except" | "else" | "finally") {
        let Some((open, close)) = block(end + 1) else {
            return true;
        };
        let stops = match m.text(end) {
            "except" => catches_arithmetic(m, (end + 1, open)),
            "finally" => exits(m, (open + 1, close - 1)),
            _ => false,
        };
        if stops {
            return true;
        }
        end = close;
    }
    false
}

/// A bare `except`, a base class, or a name that is not known to be something else.
fn catches_arithmetic(m: &Module<'_>, head: Range) -> bool {
    let mut names = (head.0..head.1)
        .take_while(|&i| m.text(i) != "as")
        .filter_map(|i| m.ident(i))
        .peekable();
    names.peek().is_none()
        || names.any(|name| {
            !matches!(
                name,
                "AssertionError"
                    | "AttributeError"
                    | "ConnectionError"
                    | "EOFError"
                    | "FileNotFoundError"
                    | "ImportError"
                    | "IndexError"
                    | "IOError"
                    | "KeyError"
                    | "KeyboardInterrupt"
                    | "LookupError"
                    | "ModuleNotFoundError"
                    | "NameError"
                    | "NotImplementedError"
                    | "OSError"
                    | "PermissionError"
                    | "RuntimeError"
                    | "StopIteration"
                    | "TimeoutError"
                    | "TypeError"
                    | "UnicodeDecodeError"
                    | "ValueError"
            )
        })
}

/// A panic or exception inside the closure reaches whoever calls it.
fn fails(m: &Module<'_>, c: &Closure) -> bool {
    (c.body.0..c.body.1).any(|k| {
        terminates_at(m, k)
            || assertion_at(m, k)
            || matches!(
                (m.lang, m.text(k)),
                (Lang::Web, "throw") | (Lang::Python, "raise")
            )
    })
}

/// An argument list hands a failing closure to its callee.
pub fn callback_fails(m: &Module<'_>, r: Range) -> bool {
    let mut i = r.0;
    while i < r.1 {
        if let Some(c) = closure_at(m, i, r.1) {
            if fails(m, &c) {
                return true;
            }
            i = c.body.1;
        }
        i += 1;
    }
    false
}

fn leaves(m: &Module<'_>, r: Range, in_loop: bool) -> bool {
    let mut i = r.0;
    let mut depth = 0i32;
    while i < r.1 {
        if let Some(c) = closure_at(m, i, r.1)
            && c.body.1 <= r.1
        {
            let declared = matches!(m.text(i), "fn" | "def") || depth == 0;
            if !declared && fails(m, &c) {
                return true;
            }
            i = c.body.1.max(i + 1);
            continue;
        }
        let local =
            in_loop && matches!(m.text(i), "break" | "continue") && jump_label(m, i, r.1).is_none();
        if (jumps_at(m, i) && !local)
            || terminates_at(m, i)
            || assertion_at(m, i)
            || opaque_macro(m, i)
        {
            return true;
        }
        match m.text(i) {
            "(" | "[" => depth += 1,
            ")" | "]" => depth -= 1,
            _ => {}
        }
        i += 1;
    }
    false
}

/// Label of the `break` or `continue` at `i`.
pub fn jump_label<'a>(m: &Module<'a>, i: usize, hi: usize) -> Option<&'a str> {
    m.ident(i + 1)
        .filter(|_| i + 1 < hi)
        .filter(|l| m.lang != Lang::Rust || l.starts_with('\''))
}

/// An unlabelled `break` that belongs to the loop whose body is `r`.
pub fn breaks_loop(m: &Module<'_>, r: Range) -> bool {
    let mut i = r.0;
    while i < r.1 {
        let nested = matches!(
            m.text(i),
            "for" | "while" | "loop" | "do" | "switch" | "select"
        ) && !matches!(m.text(i.wrapping_sub(1)), "." | "?.");
        if let Some(close) = nested
            .then(|| block_open(m, i + 1))
            .flatten()
            .and_then(|open| close_of(&m.toks, open))
        {
            i = close;
            continue;
        }
        if m.text(i) == "break" {
            return true;
        }
        i += 1;
    }
    false
}

/// What the code inside the template at token `i` can change, as `(name, written)`. A name that is
/// not written is handed to a call, which can change the object behind it.
pub fn interpolated_effects<'a>(m: &Module<'a>, i: usize) -> Vec<(&'a str, bool)> {
    const MAX_PIECES: usize = 256;
    let mut out = Vec::new();
    let Some(tok) = m.toks.get(i).filter(|t| t.kind == Kind::Template) else {
        return out;
    };
    let mut pieces = interpolations(tok, m.lang);
    let mut next = 0;
    while let Some(&code) = pieces.get(next) {
        next += 1;
        let toks = lex_expression(code, m.lang);
        let text = |k: usize| toks.get(k).map_or("", |t| t.text);
        let writes = toks.iter().any(|t| match m.lang {
            Lang::Python => t.is(":="),
            _ => {
                t.kind == Kind::Punct
                    && (matches!(t.text, "++" | "--")
                        || t.text.ends_with('=')
                            && !matches!(t.text, "==" | "===" | "!=" | "!==" | "<=" | ">="))
            }
        });
        let calls = (1..toks.len()).any(|k| {
            toks[k].is("(")
                && match toks[k - 1].kind {
                    Kind::Ident if text(k.wrapping_sub(2)) == "." => {
                        !read_only_method(text(k - 1), m.lang)
                    }
                    Kind::Ident => !read_only_function(text(k - 1), m.lang),
                    _ => matches!(text(k - 1), ")" | "]"),
                }
        });
        if writes || calls {
            let names = (0..toks.len())
                .filter(|&k| toks[k].is_ident() && !matches!(text(k.wrapping_sub(1)), "." | "?."));
            out.extend(names.map(|k| (toks[k].text, writes)));
        }
        if pieces.len() < MAX_PIECES {
            let inner = toks.iter().filter(|t| t.kind == Kind::Template);
            pieces.extend(inner.flat_map(|t| interpolations(t, m.lang)));
        }
    }
    out
}

/// Names whose value cannot be tracked anywhere in `body`, because another name or a closure can
/// change them at a point the replay does not see.
pub fn unstable<'a>(m: &Module<'a>, body: Range) -> HashSet<&'a str> {
    let hi = body.1.min(m.toks.len());
    let mut out = HashSet::new();
    let mutable = mutable_bindings(m, body);
    for i in body.0..hi {
        if let Some(name) = m.ident(i)
            && borrows_mutably(m, i)
        {
            out.insert(name);
        }
        let effects = interpolated_effects(m, i);
        out.extend(
            effects
                .iter()
                .filter(|(_, written)| *written)
                .map(|(n, _)| *n),
        );
        let Some(c) = closure_at(m, i, hi) else {
            continue;
        };
        let inner = || (c.body.0..c.body.1.min(hi)).filter_map(|k| m.ident(k).map(|n| (k, n)));
        let shared: HashSet<_> = inner()
            .filter(|&(k, _)| {
                m.lang == Lang::Python
                    && (0..k)
                        .rev()
                        .take_while(|&j| !matches!(m.text(j), ";" | "{" | "}"))
                        .last()
                        .is_some_and(|head| matches!(m.text(head), "nonlocal" | "global"))
            })
            .map(|(_, n)| n)
            .collect();
        let mut local: HashSet<_> = split_commas(&m.toks, c.head.0, c.head.1, false)
            .into_iter()
            .flat_map(|part| (part.0..part.1).filter_map(|k| m.ident(k)))
            .collect();
        let written = |k: usize| writes(m, k, c.body.1);
        for (k, name) in inner() {
            let declared = match m.lang {
                Lang::Python => written(k) && assigns_name(m, k) && !shared.contains(name),
                Lang::Go => written(k) && declares(m, k, ":="),
                _ => declared_by_keyword(m, k),
            };
            if declared {
                local.insert(name);
            }
        }
        out.extend(
            inner()
                .filter(|&(k, name)| {
                    let changes = || {
                        (m.lang != Lang::Rust || mutable.contains(name))
                            && (calls_mutator(m, k, c.body.1) || passed_on(m, k))
                    };
                    !local.contains(name) && (written(k) || changes())
                })
                .map(|(_, name)| name),
        );
    }
    out
}

/// `name = ..`, as opposed to `name.field = ..`, `name[i] = ..` or `name.append(..)`.
fn assigns_name(m: &Module<'_>, i: usize) -> bool {
    !matches!(m.text(i + 1), "." | "[")
}

fn declares(m: &Module<'_>, i: usize, op: &str) -> bool {
    let end = statement_end(m, i, m.toks.len());
    top_level(m, (i, end), |t| t == op || t == "=").is_some_and(|k| m.text(k) == op)
}

/// The name belongs to the pattern of a `let`, `const` or `var` declaration.
fn declared_by_keyword(m: &Module<'_>, i: usize) -> bool {
    // W3-S3: Stop at statement/block/header boundaries so assignments to outer captured
    // variables inside a closure's `for (...) { k = ... }` body are never misclassified
    // as closure-local declarations. Keep destructuring `{` preceded by `let`/`const`/`var`/`, ` / `:` / `[` / `{` / `(`.
    (i.saturating_sub(40)..i)
        .rev()
        .take_while(|&k| {
            let t = m.text(k);
            if matches!(
                t,
                ";" | "=" | "=>" | "}" | ")" | "]" | "in" | "of" | "else" | "try" | "do"
            ) {
                return false;
            }
            if t == "{" {
                return k > 0
                    && matches!(
                        m.text(k - 1),
                        "let" | "const" | "var" | "," | ":" | "[" | "{" | "("
                    );
            }
            true
        })
        .any(|k| matches!(m.text(k), "let" | "const" | "var" | "for"))
}

/// Rust names bound with `mut` or holding a `&mut` reference. Only these can change in place.
pub fn mutable_bindings<'a>(m: &Module<'a>, body: Range) -> HashSet<&'a str> {
    if m.lang != Lang::Rust {
        return HashSet::new();
    }
    let func = m.funcs.iter().find(|f| f.body == body);
    let from = func.map_or(body.0, |f| f.sig);
    let mut out: HashSet<_> = (from..body.1.min(m.toks.len()))
        .filter(|&i| i > 0 && m.text(i - 1) == "mut")
        .filter_map(|i| m.ident(i))
        .collect();
    out.extend(
        func.iter()
            .flat_map(|f| &f.params)
            .filter(|p| p.ty.starts_with("&mut") || p.ty.contains("<&mut"))
            .map(|p| p.name),
    );
    out
}

/// End of the single JS statement at `at`: the index of its `;`, or just past its block.
/// A nested `if` consumes its own `else`.
pub fn web_statement_end(m: &Module<'_>, at: usize, depth: usize) -> Option<usize> {
    if depth == 0 {
        return None;
    }
    let after_head = |i: usize| {
        let open = i + 1 + usize::from(m.text(i + 1) == "await");
        close_of(&m.toks, open).filter(|_| m.text(open) == "(")
    };
    match m.text(at) {
        "{" => close_of(&m.toks, at),
        "if" => {
            let mut end = web_statement_end(m, after_head(at)?, depth - 1)?;
            let next = end + usize::from(m.text(end) == ";");
            if m.text(next) == "else" {
                end = web_statement_end(m, next + 1, depth - 1)?;
            }
            Some(end)
        }
        "for" | "while" | "with" => web_statement_end(m, after_head(at)?, depth - 1),
        "switch" => close_of(&m.toks, after_head(at)?),
        "do" => {
            let end = web_statement_end(m, at + 1, depth - 1)?;
            let next = end + usize::from(m.text(end) == ";");
            (m.text(next) == "while")
                .then(|| after_head(next))
                .flatten()
        }
        "try" => {
            let mut end = close_of(&m.toks, at + 1)?;
            while matches!(m.text(end), "catch" | "finally") {
                end = close_of(&m.toks, block_open(m, end + 1)?)?;
            }
            Some(end)
        }
        _ if m.ident(at).is_some() && m.text(at + 1) == ":" => {
            web_statement_end(m, at + 2, depth - 1)
        }
        _ => Some(statement_end(m, at, m.toks.len())),
    }
}

/// `name:` in front of a statement, with the first token of that statement.
pub fn label_at<'a>(m: &Module<'a>, i: usize) -> Option<(&'a str, usize)> {
    let name = m.ident(i).filter(|_| m.text(i + 1) == ":")?;
    let label = match m.lang {
        Lang::Rust => name.starts_with('\''),
        Lang::Go | Lang::Web => !matches!(name, "case" | "default"),
        Lang::Python => false,
    };
    label.then_some((name, i + 2))
}
