//! Expressions as trees.
//!
//! A proof about an expression depends on the operator that is applied last: `a - b.max(1)` is a
//! difference, although its text ends like a maximum. [`root`] finds that operator with the
//! precedence rules of the language, and everything above it works on ranges or on [`Term`]s. No
//! proof looks at the spelling of an expression.

use crate::symbolic::eval::{EXPONENT, PYTHON_COMPARISON, binding_power};
use crate::symbolic::lex::{Kind, Lang, close_of};
use crate::symbolic::module::Module;
use crate::symbolic::scan::Range;

/// A value that does not change between two places of a function.
#[derive(Clone, Debug, PartialEq)]
pub enum Term<'a> {
    Num(f64),
    Str(String),
    Bool(bool),
    /// A variable that is never written again. A local carries the token that introduces it, because
    /// another scope may use the same name.
    Name(&'a str, Option<usize>),
    /// `u32::MAX`, `Self::LIMIT`.
    Path(Vec<&'a str>),
    Field(Box<Self>, &'a str),
    Index(Box<Self>, Box<Self>),
    Method(Box<Self>, &'a str, Vec<Self>),
    Call(&'a str, Vec<Self>),
    /// What `Some` or `Ok` holds: `x?`, `x.unwrap()` or a matched pattern.
    Payload(Box<Self>),
    Cast(Box<Self>, &'a str),
    Not(Box<Self>),
    Neg(Box<Self>),
    Binary(&'a str, Box<Self>, Box<Self>),
    /// The argument at this token is not modelled. It only equals itself.
    Opaque(usize),
}

impl<'a> Term<'a> {
    pub fn number(&self) -> Option<f64> {
        match self {
            Self::Num(n) => Some(*n),
            _ => None,
        }
    }

    pub fn positive(&self) -> bool {
        self.number().is_some_and(|n| n > 0.0)
    }

    /// The object whose length this is.
    pub fn measured(&self) -> Option<&Self> {
        match self {
            Self::Method(owner, "len", args) if args.is_empty() => Some(owner),
            Self::Field(owner, "length") => Some(owner),
            Self::Call("len", args) => match &args[..] {
                [owner] => Some(owner),
                _ => None,
            },
            _ => None,
        }
    }

    /// The values that `min` or `max` chooses from, when that call is the whole expression.
    pub fn choices(&self, function: &str) -> Vec<&Self> {
        match self {
            Self::Method(owner, name, args) if *name == function && args.len() == 1 => {
                vec![owner, &args[0]]
            }
            Self::Call(name, args) if *name == function && args.len() > 1 => args.iter().collect(),
            _ => Vec::new(),
        }
    }

    /// The variable this value is read from.
    pub fn base(&self) -> Option<(&'a str, Option<usize>)> {
        match self {
            Self::Name(name, at) => Some((name, *at)),
            Self::Field(owner, _)
            | Self::Index(owner, _)
            | Self::Method(owner, _, _)
            | Self::Payload(owner)
            | Self::Cast(owner, _) => owner.base(),
            _ => None,
        }
    }

    pub fn length(self) -> Self {
        Self::Method(Box::new(self), "len", Vec::new())
    }
}

/// How an expression is put together at its top.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Root<'a> {
    /// The binary operator that is applied last. The right side of `as` is a type.
    Binary {
        op: &'a str,
        left: Range,
        right: Range,
    },
    Prefix {
        op: &'a str,
        operand: Range,
    },
    /// One operand with its calls, fields and indices.
    Chain,
    /// Something else: a conditional, a closure, a chained comparison, or no expression at all.
    Opaque,
}

/// `as` binds weaker than a prefix operator and stronger than `*`.
const CAST: u8 = 12;

fn prefix<'a>(m: &Module<'a>, i: usize) -> Option<(&'a str, u8, usize)> {
    let tight = EXPONENT + 1;
    let op = m.text(i);
    match (m.lang, op) {
        (Lang::Rust, "&" | "&&") if m.text(i + 1) == "mut" => Some(("&mut", tight, 2)),
        (Lang::Rust, "-" | "!" | "*" | "&" | "&&")
        | (Lang::Go, "-" | "+" | "!" | "^" | "*" | "&" | "<-")
        | (
            Lang::Web,
            "-" | "+" | "!" | "~" | "typeof" | "void" | "delete" | "await" | "++" | "--",
        )
        | (Lang::Python, "await") => Some((op, tight, 1)),
        // `-x ** 2` is `-(x ** 2)`, and `not a == b` is `not (a == b)`.
        (Lang::Python, "-" | "+" | "~") => Some((op, EXPONENT - 1, 1)),
        (Lang::Python, "not") => Some((op, PYTHON_COMPARISON - 1, 1)),
        _ => None,
    }
}

/// End of the operand without its postfix operators.
fn primary(m: &Module<'_>, i: usize) -> Option<usize> {
    let t = m.toks.get(i)?;
    match t.kind {
        Kind::Num | Kind::Str | Kind::Char | Kind::Regex | Kind::Template => Some(i + 1),
        Kind::Punct => matches!(t.text, "(" | "[" | "{")
            .then(|| close_of(&m.toks, i))
            .flatten(),
        Kind::Ident => {
            let statement = match m.lang {
                Lang::Rust => matches!(
                    t.text,
                    "if" | "match"
                        | "unsafe"
                        | "loop"
                        | "while"
                        | "for"
                        | "return"
                        | "break"
                        | "continue"
                        | "move"
                        | "async"
                        | "let"
                ),
                Lang::Python => matches!(
                    t.text,
                    "lambda"
                        | "if"
                        | "else"
                        | "for"
                        | "in"
                        | "is"
                        | "and"
                        | "or"
                        | "yield"
                        | "return"
                        | "async"
                        | "assert"
                        | "del"
                        | "raise"
                ),
                Lang::Web => matches!(
                    t.text,
                    "function"
                        | "class"
                        | "async"
                        | "yield"
                        | "new"
                        | "return"
                        | "throw"
                        | "in"
                        | "instanceof"
                        | "const"
                        | "let"
                        | "var"
                        | "case"
                ),
                Lang::Go => matches!(
                    t.text,
                    "func" | "map" | "struct" | "chan" | "interface" | "return" | "range" | "case"
                ),
            };
            (!statement).then_some(i + 1)
        }
        Kind::Layout => None,
    }
}

/// Past the generic arguments that open at `i`.
fn generics_end(m: &Module<'_>, i: usize, hi: usize) -> Option<usize> {
    let mut depth = 0usize;
    for k in i..hi {
        match m.text(k) {
            "<" => depth += 1,
            ">" => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(k + 1);
                }
            }
            ";" | "{" | "}" => return None,
            _ => {}
        }
    }
    None
}

/// Past the postfix operator at `i`, or `None` when there is none.
fn postfix(m: &Module<'_>, i: usize, hi: usize) -> Option<usize> {
    let group = |k: usize| matches!(m.text(k), "(" | "[" | "{");
    match (m.lang, m.text(i)) {
        (_, "(" | "[") => close_of(&m.toks, i),
        (Lang::Web, "?.") if matches!(m.text(i + 1), "(" | "[") => Some(i + 1),
        (_, "." | "?.") => m
            .toks
            .get(i + 1)
            .is_some_and(|t| matches!(t.kind, Kind::Ident | Kind::Num) || t.is("("))
            .then_some(i + 2)
            .filter(|_| m.text(i + 1) != "("),
        (Lang::Rust, "::") if m.text(i + 1) == "<" => generics_end(m, i + 1, hi),
        (Lang::Rust, "::") => m.ident(i + 1).map(|_| i + 2),
        (Lang::Rust, "?") | (Lang::Web | Lang::Go, "++" | "--") => Some(i + 1),
        // `name!(..)` is a macro, `name!` in TypeScript asserts a value.
        (Lang::Rust, "!") if group(i + 1) => close_of(&m.toks, i + 1),
        (Lang::Web, "!") => Some(i + 1),
        _ => None,
    }
}

fn operator<'a>(m: &Module<'a>, i: usize, hi: usize) -> Option<(&'a str, u8, usize)> {
    let (op, next) = (m.text(i), m.text(i + 1));
    match (m.lang, op) {
        // Generic brackets keep `>>` apart.
        (_, ">") if next == ">" && i + 1 < hi => {
            let wide = m.lang == Lang::Web && m.text(i + 2) == ">";
            Some((
                if wide { ">>>" } else { ">>" },
                binding_power(m.lang, "<<")?,
                2 + usize::from(wide),
            ))
        }
        (Lang::Python, "is") if next == "not" => Some(("is not", PYTHON_COMPARISON, 2)),
        (Lang::Python, "not") => (next == "in").then_some(("not in", PYTHON_COMPARISON, 2)),
        (Lang::Python, "@") => Some((op, binding_power(m.lang, "*")?, 1)),
        (Lang::Rust, "as") => Some((op, CAST, 1)),
        _ => binding_power(m.lang, op).map(|power| (op, power, 1)),
    }
}

/// Past the type behind `as`.
fn type_end(m: &Module<'_>, at: usize, hi: usize) -> Option<usize> {
    m.ident(at)?;
    let mut i = at + 1;
    while i < hi {
        i = match m.text(i) {
            "::" => i + 1 + usize::from(m.ident(i + 1).is_some()),
            "<" => generics_end(m, i, hi)?,
            _ => break,
        };
    }
    Some(i)
}

/// A generic call such as `f<T>(x)` reads like two comparisons.
fn generic_call(m: &Module<'_>, i: usize, hi: usize) -> bool {
    m.lang == Lang::Web
        && m.text(i) == "<"
        && generics_end(m, i, hi).is_some_and(|end| m.text(end) == "(")
}

/// The operator that is applied last in `r`.
pub fn root<'a>(m: &Module<'a>, r: Range) -> Root<'a> {
    let (lo, hi) = r;
    let mut i = lo;
    let mut operand = true;
    let mut first = None;
    let mut last: Option<(&'a str, u8, Range)> = None;
    let mut comparisons = 0usize;
    while i < hi {
        if operand {
            if let Some((op, power, width)) = prefix(m, i) {
                if i == lo {
                    first = Some((op, power, i + width));
                }
                i += width;
                continue;
            }
            let Some(end) = primary(m, i) else {
                return Root::Opaque;
            };
            i = end;
            operand = false;
            continue;
        }
        if let Some(end) = postfix(m, i, hi) {
            i = end;
            continue;
        }
        let Some((op, power, width)) = operator(m, i, hi).filter(|_| !generic_call(m, i, hi))
        else {
            return Root::Opaque;
        };
        comparisons += usize::from(m.lang == Lang::Python && power == PYTHON_COMPARISON);
        // Operators of one level associate to the left, `**` to the right.
        if last.is_none_or(|(_, p, _)| power < p || (power == p && op != "**")) {
            last = Some((op, power, (i, i + width)));
        }
        i += width;
        if op == "as" {
            let Some(end) = type_end(m, i, hi) else {
                return Root::Opaque;
            };
            i = end;
        } else {
            operand = true;
        }
    }
    if operand || i != hi {
        return Root::Opaque;
    }
    match (last, first) {
        (Some((_, power, _)), Some((op, over, at))) if power > over => Root::Prefix {
            op,
            operand: (at, hi),
        },
        // `a < b < c` compares twice and is neither of the two comparisons.
        (Some((_, PYTHON_COMPARISON, _)), _) if comparisons > 1 => Root::Opaque,
        (Some((op, _, (at, after))), _) => Root::Binary {
            op,
            left: (lo, at),
            right: (after, hi),
        },
        (None, Some((op, _, at))) => Root::Prefix {
            op,
            operand: (at, hi),
        },
        (None, None) => Root::Chain,
    }
}

/// `r` without the parentheses around all of it. A tuple or a comma expression keeps them.
pub fn ungrouped(m: &Module<'_>, mut r: Range) -> Range {
    while r.0 + 2 < r.1
        && m.text(r.0) == "("
        && close_of(&m.toks, r.0) == Some(r.1)
        && crate::symbolic::scan::top_level(m, (r.0 + 1, r.1 - 1), |t| t == ",").is_none()
    {
        r = (r.0 + 1, r.1 - 1);
    }
    r
}

/// `r` without parentheses and, in Rust, without the references and dereferences in front of it.
pub fn referent(m: &Module<'_>, r: Range) -> Range {
    let mut r = ungrouped(m, r);
    while m.lang == Lang::Rust
        && let Root::Prefix {
            op: "&" | "&&" | "&mut" | "*",
            operand,
        } = root(m, r)
    {
        r = ungrouped(m, operand);
    }
    r
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slicer::SourceFile;

    /// The last operator of an expression, its two sides as text.
    fn split(lang: &'static str, expr: &str) -> String {
        let src = match lang {
            "rust" => format!("fn f() {{ {expr} }}"),
            "python" => format!("def f():\n    {expr}\n"),
            "go" => format!("package p\nfunc f() {{ {expr} }}\n"),
            _ => format!("function f() {{ {expr} }}"),
        };
        let file = SourceFile {
            rel_path: "m".into(),
            lang,
            lines: src.lines().map(str::to_string).collect(),
        };
        let text = file.lines.join("\n");
        let m = Module::build(&file, &text).unwrap();
        let (lo, mut hi) = m.funcs[0].body;
        while m.text(hi - 1) == ";" {
            hi -= 1;
        }
        let show = |(a, b): Range| crate::symbolic::module::join(&m.toks, a, b);
        match root(&m, (lo, hi)) {
            Root::Binary { op, left, right } => format!("{} {op} {}", show(left), show(right)),
            Root::Prefix { op, operand } => format!("{op} {}", show(operand)),
            Root::Chain => "chain".into(),
            Root::Opaque => "opaque".into(),
        }
    }

    #[test]
    fn pass11_the_last_operator_follows_the_precedence_of_the_language() {
        for (lang, expr, want) in [
            ("rust", "1 | a == b", "1|a == b"),
            ("python", "1 | a == b", "1|a == b"),
            ("go", "1 | a == b", "1|a == b"),
            ("typescript", "1 | a === b", "1 | a===b"),
            ("go", "a + b | 1", "a+b | 1"),
            ("rust", "a + b | 1", "a+b | 1"),
            ("rust", "a | 1 + b", "a | 1+b"),
            ("go", "a | 1 + b", "a|1 + b"),
            ("rust", "3 - d.max(1)", "3 - d.max(1)"),
            ("rust", "a - b - c", "a-b - c"),
            ("python", "a ** b ** c", "a ** b**c"),
            ("python", "-a ** b", "- a**b"),
            ("python", "not a == b", "not a==b"),
            ("python", "not a and b", "not a and b"),
            ("typescript", "!a === b", "!a === b"),
            ("rust", "-a as u32", "-a as u32"),
            ("rust", "a * b as u32", "a * b as u32"),
            ("rust", "a >> b + 1", "a >> b+1"),
            ("python", "a not in b", "a not in b"),
            ("rust", "f::<Vec<u8>>(x)?.len()", "chain"),
            ("rust", "d.max(1)", "chain"),
            ("python", "a if b else c", "opaque"),
            ("python", "a < b < c", "opaque"),
            ("python", "lambda: a + b", "opaque"),
            ("typescript", "a ? b : c", "opaque"),
            ("typescript", "(x) => x + 1", "opaque"),
            ("rust", "|x| x + 1", "opaque"),
            ("rust", "a..b", "opaque"),
        ] {
            assert_eq!(split(lang, expr), want, "{lang}: {expr}");
        }
    }
}
