//! What a Rust closure over the elements of a collection compares.
//!
//! An element that is NaN makes a comparison fail only when the compared value still carries that
//! NaN. [`part`] follows a value back to the element it comes from and gives up at anything that
//! could replace it: `a.max(0.0)`, `sanitize(*a)`, a name bound outside the closure.

use crate::symbolic::Program;
use crate::symbolic::facts::{Binder, binders};
use crate::symbolic::lex::{Kind, Lang, close_of};
use crate::symbolic::module::{Module, split_commas};
use crate::symbolic::scan::{Closure, Range, closure_at, statement_end, top_level, writes};
use crate::symbolic::term::{Root, referent, root};

/// Locals and parentheses followed inside one closure.
const MAX_DEPTH: usize = 16;

/// A value that is NaN whenever one part of an element is.
#[derive(Clone, Debug, PartialEq)]
pub struct Part<'a> {
    /// The closure parameter that holds the element.
    pub param: usize,
    /// Fields from the element to the part. `[]` stands for an index.
    pub path: Vec<&'a str>,
    /// The value is the part itself, and nothing was computed from it or dereferenced.
    pub exact: bool,
}

/// Methods of a float that return NaN for NaN.
fn keeps_nan(name: &str) -> bool {
    matches!(
        name,
        "abs"
            | "sqrt"
            | "floor"
            | "ceil"
            | "round"
            | "trunc"
            | "fract"
            | "recip"
            | "exp"
            | "ln"
            | "log2"
            | "log10"
            | "to_radians"
            | "to_degrees"
    )
}

/// Iterator and slice methods that run their closure on single elements. The accumulator of `fold`
/// and the pairs of `windows` are something else.
pub fn visits_elements(method: &str) -> bool {
    matches!(
        method,
        "sort_by"
            | "sort_unstable_by"
            | "min_by"
            | "max_by"
            | "is_sorted_by"
            | "binary_search_by"
            | "for_each"
            | "map"
            | "filter"
            | "any"
            | "all"
            | "position"
            | "find"
            | "retain"
    )
}

struct Reader<'m, 'a> {
    m: &'m Module<'a>,
    closure: &'m Closure,
    params: Vec<Range>,
    binders: Vec<(Range, Binder)>,
}

/// The part of an element that the expression `r` inside `closure` stands for.
pub fn part<'a>(m: &Module<'a>, closure: &Closure, r: Range) -> Option<Part<'a>> {
    let reader = Reader {
        m,
        closure,
        params: split_commas(&m.toks, closure.head.0, closure.head.1, true),
        binders: binders(m, closure.body),
    };
    reader.expression(r, MAX_DEPTH)
}

/// The path that the pattern `r` gives to `name`: `&(_, x)` binds `x` to the second field.
fn pattern<'a>(m: &Module<'a>, r: Range, name: &str) -> Option<Vec<&'a str>> {
    const PLACES: [&str; 8] = ["0", "1", "2", "3", "4", "5", "6", "7"];
    let (mut lo, mut hi) = r;
    let mut path = Vec::new();
    for _ in 0..MAX_DEPTH {
        while matches!(m.text(lo), "&" | "mut" | "ref") && lo < hi {
            lo += 1;
        }
        // `a: &f64` gives the element a type.
        hi = top_level(m, (lo, hi), |t| t == ":").unwrap_or(hi);
        if hi == lo + 1 {
            return (m.ident(lo) == Some(name)).then_some(path);
        }
        if m.text(lo) != "(" || close_of(&m.toks, lo) != Some(hi) {
            return None;
        }
        let fields = split_commas(&m.toks, lo + 1, hi - 1, false);
        let at = fields
            .iter()
            .position(|&(a, b)| !m.occurrences(name, (a, b)).is_empty())?;
        path.push(*PLACES.get(at)?);
        (lo, hi) = fields[at];
    }
    None
}

impl<'a> Reader<'_, 'a> {
    fn expression(&self, r: Range, depth: usize) -> Option<Part<'a>> {
        let depth = depth.checked_sub(1)?;
        let m = self.m;
        let inner = referent(m, r);
        if inner.0 >= inner.1 {
            return None;
        }
        let computed = |part: Part<'a>| Part {
            exact: false,
            ..part
        };
        // `*a` is the float inside a wrapper.
        let plain = (r.0..inner.0).all(|k| m.text(k) != "*");
        let part = match root(m, inner) {
            // One NaN is enough. The other side only has to be computed without a call.
            Root::Binary {
                op: "+" | "-" | "*" | "/",
                left,
                right,
            } => {
                let quiet = |r: Range| (r.0..r.1).all(|k| m.text(k) != "(");
                match (self.expression(left, depth), self.expression(right, depth)) {
                    (Some(part), other) if other.is_some() || quiet(right) => computed(part),
                    (None, Some(part)) if quiet(left) => computed(part),
                    _ => return None,
                }
            }
            Root::Binary {
                op: "as",
                left,
                right,
            } if right.1 == right.0 + 1 && matches!(m.text(right.0), "f64" | "f32") => {
                computed(self.expression(left, depth)?)
            }
            Root::Prefix { op: "-", operand } => computed(self.expression(operand, depth)?),
            Root::Chain => self.chain(inner, depth)?,
            _ => return None,
        };
        Some(if plain { part } else { computed(part) })
    }

    fn chain(&self, (lo, hi): Range, depth: usize) -> Option<Part<'a>> {
        let m = self.m;
        let (mut part, mut i) = if m.text(lo) == "(" {
            let end = close_of(&m.toks, lo)?;
            (self.expression((lo, end), depth)?, end)
        } else {
            (self.name(m.ident(lo)?, lo, depth)?, lo + 1)
        };
        while i < hi {
            match m.text(i) {
                "." if m.text(i + 2) == "(" => {
                    let end = close_of(&m.toks, i + 2)?;
                    let args = split_commas(&m.toks, i + 3, end - 1, false);
                    let literal = |&(a, b): &Range| {
                        let a = a + usize::from(m.text(a) == "-");
                        b == a + 1 && m.toks[a].kind == Kind::Num
                    };
                    match (m.text(i + 1), &args[..]) {
                        ("clone" | "to_owned", []) => {}
                        (name, []) if keeps_nan(name) => part.exact = false,
                        ("clamp", [_, _]) if args.iter().all(literal) => part.exact = false,
                        _ => return None,
                    }
                    i = end;
                }
                "." => {
                    part.path.push(m.toks.get(i + 1)?.text);
                    i += 2;
                }
                "[" => {
                    part.path.push("[]");
                    i = close_of(&m.toks, i)?;
                }
                _ => return None,
            }
        }
        Some(part)
    }

    /// The part a name stands for where it is read at token `at`.
    fn name(&self, name: &str, at: usize, depth: usize) -> Option<Part<'a>> {
        let m = self.m;
        let body = self.closure.body;
        let assigned = m.occurrences(name, body).iter().any(|&k| {
            let introduced = self.binders.iter().any(|(r, _)| r.0 <= k && k < r.1);
            !introduced && writes(m, k, body.1)
        });
        if assigned {
            return None;
        }
        // The latest binding in front of the read hides the earlier ones.
        let local = self
            .binders
            .iter()
            .filter(|(r, _)| r.0 < at && !m.occurrences(name, *r).is_empty())
            .filter(|(r, kind)| *kind != Binder::Declaration || statement_end(m, r.0, body.1) <= at)
            .max_by_key(|(r, _)| r.0);
        if let Some(&(r, kind)) = local {
            let bare = kind == Binder::Declaration
                && m.occurrences(name, r).first().is_some_and(|&k| {
                    (r.0..k).all(|j| m.text(j) == "mut") && matches!(m.text(k + 1), "=" | ":")
                })
                && m.text(r.1) == "=";
            let end = statement_end(m, r.0, body.1);
            return (bare && self.encloses(r.0, at))
                .then(|| self.expression((r.1 + 1, end), depth))?;
        }
        let found = self
            .params
            .iter()
            .enumerate()
            .find(|(_, r)| !m.occurrences(name, **r).is_empty());
        let (param, &r) = found?;
        Some(Part {
            param,
            path: pattern(m, r, name)?,
            exact: true,
        })
    }

    /// The block around token `from` is still open at `at`.
    fn encloses(&self, from: usize, at: usize) -> bool {
        let mut depth = 0i32;
        (from..at).all(|k| {
            match self.m.text(k) {
                "{" => depth += 1,
                "}" => depth -= 1,
                _ => {}
            }
            depth >= 0
        })
    }
}

/// `.map(|x| ..)` at token `k`: its end, and the part of the element it hands on.
pub fn mapped<'a>(m: &Module<'a>, k: usize) -> Option<(Range, Part<'a>)> {
    if m.text(k) != "map" || m.text(k.wrapping_sub(1)) != "." || m.text(k + 1) != "(" {
        return None;
    }
    let end = close_of(&m.toks, k + 1)?;
    let closure = closure_at(m, k + 2, end - 1).filter(|c| c.body.1 + 1 >= end - 1)?;
    let block = m.text(closure.body.0.wrapping_sub(1)) == "{";
    let found = (!block).then(|| part(m, &closure, closure.body))??;
    Some(((k, end), found))
}

/// The elements of the collection type `ty`.
pub fn element(ty: &str) -> Option<&str> {
    let ty = ty.trim_start_matches(['&', ' ']);
    let ty = ty.strip_prefix("mut").unwrap_or(ty).trim_start();
    if let Some(inner) = ty.strip_prefix('[').and_then(|t| t.strip_suffix(']')) {
        return Some(inner.split(';').next().unwrap_or(inner));
    }
    ["Vec<", "VecDeque<"]
        .iter()
        .find_map(|head| ty.strip_prefix(head)?.strip_suffix('>'))
}

fn split_type(ty: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut from = 0;
    for (i, c) in ty.char_indices() {
        match c {
            '(' | '[' | '<' => depth += 1,
            ')' | ']' | '>' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(&ty[from..i]);
                from = i + 1;
            }
            _ => {}
        }
    }
    out.push(&ty[from..]);
    out
}

/// The part of the type `ty` behind `path` is a float in every declaration of the repository.
pub fn is_float(p: &Program<'_>, ty: &str, path: &[&str]) -> bool {
    let ty = ty.trim_start_matches(['&', ' ']).trim();
    let Some((step, rest)) = path.split_first() else {
        return matches!(ty, "f64" | "f32");
    };
    if *step == "[]" {
        return element(ty).is_some_and(|inner| is_float(p, inner, rest));
    }
    if let Some(fields) = ty.strip_prefix('(').and_then(|t| t.strip_suffix(')')) {
        let at = step.parse::<usize>().ok();
        return at
            .and_then(|at| split_type(fields).get(at).copied())
            .is_some_and(|field| is_float(p, field, rest));
    }
    let name = ty.rsplit("::").next().unwrap_or(ty);
    let mut found = false;
    for m in p.modules.iter().filter(|m| m.lang == Lang::Rust) {
        for &k in m.occurrences("struct", (0, m.toks.len())) {
            if m.text(k + 1) != name {
                continue;
            }
            found = true;
            let Some(end) = close_of(&m.toks, k + 2).filter(|_| m.text(k + 2) == "{") else {
                return false;
            };
            let field = (k + 3..end).find(|&j| m.text(j) == *step && m.text(j + 1) == ":");
            let ty = field.map(|j| {
                let stop = top_level(m, (j + 2, end - 1), |t| t == ",").unwrap_or(end - 1);
                (j + 2..stop).map(|t| m.text(t)).collect::<String>()
            });
            if !ty.is_some_and(|ty| is_float(p, &ty, rest)) {
                return false;
            }
        }
    }
    found
}
