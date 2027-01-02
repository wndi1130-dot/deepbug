//! Universal facts at one token: conditions that hold on every execution that reaches it.
//!
//! A replay follows one assignment. Here the question is the opposite one, so nothing is evaluated.
//! A condition counts when it dominates the site, and only if none of its variables can change in
//! the whole function. Values are compared as [`Term`]s, in which locals that are bound once stand
//! for their definition.

use std::cell::Cell;
use std::collections::HashSet;
use std::sync::Arc;

use crate::symbolic::eval::literal;
use crate::symbolic::lex::{Kind, Lang, close_of, unescape};
use crate::symbolic::module::{Func, Module, Names, Param, Ty, parse_num, split_commas};
use crate::symbolic::replay::{if_chain, match_arms, names, writes};
use crate::symbolic::scan::{self, Range, block_open, statement_end, top_level};
use crate::symbolic::term::{Root, Term, referent, root, ungrouped};

const MAX_DEPTH: usize = 24;
/// Nested parentheses and operators followed inside one divisor.
const MAX_NESTING: usize = 32;
/// Nodes of one term. A definition that uses another one twice doubles the size of its value.
const MAX_NODES: u32 = 512;

/// How a name that never changes got its value.
#[derive(Clone, Copy)]
enum Binding {
    Param,
    /// `let x = rhs`.
    Value(usize, Range),
    /// `Some(x)` matched against an expression.
    Payload(usize, Range),
    Opaque(usize),
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Binder {
    Declaration,
    /// A match arm, with the matched expression.
    Arm(Range),
    Other,
}

pub struct Facts<'m, 'a> {
    m: &'m Module<'a>,
    f: &'m Func<'a>,
    site: usize,
    names: Arc<Names<'a>>,
    /// Names that code inside a template hands to a call.
    lent: HashSet<&'a str>,
    /// Token ranges in which a name is introduced, not read.
    binders: Vec<(Range, Binder)>,
    relations: Vec<(Term<'a>, &'static str, Term<'a>)>,
    atoms: Vec<(Term<'a>, bool)>,
    /// The conditions behind the facts above. None of them is a conjunction or a disjunction.
    conditions: Vec<(Range, bool)>,
}

impl<'m, 'a> Facts<'m, 'a> {
    pub fn at(m: &'m Module<'a>, f: &'m Func<'a>, site: usize) -> Self {
        let mut facts = Self {
            m,
            f,
            site,
            names: names(m, f.body),
            lent: (f.body.0..f.body.1)
                .flat_map(|i| scan::interpolated_effects(m, i))
                .map(|(name, _)| name)
                .collect(),
            binders: binders(m, f.body),
            relations: Vec::new(),
            atoms: Vec::new(),
            conditions: Vec::new(),
        };
        facts.collect(f.body.0, f.body.1, MAX_DEPTH);
        facts
    }

    fn has(&self, r: Range) -> bool {
        r.0 <= self.site && self.site < r.1
    }

    fn param(&self, name: &str) -> Option<&'m Param<'a>> {
        self.f.params.iter().find(|p| p.name == name)
    }

    // ---- names -----------------------------------------------------------------------------

    /// The binding of a name that keeps its value from its introduction to the end of the function.
    fn binding(&self, name: &str) -> Option<Binding> {
        let m = self.m;
        if self.names.unstable.contains(name) {
            return None;
        }
        let param = self.param(name);
        let scalar = param.is_some_and(|p| {
            matches!(p.class, Ty::Uint | Ty::Int | Ty::Float | Ty::Bool | Ty::Str)
        });
        if !scalar && self.lent.contains(name) {
            return None;
        }
        let mut local = None;
        for &k in m.occurrences(name, self.f.body) {
            if matches!(m.text(k.wrapping_sub(1)), "." | "?.") {
                continue;
            }
            let introduced = self
                .binders
                .iter()
                .find(|(r, _)| r.0 <= k && k < r.1)
                .map(|(r, kind)| (*r, *kind));
            if let Some((r, kind)) = introduced {
                if local.is_some() || param.is_some() {
                    return None;
                }
                local = Some(self.source(k, r, kind));
                continue;
            }
            let assigned = writes(m, k, self.f.body.1);
            if assigned && m.lang == Lang::Python && local.is_none() && param.is_none() {
                let start = k == self.f.body.0 || matches!(m.text(k - 1), ";" | "{" | "}");
                let end = statement_end(m, k, self.f.body.1);
                if !start || m.text(k + 1) != "=" {
                    return None;
                }
                local = Some(Binding::Value(k, (k + 2, end)));
                continue;
            }
            // `let a = a + 1` reads an earlier `a`. One name then stands for two values.
            if let Some(Binding::Value(_, rhs) | Binding::Payload(_, rhs)) = local
                && rhs.0 <= k
                && k < rhs.1
            {
                return None;
            }
            // `t.truncate(7)` at the site has not run yet when its offset is checked.
            let own = m.text(k + 1) == "." && k + 3 == self.site;
            let shared = match m.lang {
                Lang::Rust => self.names.mutable.contains(name),
                _ => !scalar,
            };
            let mutated = shared && !own && self.touched(k);
            if assigned || mutated {
                return None;
            }
        }
        match param {
            Some(_) => Some(Binding::Param),
            None => local,
        }
    }

    /// The object named at `k` runs a method that may change it, or is handed to other code.
    fn touched(&self, k: usize) -> bool {
        scan::calls_mutator(self.m, k, self.f.body.1) || scan::passed_on(self.m, k)
    }

    /// Nothing in the function changes the object behind a shared reference. Numbers, strings and
    /// slices cannot change there, and neither can what is computed from them. Any other type may.
    fn steady(&self, t: &Term<'a>) -> bool {
        let Some((name, at)) = t.base().filter(|_| self.m.lang == Lang::Rust) else {
            return true;
        };
        let plain = |name: &str| {
            self.param(name).is_some_and(|p| {
                !matches!(p.class, Ty::Other | Ty::Untyped) || p.ty.contains("NonZero")
            })
        };
        let derived = || match self.binding(name) {
            Some(Binding::Value(_, rhs) | Binding::Payload(_, rhs)) => {
                self.m.ident(referent(self.m, rhs).0).is_some_and(plain)
            }
            _ => false,
        };
        plain(name)
            || at.is_some() && derived()
            || !self
                .m
                .occurrences(name, self.f.body)
                .iter()
                .any(|&k| k + 3 != self.site && self.touched(k))
    }

    fn source(&self, k: usize, r: Range, kind: Binder) -> Binding {
        let m = self.m;
        if let Binder::Arm(subject) = kind {
            let payload =
                k == r.0 + 2 && r.1 == k + 2 && m.text(r.0) == "Some" && m.text(k + 1) == ")";
            return if payload {
                Binding::Payload(k, subject)
            } else {
                Binding::Opaque(k)
            };
        }
        if kind != Binder::Declaration || m.text(r.1) != "=" && m.text(r.1) != ":=" {
            return Binding::Opaque(k);
        }
        let end = top_level(m, (r.1 + 1, self.f.body.1), |t| {
            matches!(t, ";" | "{" | "else" | "&&")
        })
        .unwrap_or(self.f.body.1);
        let rhs = (r.1 + 1, end);
        // `let x: T = ..` and a bare name bind the whole value.
        let bare = (r.0..k).all(|i| m.text(i) == "mut");
        if bare && matches!(m.text(k + 1), "=" | ":" | ":=") {
            return Binding::Value(k, rhs);
        }
        let payload = k == r.0 + 2
            && m.text(r.0) == "Some"
            && m.text(k + 1) == ")"
            && r.1 == k + 2
            // A `while let` binds another value in every round.
            && m.text(r.0.wrapping_sub(2)) != "while";
        if payload {
            Binding::Payload(k, rhs)
        } else {
            Binding::Opaque(k)
        }
    }

    /// Nothing in the function or the module gives this builtin name another meaning.
    fn builtin(&self, name: &str) -> bool {
        self.param(name).is_none()
            && !scan::rebound(self.m, name)
            && !self.introduces(name)
            && !self.m.consts.contains_key(name)
    }

    /// `name` is a parameter that still holds what the caller passed.
    pub fn untouched(&self, name: &str) -> bool {
        matches!(self.binding(name), Some(Binding::Param))
    }

    /// The expression that gives the local `name` its only value.
    pub fn defined(&self, name: &str) -> Option<Range> {
        match self.binding(name) {
            Some(Binding::Value(_, rhs)) => Some(rhs),
            _ => None,
        }
    }

    /// The name belongs to the function: a parameter, a local or an assigned variable.
    pub fn local(&self, name: &str) -> bool {
        self.param(name).is_some() || self.introduces(name)
    }

    /// The function declares or assigns `name` itself.
    fn introduces(&self, name: &str) -> bool {
        let m = self.m;
        m.occurrences(name, self.f.body).iter().any(|&k| {
            writes(m, k, self.f.body.1) || self.binders.iter().any(|(r, _)| r.0 <= k && k < r.1)
        })
    }

    // ---- terms -----------------------------------------------------------------------------

    /// The expression with every variable fixed, or `None` when the value could change or the
    /// expression does more than compute.
    pub fn term(&self, r: Range) -> Option<Term<'a>> {
        self.term_at(r, MAX_DEPTH, &Cell::new(MAX_NODES))
    }

    fn term_at(&self, r: Range, depth: usize, nodes: &Cell<u32>) -> Option<Term<'a>> {
        let m = self.m;
        let depth = depth.checked_sub(1)?;
        nodes.set(nodes.get().checked_sub(1)?);
        let r = referent(m, r);
        let inner = |r: Range| self.term_at(r, depth, nodes);
        match root(m, r) {
            Root::Binary {
                op: "as",
                left,
                right,
            } => {
                let value = inner(left)?;
                let ty = m.ident(right.0).filter(|_| right.1 == right.0 + 1)?;
                Some(if self.widens(&value, ty) {
                    value
                } else {
                    Term::Cast(Box::new(value), ty)
                })
            }
            Root::Binary { op, left, right } => Some(Term::Binary(
                op,
                Box::new(inner(left)?),
                Box::new(inner(right)?),
            )),
            Root::Prefix { op, operand } => {
                let value = inner(operand)?;
                match (op, value) {
                    ("-", Term::Num(n)) => Some(Term::Num(-n)),
                    ("-", value) => Some(Term::Neg(Box::new(value))),
                    ("!" | "not", value) => Some(Term::Not(Box::new(value))),
                    _ => None,
                }
            }
            Root::Chain => self.chain(r, depth, nodes),
            Root::Opaque => None,
        }
    }

    /// An operand with its postfix operators, from the inside out.
    fn chain(&self, (lo, hi): Range, depth: usize, nodes: &Cell<u32>) -> Option<Term<'a>> {
        let m = self.m;
        let arguments = |open: usize| {
            let close = close_of(&m.toks, open).filter(|&c| c <= hi)?;
            Some((split_commas(&m.toks, open + 1, close - 1, false), close))
        };
        let values = |args: &[Range]| -> Option<Vec<Term<'a>>> {
            args.iter()
                .map(|&r| self.term_at(r, depth, nodes))
                .collect()
        };
        let (mut term, mut i) = self.head((lo, hi), depth, nodes)?;
        while i < hi {
            (term, i) = match m.text(i) {
                "." => {
                    let name = m.toks.get(i + 1)?.text;
                    if i + 2 >= hi || m.text(i + 2) != "(" {
                        (self.field(term, name)?, i + 2)
                    } else {
                        let (args, close) = arguments(i + 2)?;
                        // `NonZeroU32::get` is fixed, `Cell::get` is not.
                        let fixed = name != "get" || !args.is_empty() || self.nonzero_type(&term);
                        let term = match name {
                            "unwrap" | "expect" if m.lang == Lang::Rust => {
                                Term::Payload(Box::new(term))
                            }
                            // Any pattern yields the offset of a character.
                            "find" | "rfind" if args.len() == 1 => {
                                let pattern = self
                                    .term_at(args[0], depth, nodes)
                                    .unwrap_or(Term::Opaque(args[0].0));
                                Term::Method(Box::new(term), name, vec![pattern])
                            }
                            _ if term == Term::Name("Math", None) => {
                                Term::Call(name, values(&args)?)
                            }
                            _ if fixed && pure_method(name) && self.steady(&term) => {
                                Term::Method(Box::new(term), name, values(&args)?)
                            }
                            _ => return None,
                        };
                        (term, close)
                    }
                }
                // An element of a slice that cannot change. Other languages share elements.
                "[" if m.lang == Lang::Rust => {
                    let (args, close) = arguments(i)?;
                    let [index] = args[..] else {
                        return None;
                    };
                    let index = self.term_at(index, depth, nodes)?;
                    (Term::Index(Box::new(term), Box::new(index)), close)
                }
                "?" => (Term::Payload(Box::new(term)), i + 1),
                "!" if m.lang == Lang::Web => (term, i + 1),
                _ => return None,
            };
        }
        Some(term)
    }

    /// The operand in front of the first postfix operator, and where that operator starts.
    fn head(&self, r: Range, depth: usize, nodes: &Cell<u32>) -> Option<(Term<'a>, usize)> {
        let (m, at) = (self.m, r.0);
        let t = m.toks.get(at)?;
        match t.kind {
            Kind::Num => Some((Term::Num(exact(parse_num(t.text, m.lang)?)?), at + 1)),
            Kind::Str | Kind::Char => Some((Term::Str(literal(t, m.lang)?), at + 1)),
            Kind::Punct if t.is("(") => {
                let close = close_of(&m.toks, at)?;
                Some((self.term_at((at + 1, close - 1), depth, nodes)?, close))
            }
            Kind::Ident if m.text(at + 1) == "::" && at + 1 < r.1 => self.path(r, depth, nodes),
            Kind::Ident if m.text(at + 1) == "(" && at + 1 < r.1 => {
                let known = matches!(
                    (m.lang, t.text),
                    (Lang::Python, "len" | "min" | "max" | "abs")
                        | (Lang::Go, "len" | "min" | "max")
                );
                if !known || !self.builtin(t.text) {
                    return None;
                }
                let close = close_of(&m.toks, at + 1)?;
                let args = split_commas(&m.toks, at + 2, close - 1, false)
                    .into_iter()
                    .map(|a| self.term_at(a, depth, nodes))
                    .collect::<Option<_>>()?;
                Some((Term::Call(t.text, args), close))
            }
            Kind::Ident => Some((self.name(at, depth, nodes)?, at + 1)),
            _ => None,
        }
    }

    /// `u32::MAX`, or a call such as `std::cmp::max(a, b)`.
    fn path(&self, r: Range, depth: usize, nodes: &Cell<u32>) -> Option<(Term<'a>, usize)> {
        let m = self.m;
        let mut words = vec![m.ident(r.0)?];
        let mut i = r.0 + 1;
        while i < r.1 && m.text(i) == "::" {
            words.push(m.ident(i + 1)?);
            i += 2;
        }
        let (last, owners) = words.split_last()?;
        if i < r.1 && m.text(i) == "(" {
            let numeric = matches!(
                *owners.last()?,
                "cmp"
                    | "u8"
                    | "u16"
                    | "u32"
                    | "u64"
                    | "u128"
                    | "usize"
                    | "i8"
                    | "i16"
                    | "i32"
                    | "i64"
                    | "i128"
                    | "isize"
                    | "f32"
                    | "f64"
            );
            if !numeric || !matches!(*last, "min" | "max") {
                return None;
            }
            let close = close_of(&m.toks, i)?;
            let args = split_commas(&m.toks, i + 1, close - 1, false)
                .into_iter()
                .map(|a| self.term_at(a, depth, nodes))
                .collect::<Option<_>>()?;
            return Some((Term::Call(last, args), close));
        }
        let constant = !last.contains(char::is_lowercase);
        constant.then_some((Term::Path(words), i))
    }

    fn name(&self, at: usize, depth: usize, nodes: &Cell<u32>) -> Option<Term<'a>> {
        let m = self.m;
        let name = m.ident(at)?;
        match name {
            "true" | "True" => return Some(Term::Bool(true)),
            "false" | "False" => return Some(Term::Bool(false)),
            "Object" | "Math" if m.lang == Lang::Web => {
                return self.builtin(name).then_some(Term::Name(name, None));
            }
            "self" if m.lang == Lang::Rust => {
                let changes = self.names.mutable.contains(name);
                return (!changes).then_some(Term::Name(name, None));
            }
            _ => {}
        }
        match self.binding(name) {
            Some(Binding::Param) => Some(Term::Name(name, None)),
            Some(Binding::Value(k, rhs)) => Some(
                self.term_at(rhs, depth, nodes)
                    .unwrap_or(Term::Name(name, Some(k))),
            ),
            Some(Binding::Payload(k, rhs)) => Some(
                self.term_at(rhs, depth, nodes)
                    .map_or(Term::Name(name, Some(k)), |t| Term::Payload(Box::new(t))),
            ),
            Some(Binding::Opaque(k)) => Some(Term::Name(name, Some(k))),
            // A module constant. Anything else is unknown or can change.
            None if !self.introduces(name) && self.param(name).is_none() => {
                let n = m.consts.get(name).copied()?.as_f64()?;
                Some(Term::Num(exact(n)?))
            }
            None => None,
        }
    }

    fn field(&self, owner: Term<'a>, name: &'a str) -> Option<Term<'a>> {
        let known = self.m.lang == Lang::Rust || matches!(name, "length" | "size");
        known.then(|| Term::Field(Box::new(owner), name))
    }

    fn nonzero_type(&self, t: &Term<'a>) -> bool {
        matches!(t, Term::Name(name, None) if self.param(name).is_some_and(|p| p.ty.contains("NonZero")))
    }

    /// Converting `value` to `ty` keeps it on every supported Rust target width
    /// (`usize` is guaranteed `>= 16` bits and `<= 64` bits; `u64 as usize` can truncate on 32-bit).
    fn widens(&self, value: &Term<'a>, ty: &str) -> bool {
        let min_width = |t: &str| match t {
            "u8" => Some(8),
            "u16" | "usize" => Some(16),
            "u32" => Some(32),
            "u64" => Some(64),
            "u128" => Some(128),
            _ => None,
        };
        let max_width = |t: &str| match t {
            "u8" => Some(8),
            "u16" => Some(16),
            "u32" => Some(32),
            "usize" | "u64" => Some(64),
            "u128" => Some(128),
            _ => None,
        };
        let Some(to_min) = min_width(ty) else {
            return false;
        };
        if value.measured().is_some() && matches!(ty, "usize" | "u64" | "u128") {
            return true;
        }
        let Term::Name(name, None) = value else {
            return false;
        };
        let Some(from_ty) = self.param(name).map(|p| p.ty.trim_start_matches('&')) else {
            return false;
        };
        from_ty == ty || max_width(from_ty).is_some_and(|from_max| from_max <= to_min)
    }

    /// The expression is this parameter, unchanged since the call. For an optional parameter the
    /// payload counts, because `None` never gets this far.
    pub fn parameter(&self, r: Range) -> Option<&'a str> {
        self.parameter_named(&self.term(r)?)
    }

    pub fn parameter_named(&self, t: &Term<'a>) -> Option<&'a str> {
        let (name, unwrapped) = match t {
            Term::Name(name, None) => (*name, false),
            Term::Payload(inner) => match **inner {
                Term::Name(name, None) => (name, true),
                _ => return None,
            },
            _ => return None,
        };
        // Only an `Option` has to be unwrapped. Elsewhere the name is the value.
        self.param(name)
            .filter(|p| !p.variadic && unwrapped == (p.optional && self.m.lang == Lang::Rust))
            .map(|p| p.name)
    }

    /// The expression is the length of this parameter.
    pub fn length_of(&self, r: Range) -> Option<&'a str> {
        self.parameter_named(self.term(r)?.measured()?)
    }

    /// The expression a bare name stands for, if the name is bound once and never changes. A
    /// reference to the name stands for the same value.
    pub fn definition(&self, r: Range) -> Range {
        let mut r = r;
        for _ in 0..8 {
            let inner = referent(self.m, r);
            let Some(name) = self.m.ident(inner.0).filter(|_| inner.1 == inner.0 + 1) else {
                break;
            };
            match self.binding(name) {
                Some(Binding::Value(_, rhs)) if rhs.0 < rhs.1 => r = rhs,
                _ => break,
            }
        }
        r
    }

    /// A dominating condition other than "not empty" mentions one of these names.
    pub fn conditioned_on(&self, names: &[&str]) -> bool {
        self.conditions.iter().any(|&((lo, hi), holds)| {
            let nonempty = holds && hi == lo + 1;
            !nonempty && self.m.mentions((lo, hi), names)
        })
    }

    pub fn constant(&self, r: Range) -> Option<f64> {
        self.term(r)?.number()
    }

    pub fn is_zero(&self, r: Range) -> bool {
        self.constant(r) == Some(0.0)
    }

    pub fn is_length(&self, of: Range, r: Range) -> bool {
        match (self.term(of), self.term(r)) {
            (Some(s), Some(i)) => i == s.length(),
            _ => false,
        }
    }

    // ---- dominating conditions -------------------------------------------------------------

    fn assume(&mut self, r: Range, holds: bool, depth: usize) {
        let m = self.m;
        let Some(depth) = depth.checked_sub(1) else {
            return;
        };
        let (lo, hi) = ungrouped(m, r);
        if lo >= hi || top_level(m, (lo, hi), |t| matches!(t, "let" | "," | "=" | ":=")).is_some() {
            // G3-S04: Rust `if let` chains only. Never split JS/TS/Py/Go conditions across
            // lower-precedence `||`, `,`, `:=`, or non-`let` assignment `=`.
            if holds
                && m.lang == Lang::Rust
                && lo < hi
                && top_level(m, (lo, hi), |t| matches!(t, "||" | "," | ":=")).is_none()
                && top_level(m, (lo, hi), |t| t == "&&").is_some()
            {
                let segs = parts(m, (lo, hi), &["&&"]);
                if segs
                    .iter()
                    .all(|&p| m.text(p.0) == "let" || top_level(m, p, |t| t == "=").is_none())
                {
                    for part in segs {
                        if m.text(part.0) != "let" {
                            self.assume(part, true, depth);
                        }
                    }
                }
            }
            return;
        }
        let (op, sides) = match root(m, (lo, hi)) {
            // A ternary or a closure is neither a conjunction nor a comparison.
            Root::Opaque => {
                self.conditions.push(((lo, hi), holds));
                return;
            }
            Root::Binary {
                op: op @ ("&&" | "and" | "||" | "or"),
                ..
            } => {
                // No operator at the top binds weaker, so every one of this kind is an operand
                // boundary.
                if holds == matches!(op, "&&" | "and") {
                    for part in parts(m, (lo, hi), &[op]) {
                        self.assume(part, holds, depth);
                    }
                } else {
                    self.conditions.push(((lo, hi), holds));
                }
                return;
            }
            Root::Prefix {
                op: "!" | "not",
                operand,
            } => {
                self.assume(operand, !holds, depth);
                return;
            }
            Root::Binary { op, left, right } => (op, Some((left, right))),
            _ => ("", None),
        };
        self.conditions.push(((lo, hi), holds));
        let relation = match (op, holds) {
            ("==" | "===", true) | ("!=" | "!==", false) => "==",
            ("==" | "===", false) | ("!=" | "!==", true) => "!=",
            ("<", true) | (">=", false) => "<",
            ("<=", true) | (">", false) => "<=",
            (">", true) | ("<=", false) => ">",
            (">=", true) | ("<", false) => ">=",
            _ => {
                if let Some(t) = self.term((lo, hi)) {
                    self.atoms.push((t, holds));
                }
                return;
            }
        };
        if let Some((left, right)) = sides {
            self.relate(left, relation, right);
        }
    }

    fn relate(&mut self, left: Range, op: &'static str, right: Range) {
        if let (Some(a), Some(b)) = (self.term(left), self.term(right)) {
            self.relations.push((a, op, b));
        }
    }

    /// Conditions established by the statements of `[lo, hi)` in front of the site.
    fn collect(&mut self, lo: usize, hi: usize, depth: usize) {
        let m = self.m;
        let Some(depth) = depth.checked_sub(1) else {
            return;
        };
        let known = (
            self.relations.len(),
            self.atoms.len(),
            self.conditions.len(),
        );
        let mut i = lo;
        // Labels of the statement at `i`.
        let mut labels: Vec<&str> = Vec::new();
        while i < hi && i <= self.site {
            if matches!(m.text(i), ";" | "}" | ",") {
                labels.clear();
                i += 1;
                continue;
            }
            let target = scan::label_at(m, i);
            // Control can arrive here without passing the statements above.
            let entered = match (m.lang, target) {
                (Lang::Go, Some((label, _))) => m
                    .occurrences(label, self.f.body)
                    .iter()
                    .any(|&k| m.text(k.wrapping_sub(1)) == "goto"),
                (Lang::Go | Lang::Web, None) => matches!(m.text(i), "case" | "default"),
                _ => false,
            };
            if entered {
                self.relations.truncate(known.0);
                self.atoms.truncate(known.1);
                self.conditions.truncate(known.2);
            }
            if let Some((label, inner)) = target {
                labels.push(label);
                i = inner;
                continue;
            }
            let labels = std::mem::take(&mut labels);
            match m.text(i) {
                "if" => {
                    let Some(chain) = if_chain(m, i) else {
                        return;
                    };
                    if self.has((i, chain.end)) {
                        self.branch(&chain, depth);
                        return;
                    }
                    // Falling through means that no earlier branch was taken.
                    let mut exhaustive = true;
                    for (cond, body) in &chain.branches {
                        match cond {
                            Some(c) if exhaustive && diverges(m, *body, &labels) => {
                                self.assume(after_init(m, *c), false, MAX_DEPTH);
                            }
                            None if chain.branches.len() == 2 && diverges(m, *body, &labels) => {
                                if let Some(c) = chain.branches[0].0 {
                                    self.assume(after_init(m, c), true, MAX_DEPTH);
                                }
                            }
                            _ => exhaustive = false,
                        }
                    }
                    i = chain.end;
                    continue;
                }
                "while" => {
                    let body = if m.lang == Lang::Web {
                        close_of(&m.toks, i + 1).map(|c| ((i + 2, c - 1), c))
                    } else {
                        block_open(m, i + 1).map(|open| {
                            let colon = usize::from(m.lang == Lang::Python);
                            ((i + 1, open - colon), open)
                        })
                    };
                    let Some((cond, open)) = body else {
                        return;
                    };
                    if self.has(cond) {
                        self.within(cond.0, cond.1, depth);
                        return;
                    }
                    let end = close_of(&m.toks, open).unwrap_or(hi);
                    if self.has((open, end)) {
                        self.assume(cond, true, MAX_DEPTH);
                        self.collect(open + 1, end - 1, depth);
                        return;
                    }
                    i = if m.text(open) == "{" {
                        end
                    } else {
                        statement_end(m, i, hi)
                    };
                    continue;
                }
                "for" if m.lang == Lang::Rust => {
                    let Some(open) = block_open(m, i + 1) else {
                        return;
                    };
                    let end = close_of(&m.toks, open).unwrap_or(hi);
                    if self.has((open, end)) {
                        self.counter(i, open);
                        self.collect(open + 1, end - 1, depth);
                        return;
                    }
                    if !self.has((i, open)) {
                        i = end;
                        continue;
                    }
                }
                _ if scan::assertion_at(m, i) && !m.text(i).starts_with("debug_") => {
                    let end = statement_end(m, i, hi);
                    if self.has((i, end)) {
                        return;
                    }
                    self.asserted(i, end);
                    i = end;
                    continue;
                }
                _ => {}
            }
            let end = self.compound_end(i, hi);
            if self.has((i, end)) {
                self.within(i, end, depth);
                return;
            }
            i = end.max(i + 1);
        }
    }

    /// End of a statement, where a block ends one as well as a separator does.
    fn compound_end(&self, i: usize, hi: usize) -> usize {
        let m = self.m;
        let block = matches!(
            m.text(i),
            "for"
                | "while"
                | "loop"
                | "match"
                | "switch"
                | "try"
                | "with"
                | "unsafe"
                | "{"
                | "do"
                | "select"
                | "def"
                | "class"
                | "function"
                | "fn"
                | "impl"
                | "struct"
                | "enum"
                | "except"
                | "catch"
                | "finally"
                | "else"
        );
        if block
            && let Some(end) = block_open(m, i).and_then(|open| close_of(&m.toks, open))
            && end <= hi
        {
            return end;
        }
        statement_end(m, i, hi)
    }

    fn asserted(&mut self, at: usize, end: usize) {
        let m = self.m;
        let (lo, hi) = if m.lang == Lang::Python {
            (at + 1, end)
        } else {
            let open = at + 1 + usize::from(m.text(at + 1) == "!");
            match close_of(&m.toks, open) {
                Some(close) => (open + 1, close - 1),
                None => return,
            }
        };
        let args = split_commas(&m.toks, lo, hi, false);
        match (m.text(at), &args[..]) {
            ("assert_eq", [a, b, ..]) => self.relate(*a, "==", *b),
            ("assert_ne", [a, b, ..]) => self.relate(*a, "!=", *b),
            (_, [cond, ..]) => self.assume(*cond, true, MAX_DEPTH),
            _ => {}
        }
    }

    /// `for i in a..b`: the counter never falls below `a`.
    fn counter(&mut self, at: usize, open: usize) {
        let m = self.m;
        if m.ident(at + 1).is_none() || m.text(at + 2) != "in" {
            return;
        }
        let Some(dots) = top_level(m, (at + 3, open), |t| matches!(t, ".." | "..=")) else {
            return;
        };
        let plain = top_level(m, (at + 3, open), |t| t == ".").is_none();
        if plain {
            self.relate((at + 1, at + 2), ">=", (at + 3, dots));
        }
    }

    /// The site is inside this `if` chain.
    fn branch(&mut self, chain: &crate::symbolic::replay::Chain, depth: usize) {
        for (cond, body) in &chain.branches {
            let cond = cond.map(|c| after_init(self.m, c));
            if let Some(c) = cond
                && self.has(c)
            {
                self.within(c.0, c.1, depth);
                return;
            }
            if self.has(*body) {
                if let Some(c) = cond {
                    self.assume(c, true, MAX_DEPTH);
                }
                self.collect(body.0, body.1, depth);
                return;
            }
            if let Some(c) = cond {
                self.assume(c, false, MAX_DEPTH);
            }
        }
    }

    /// Short-circuit operators and conditional expressions around the site.
    fn within(&mut self, lo: usize, hi: usize, depth: usize) {
        let m = self.m;
        let Some(depth) = depth.checked_sub(1) else {
            return;
        };
        let python = m.lang == Lang::Python;
        let mut lo = lo;
        if python {
            // `<site> if c else y`, `x if c else <site>`, `[<site> for v in vs if c]`.
            // Split dict `key: value` / slice `a:b:c` at top-level `:` for ternary guards so a
            // value-side `if c else y` never leaks backwards onto a dict key, while preserving
            // comprehension `for ... if ...` guards across both key and value.
            let part = split_commas(&m.toks, lo, hi, false)
                .into_iter()
                .find(|r| self.has(*r))
                .unwrap_or((lo, hi));
            let generator = top_level(m, part, |t| t == "for");
            let ternary_part = match top_level(m, part, |t| t == ":") {
                Some(colon) if generator.is_none_or(|g| colon < g) => {
                    if self.site < colon {
                        (part.0, colon)
                    } else {
                        (colon + 1, part.1)
                    }
                }
                _ => part,
            };
            let scope = if generator.is_some_and(|g| g <= self.site) {
                part
            } else {
                ternary_part
            };
            let word = top_level(m, scope, |t| t == "if").filter(|&k| k > scope.0);
            if let Some(k) = word.filter(|_| generator.is_none_or(|g| g > self.site)) {
                let end = top_level(m, (k + 1, scope.1), |t| matches!(t, "else" | "for" | "if"))
                    .unwrap_or(scope.1);
                if self.site < k {
                    self.assume((k + 1, end), true, MAX_DEPTH);
                } else if m.text(end) == "else" && end < self.site {
                    self.assume((k + 1, end), false, MAX_DEPTH);
                    lo = end + 1;
                }
            }
        }
        let mut pending: Vec<(Range, bool)> = Vec::new();
        let (mut segment, mut or_start, mut and_start) = (lo, lo, lo);
        let mut i = lo;
        while i < hi && i < self.site {
            let t = m.text(i);
            if matches!(t, "(" | "[" | "{") {
                let close = close_of(&m.toks, i).unwrap_or(hi).min(hi);
                if self.site < close {
                    for (r, holds) in pending {
                        self.assume(r, holds, MAX_DEPTH);
                    }
                    if t == "{" {
                        self.collect(i + 1, close - 1, depth);
                    } else {
                        self.within(i + 1, close - 1, depth);
                    }
                    return;
                }
                i = close;
                // The next clause of a Python `match` starts from nothing.
                if t == "{" && python && m.toks[close - 1].kind == Kind::Layout {
                    pending.clear();
                    (segment, or_start, and_start) = (i, i, i);
                }
                continue;
            }
            if t == "if"
                && !python
                && let Some(chain) = if_chain(m, i)
            {
                if self.site < chain.end {
                    for (r, holds) in pending {
                        self.assume(r, holds, MAX_DEPTH);
                    }
                    self.branch(&chain, depth);
                    return;
                }
                i = chain.end;
                continue;
            }
            // The head of a closure holds names, and its body is an expression of its own.
            if matches!(t, "|" | "||" | "lambda")
                && let Some(closure) = scan::closure_at(m, i, hi)
            {
                pending.clear();
                i = closure.body.0 - usize::from(m.text(closure.body.0 - 1) == "{");
                (segment, or_start, and_start) = (i, i, i);
                continue;
            }
            match t {
                "&&" | "and" => {
                    pending.push(((and_start, i), true));
                    and_start = i + 1;
                }
                "||" | "or" => {
                    pending.retain(|(r, _)| r.0 < or_start);
                    pending.push(((or_start, i), false));
                    (or_start, and_start) = (i + 1, i + 1);
                }
                "?" if m.lang == Lang::Web => {
                    let mut nested = 0usize;
                    let mut colon = i + 1;
                    while colon < hi {
                        match m.text(colon) {
                            "?" => nested += 1,
                            ":" if nested == 0 => break,
                            ":" => nested -= 1,
                            "(" | "[" | "{" => {
                                colon = close_of(&m.toks, colon).unwrap_or(hi);
                                continue;
                            }
                            _ => {}
                        }
                        colon += 1;
                    }
                    pending.retain(|(r, _)| r.0 < segment);
                    pending.push(((segment, i), self.site < colon));
                    if self.site >= colon {
                        i = colon;
                    }
                    (segment, or_start, and_start) = (i + 1, i + 1, i + 1);
                }
                "," | ";" | "=" | ":=" | "=>" | "return" => {
                    pending.clear();
                    (segment, or_start, and_start) = (i + 1, i + 1, i + 1);
                }
                _ => {}
            }
            i += 1;
        }
        for (r, holds) in pending {
            self.assume(r, holds, MAX_DEPTH);
        }
    }

    // ---- proofs ----------------------------------------------------------------------------

    /// `a >= b` in exact integer arithmetic over unsigned operands.
    pub fn at_least(&self, a: Range, b: Range) -> bool {
        match (self.term(a), self.term(b)) {
            (Some(a), Some(b)) => self.orders(&a, &b),
            _ => false,
        }
    }

    fn orders(&self, a: &Term<'a>, b: &Term<'a>) -> bool {
        if let Some(k) = b.number() {
            return self.at_least_constant(a, k);
        }
        a == b
            || a.choices("max").contains(&b)
            || b.choices("min").contains(&a)
            || self.relations.iter().any(|(l, op, r)| {
                (l == a && r == b && matches!(*op, ">=" | ">" | "=="))
                    || (l == b && r == a && matches!(*op, "<=" | "<" | "=="))
            })
    }

    /// What the dominating conditions say about `a` and a number.
    fn compared<'t>(&'t self, a: &'t Term<'a>) -> impl Iterator<Item = (&'static str, f64)> + 't {
        self.relations.iter().filter_map(move |(l, op, r)| {
            if l == a {
                Some((*op, r.number()?))
            } else if r == a {
                Some((flip(op), l.number()?))
            } else {
                None
            }
        })
    }

    fn at_least_constant(&self, a: &Term<'a>, k: f64) -> bool {
        let enough = |t: &&Term<'a>| t.number().is_some_and(|n| n >= k);
        if k <= 0.0 || enough(&a) || a.choices("max").iter().any(enough) {
            return true;
        }
        let related = self.compared(a).any(|(op, n)| match op {
            ">=" | "==" => n >= k,
            ">" => n + 1.0 >= k,
            "!=" => n == 0.0 && k <= 1.0,
            _ => false,
        });
        related
            || a.measured().is_some_and(|owner| {
                self.atoms.iter().any(|(t, holds)| match t {
                    Term::Method(of, "is_empty", args) => {
                        !holds && k <= 1.0 && args.is_empty() && **of == *owner
                    }
                    Term::Method(of, "starts_with" | "ends_with", args) => {
                        *holds
                            && **of == *owner
                            && matches!(&args[..], [Term::Str(part)] if part.len() as f64 >= k)
                    }
                    _ => false,
                })
            })
    }

    /// The divisor is not zero, whatever the inputs are.
    pub fn nonzero(&self, r: Range) -> bool {
        self.nonzero_at(r, MAX_NESTING)
    }

    fn nonzero_at(&self, r: Range, depth: usize) -> bool {
        let m = self.m;
        let Some(depth) = depth.checked_sub(1) else {
            return false;
        };
        match root(m, ungrouped(m, r)) {
            // `a or b` is `b` unless `a` is truthy.
            Root::Binary {
                op: "or", right, ..
            } if m.lang == Lang::Python => return self.nonzero_at(right, depth),
            // One fixed bit is enough, even when the other operand can change.
            Root::Binary {
                op: "|",
                left,
                right,
            } => return self.nonzero_at(left, depth) || self.nonzero_at(right, depth),
            _ => {}
        }
        self.term(r).is_some_and(|t| self.differs_from_zero(&t))
    }

    fn differs_from_zero(&self, t: &Term<'a>) -> bool {
        let counted = |t: &Term<'a>| t.measured().is_some();
        let structural = match t {
            Term::Num(n) => *n != 0.0,
            Term::Method(owner, "get", args) => args.is_empty() && self.nonzero_type(owner),
            // A length is small enough to leave room for a constant.
            Term::Binary("+", a, b) => counted(a) && b.positive() || a.positive() && counted(b),
            // `n - 1` after `n > 1`. Both sides are positive here, so signed operands cannot
            // overflow.
            Term::Binary("-", a, b) => b
                .number()
                .is_some_and(|k| k >= 0.0 && self.at_least_constant(a, k + 1.0)),
            _ => t.choices("max").iter().any(|t| t.positive()),
        };
        structural
            || self.at_least_constant(t, 1.0)
            || self.compared(t).any(|(op, n)| match op {
                "!=" => n == 0.0,
                "==" => n != 0.0,
                ">" => n >= 0.0,
                "<" => n <= 0.0,
                _ => false,
            })
    }

    /// Arguments of the dominating calls `s.method(..)` that are true.
    fn tested<'t>(
        &'t self,
        s: &'t Term<'a>,
        method: &'t str,
    ) -> impl Iterator<Item = &'t Vec<Term<'a>>> {
        self.atoms.iter().filter_map(move |(t, holds)| match t {
            Term::Method(of, name, args) if *holds && *name == method && **of == *s => Some(args),
            _ => None,
        })
    }

    /// `index` is a character boundary of the string `text` and not past its end.
    pub fn boundary(&self, text: Range, index: Range) -> bool {
        let (Some(s), Some(i)) = (self.term(text), self.term(index)) else {
            return false;
        };
        let size = s.clone().length();
        if i.number() == Some(0.0) || i == size {
            return true;
        }
        if self
            .tested(&s, "is_char_boundary")
            .any(|args| args[..] == [i.clone()])
        {
            return true;
        }
        if self.tested(&s, "is_ascii").next().is_some()
            && (self.orders(&size, &i) || i.choices("min").contains(&&size))
        {
            return true;
        }
        // `s.starts_with("ab")` puts a boundary behind the prefix.
        let prefixed = self.tested(&s, "starts_with").any(|args| {
            let [Term::Str(prefix)] = &args[..] else {
                return false;
            };
            i.number() == Some(prefix.len() as f64) || i == args[0].clone().length()
        });
        prefixed || found(&s, &i)
    }

    /// A dominating check says that `key` is an own property of the object `name`, and nothing
    /// behind the check can take it away.
    pub fn owns(&self, name: &str, key: Range) -> bool {
        let m = self.m;
        let Some(key) = self.term(key) else {
            return false;
        };
        self.conditions
            .iter()
            .filter(|(_, holds)| *holds)
            .any(|&((lo, hi), _)| {
                let Some(open) = (lo..hi).find(|&k| m.text(k) == "(") else {
                    return false;
                };
                if close_of(&m.toks, open) != Some(hi) {
                    return false;
                }
                let args = split_commas(&m.toks, open + 1, hi - 1, false);
                let same = |r: &Range| self.term(*r).as_ref() == Some(&key);
                let object = |r: &Range| r.1 == r.0 + 1 && m.ident(r.0) == Some(name);
                let callee: Vec<&str> = (lo..open).map(|k| m.text(k)).collect();
                let checks = match (&callee[..], &args[..]) {
                    (
                        ["Object", ".", "hasOwn"]
                        | ["Object", ".", "hasOwnProperty", ".", "call"]
                        | [
                            "Object",
                            ".",
                            "prototype",
                            ".",
                            "hasOwnProperty",
                            ".",
                            "call",
                        ],
                        [o, k],
                    ) => object(o) && same(k) && self.builtin("Object"),
                    ([o, ".", "hasOwnProperty"], [k]) => *o == name && same(k),
                    _ => false,
                };
                checks && self.keeps(name, hi)
            })
    }

    /// Between the check that ends at `from` and the site nothing replaces the object `name` or
    /// removes one of its keys.
    fn keeps(&self, name: &str, from: usize) -> bool {
        let (m, body) = (self.m, self.f.body);
        // The check has to come first. Inside a later loop the code behind the site runs in front of
        // it in the next round, and a closure runs at any time.
        if from > self.site {
            return false;
        }
        let mut to = self.site;
        for k in from..self.site {
            if scan::closure_at(m, k, body.1)
                .is_some_and(|c| c.body.0 <= self.site && self.site < c.body.1)
            {
                return false;
            }
            if matches!(m.text(k), "for" | "while" | "do") {
                match scan::web_statement_end(m, k, MAX_DEPTH) {
                    Some(end) => to = to.max(end.min(body.1)),
                    None => return false,
                }
            }
        }
        let is_object =
            |k: usize| m.ident(k) == Some(name) && !matches!(m.text(k.wrapping_sub(1)), "." | "?.");
        // Other code can reach the object unless it is a local that stays in this function.
        // Closed-world whitelist: any occurrence of `name` outside its own declaration, direct
        // property/index access (`m[k]`/`m.p`/`m?.p`), direct typeof/equality/in test, or a
        // direct read-only builtin argument (`Object.hasOwn(m, k)`) counts as exposed/aliased.
        let is_decl_binder = |k: usize| {
            self.binders
                .iter()
                .any(|&((a, b), kind)| kind == Binder::Declaration && a <= k && k < b)
        };
        let in_readonly_call = |k: usize| -> bool {
            if !matches!(m.text(k + 1), ")" | ",") {
                return false;
            }
            let mut depth = 0i32;
            for j in (body.0..k).rev() {
                match m.text(j) {
                    ")" | "]" | "}" => depth += 1,
                    "(" if depth == 0 => {
                        let Some(callee) = j.checked_sub(1).and_then(|c| m.ident(c)) else {
                            return false;
                        };
                        // N-03: Only builtin `Object.<fn>(m, ...)` or `Object.prototype.hasOwnProperty.call(m, ...)`,
                        // NEVER an arbitrary `evil.keys(m, k)` method!
                        if !self.builtin("Object") || m.text(j.wrapping_sub(2)) != "." {
                            return false;
                        }
                        if callee == "call" {
                            return m.text(j.wrapping_sub(3)) == "hasOwnProperty"
                                && (m.text(j.wrapping_sub(5)) == "Object"
                                    || (m.text(j.wrapping_sub(5)) == "prototype"
                                        && m.text(j.wrapping_sub(7)) == "Object"));
                        }
                        return m.text(j.wrapping_sub(3)) == "Object"
                            && matches!(
                                callee,
                                "hasOwn" | "keys" | "values" | "entries" | "freeze"
                            );
                    }
                    "(" | "[" | "{" => depth -= 1,
                    ";" if depth == 0 => return false,
                    _ => {}
                }
            }
            false
        };
        let safe_use = |k: usize| {
            is_decl_binder(k)
                || matches!(m.text(k + 1), "[" | "." | "?.")
                || in_readonly_call(k)
                || (matches!(
                    m.text(k.wrapping_sub(1)),
                    "typeof" | "!" | "in" | "===" | "!==" | "==" | "!="
                ) && !matches!(m.text(k + 1), "||" | "&&" | "??" | "?"))
                || matches!(m.text(k + 1), "===" | "!==" | "==" | "!=")
        };
        let local = self.binders.iter().any(|&((a, b), kind)| {
            kind == Binder::Declaration && (a..b).any(|k| m.ident(k) == Some(name))
        });
        let exposed = !local
            || (body.0..body.1).any(|k| {
                let captured = scan::closure_at(m, k, body.1)
                    .is_some_and(|c| (c.body.0..c.body.1).any(is_object));
                captured || is_object(k) && (!safe_use(k) || scan::passed_on(m, k))
            });
        !(from..to).any(|k| {
            let replaced = is_object(k)
                && (writes(m, k, body.1) && !matches!(m.text(k + 1), "[" | "." | "?.")
                    || self.touched(k));
            let hidden = scan::interpolated_effects(m, k)
                .iter()
                .any(|(n, _)| *n == name || exposed);
            let elsewhere =
                exposed && (matches!(m.text(k), "await" | "yield") || scan::runs_other_code(m, k));
            replaced || hidden || elsewhere || m.text(k) == "delete"
        })
    }

    /// A dominating check restricts `key` to these literals.
    pub fn allowed(&self, key: Range) -> Option<Vec<String>> {
        let m = self.m;
        let key = self.term(key)?;
        let same = |r: Range| self.term(r).as_ref() == Some(&key);
        let literal = |k: usize| m.toks.get(k).filter(|t| t.kind == Kind::Str).map(unescape);
        self.conditions
            .iter()
            .filter(|(_, holds)| *holds)
            .find_map(|&((lo, hi), _)| {
                if let Root::Binary {
                    op: "===",
                    left,
                    right,
                } = root(m, (lo, hi))
                {
                    return [(left, right), (right, left)]
                        .into_iter()
                        .find(|&(a, b)| b.1 == b.0 + 1 && same(a))
                        .and_then(|(_, b)| literal(b.0))
                        .map(|s| vec![s]);
                }
                let end = close_of(&m.toks, lo).filter(|_| m.text(lo) == "[")?;
                let includes = m.text(end) == "."
                    && m.text(end + 1) == "includes"
                    && close_of(&m.toks, end + 2) == Some(hi)
                    && same((end + 3, hi - 1));
                includes
                    .then(|| {
                        split_commas(&m.toks, lo + 1, end - 1, false)
                            .into_iter()
                            .map(|(a, b)| literal(a).filter(|_| b == a + 1))
                            .collect()
                    })
                    .flatten()
            })
    }
}

/// `s.find(p)` yields the offset of a character, and adding the length of a literal `p` moves to
/// the next one.
fn found(s: &Term<'_>, i: &Term<'_>) -> bool {
    let pattern = |t: &Term<'_>| match t {
        Term::Payload(call) => match &**call {
            Term::Method(of, "find" | "rfind", args) if **of == *s => match &args[..] {
                [Term::Str(p)] => Some(Some(p.len() as f64)),
                _ => Some(None),
            },
            _ => None,
        },
        _ => None,
    };
    match i {
        Term::Binary("+", a, b) => [(a, b), (b, a)]
            .into_iter()
            .any(|(at, width)| matches!(pattern(at), Some(Some(n)) if width.number() == Some(n))),
        _ => pattern(i).is_some(),
    }
}

/// The number, if the tree can hold it without rounding.
fn exact(n: f64) -> Option<f64> {
    const LIMIT: f64 = (1u64 << 53) as f64;
    (n.fract() != 0.0 || n.abs() < LIMIT).then_some(n)
}

/// Every place that introduces a name inside `body`.
pub(super) fn binders(m: &Module<'_>, body: Range) -> Vec<(Range, Binder)> {
    let mut out = Vec::new();
    for i in body.0..body.1 {
        if matches!(m.text(i.wrapping_sub(1)), "." | "?.") {
            continue;
        }
        if let Some(c) = scan::closure_at(m, i, body.1) {
            out.push((c.head, Binder::Other));
        }
        match (m.lang, m.text(i)) {
            (Lang::Rust, "let") | (Lang::Web, "let" | "const" | "var") | (Lang::Go, "var") => {
                let end = top_level(m, (i + 1, body.1), |t| {
                    matches!(t, "=" | ";" | "of" | "in" | ")")
                });
                let end = end.unwrap_or(body.1);
                let kind = if matches!(m.text(end), "=" | ";") {
                    Binder::Declaration
                } else {
                    Binder::Other
                };
                out.push(((i + 1, end), kind));
            }
            (Lang::Rust, "match") => {
                if let Some(open) = block_open(m, i + 1)
                    && let Some(close) = close_of(&m.toks, open)
                {
                    for arm in match_arms(m, open + 1, close - 1) {
                        out.push((arm.head, Binder::Arm((i + 1, open))));
                    }
                }
            }
            (Lang::Go, ":=") => {
                let start = (body.0..i)
                    .rev()
                    .find(|&k| {
                        matches!(
                            m.text(k),
                            ";" | "{" | "}" | "if" | "for" | "switch" | ":" | "case"
                        )
                    })
                    .map_or(body.0, |k| k + 1);
                out.push(((start, i), Binder::Declaration));
            }
            (Lang::Rust | Lang::Python, "for") => {
                let end = top_level(m, (i + 1, body.1), |t| matches!(t, "in" | ";" | "{"));
                out.push(((i + 1, end.unwrap_or(body.1)), Binder::Other));
            }
            (Lang::Python, "as" | "import" | "def" | "class" | "global" | "nonlocal")
            | (Lang::Web, "catch" | "function" | "class")
            | (Lang::Rust, "static" | "const") => {
                let end = (i + 1..body.1)
                    .find(|&k| matches!(m.text(k), ":" | ";" | "{" | "=" | ","))
                    .unwrap_or(body.1);
                out.push(((i + 1, end), Binder::Other));
            }
            _ => {}
        }
    }
    out
}

/// Top-level pieces of `r` between any of these operators.
fn parts(m: &Module<'_>, r: Range, operators: &[&str]) -> Vec<Range> {
    let mut out = Vec::new();
    let mut from = r.0;
    while let Some(k) = top_level(m, (from, r.1), |t| operators.contains(&t)) {
        out.push((from, k));
        from = k + 1;
    }
    out.push((from, r.1));
    out
}

/// The condition of `if v := f(); v > 0` without its first statement.
fn after_init(m: &Module<'_>, c: Range) -> Range {
    match top_level(m, c, |t| t == ";") {
        Some(semi) if m.lang == Lang::Go => (semi + 1, c.1),
        _ => c,
    }
}

/// Running this block never gets past its end. `labels` name the statement the block belongs to: a
/// `break` to one of them only leaves that statement, and the code behind it runs.
fn diverges(m: &Module<'_>, body: Range, labels: &[&str]) -> bool {
    let stays = (body.0..body.1).any(|k| {
        m.text(k) == "break"
            && scan::jump_label(m, k, body.1).is_some_and(|label| labels.contains(&label))
    });
    if stays {
        return false;
    }
    let mut i = body.0;
    while i < body.1 {
        let leaves = matches!(
            (m.lang, m.text(i)),
            (_, "return" | "break" | "continue") | (Lang::Web, "throw") | (Lang::Python, "raise")
        );
        if leaves || scan::terminates_at(m, i) {
            return true;
        }
        i = match m.text(i) {
            "{" => close_of(&m.toks, i).unwrap_or(body.1),
            "if" | "for" | "while" | "match" | "switch" | "loop" | "try" | "with" | "select"
            | "do" => {
                // What a compound statement does is not needed here. Skip to its end.
                let Some(end) = block_open(m, i).and_then(|open| close_of(&m.toks, open)) else {
                    return false;
                };
                let mut end = end;
                while matches!(
                    m.text(end),
                    "else" | "elif" | "catch" | "except" | "finally"
                ) {
                    match block_open(m, end).and_then(|open| close_of(&m.toks, open)) {
                        Some(next) => end = next,
                        None => return false,
                    }
                }
                end
            }
            _ => statement_end(m, i, body.1) + 1,
        };
    }
    false
}

fn flip(op: &str) -> &'static str {
    match op {
        "<" => ">",
        "<=" => ">=",
        ">" => "<",
        ">=" => "<=",
        "!=" => "!=",
        _ => "==",
    }
}
/// Methods that compute a value from their receiver and arguments and nothing else.
fn pure_method(name: &str) -> bool {
    matches!(
        name,
        "len"
            | "abs"
            | "min"
            | "max"
            | "clamp"
            | "floor"
            | "ceil"
            | "round"
            | "trunc"
            | "find"
            | "rfind"
            | "is_char_boundary"
            | "floor_char_boundary"
            | "is_ascii"
            | "is_nan"
            | "is_finite"
            | "is_empty"
            | "starts_with"
            | "ends_with"
            | "saturating_sub"
            | "saturating_add"
            | "get"
            | "unwrap_or"
            | "startsWith"
            | "endsWith"
            | "includes"
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slicer::SourceFile;

    /// Evaluates `check` at the first `op` token of the first function.
    fn at(
        lang: &'static str,
        src: &str,
        op: &str,
        check: impl Fn(&Facts<'_, '_>, usize) -> bool,
    ) -> bool {
        let file = SourceFile {
            rel_path: "m".into(),
            lang,
            lines: src.lines().map(str::to_string).collect(),
        };
        let text = file.lines.join("\n");
        let m = Module::build(&file, &text).unwrap();
        let f = &m.funcs[0];
        let site = (f.body.0..f.body.1)
            .rev()
            .find(|&i| m.text(i) == op)
            .unwrap();
        check(&Facts::at(&m, f, site), site)
    }

    fn ordered(src: &str) -> bool {
        at("rust", src, "-", |facts, i| {
            facts.at_least((i - 1, i), (i + 1, i + 2))
        })
    }

    #[test]
    fn pass10_only_a_dominating_guard_over_unchanged_values_orders_them() {
        for (code, expected) in [
            ("if a < b { return 0; } a - b", true),
            ("if b > a { return 0; } a - b", true),
            ("if a >= b { a - b } else { 0 }", true),
            ("if a < b { 0 } else { a - b }", true),
            ("assert!(a >= b); a - b", true),
            ("if c == 0 || a < b { return 0; } a - b", true),
            ("if c == 0 && a < b { return 0; } a - b", false),
            ("if a == 0 { return 0; } a - b", false),
            ("if a < b { log(a); } a - b", false),
            ("debug_assert!(a >= b); a - b", false),
            ("if a < b { return 0; } let a = c; a - b", false),
            ("if a < b { return 0; } let f = |a: u32| a - b; f(c)", false),
            ("if c > 1 { if a < b { return 0; } } a - b", false),
        ] {
            let src = format!("fn f(a: u32, b: u32, c: u32) -> u32 {{ {code} }}");
            assert_eq!(ordered(&src), expected, "{code}");
        }
        assert!(!ordered(
            "fn f(mut a: u32, b: u32) -> u32 { if a < b { return 0; } a /= 2; a - b }"
        ));
    }

    #[test]
    fn pass10_constant_bounds_dominate_constant_subtrahends() {
        for (guard, expected) in [
            ("if n < 10 { return 0; }", true),
            ("if n <= 9 { return 0; }", true),
            ("if n < 9 { return 0; }", false),
            ("if n == 0 { return 0; }", false),
        ] {
            let src = format!("fn f(n: u32) -> u32 {{ {guard} n - 10 }}");
            assert_eq!(ordered(&src), expected, "{guard}");
        }
        assert!(at(
            "rust",
            "fn f(xs: &[u8]) -> usize { if xs.is_empty() { return 0; } let n = xs.len(); n - 1 }",
            "-",
            |facts, i| facts.at_least((i - 1, i), (i + 1, i + 2))
        ));
        assert!(ordered(
            "fn f(n: usize) -> usize { let mut t = 0; for i in 1..n { t += i - 1; } t }"
        ));
    }

    #[test]
    fn pass10_divisors_are_nonzero_only_by_structure() {
        for (lang, src, expected) in [
            ("rust", "fn f(x: u32, d: u32) -> u32 { x / d.max(1) }", true),
            ("rust", "fn f(x: u32, d: u32) -> u32 { x / (d | 1) }", true),
            (
                "rust",
                "fn f(x: u32, d: u32) -> u32 { x / d.max(0) }",
                false,
            ),
            ("rust", "fn f(x: u32, n: u32) -> u32 { x / (n - 1) }", false),
            (
                "rust",
                "fn f(x: u32, n: u32) -> u32 { if n <= 1 { return 0; } x / (n - 1) }",
                true,
            ),
            (
                "rust",
                "fn f(x: u32, d: u32) -> u32 { if d == 0 { return 0; } x / (d / 2) }",
                false,
            ),
            ("python", "def f(x, n):\n    return x / (n or 1)\n", true),
            ("python", "def f(x, n):\n    return x / max(n, 1)\n", true),
            ("python", "def f(x, n):\n    return x / (n + 1)\n", false),
        ] {
            let op = if src.contains("(d / 2)") { ";" } else { "/" };
            let got = at(lang, src, op, |facts, i| {
                let slash = if op == ";" { i + 2 } else { i };
                let end = crate::symbolic::concat::chain_end(facts.m, slash + 1);
                facts.nonzero((slash + 1, end))
            });
            assert_eq!(got, expected, "{src}");
        }
    }

    #[test]
    fn pass10_boundaries_need_a_check_or_an_origin() {
        for (code, expected) in [
            ("&s[..0]", true),
            ("&s[..s.len()]", true),
            ("if s.len() < 300 { return s; } &s[..1]", false),
            ("if !s.is_char_boundary(n) { return s; } &s[..n]", true),
            (
                "if !s.is_ascii() || s.is_empty() { return s; } &s[..1]",
                true,
            ),
            ("if !s.is_ascii() { return s; } &s[..1]", false),
            (
                "if s.is_ascii() && n <= s.len() { &s[..n] } else { s }",
                true,
            ),
            ("if s.starts_with(\"--\") { &s[..2] } else { s }", true),
            ("if s.starts_with(\"--\") { &s[..3] } else { s }", false),
            ("match s.find(':') { Some(i) => &s[..i], None => s }", true),
            (
                "if let Some(i) = s.find(\"é\") { &s[..i + 1] } else { s }",
                false,
            ),
            (
                "if let Some(i) = s.find(':') { &s[..i + 1] } else { s }",
                true,
            ),
            ("if let Some(i) = t.find(':') { &s[..i] } else { s }", false),
        ] {
            let src = format!("fn f<'a>(s: &'a str, t: &str, n: usize) -> &'a str {{ {code} }}");
            let got = at("rust", &src, "..", |facts, i| {
                let end = (i..).find(|&k| facts.m.text(k) == "]").unwrap();
                facts.boundary((i - 2, i - 1), (i + 1, end))
            });
            assert_eq!(got, expected, "{code}");
        }
    }
}
