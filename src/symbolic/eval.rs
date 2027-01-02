//! Expression evaluation under a concrete assignment.
//!
//! A result is either exact or `Tainted`. Nothing is rounded, saturated or coerced by guesswork: an
//! operator, method or literal that is not modelled for this language and these operands taints the
//! value, and a tainted value never decides a branch.

use std::collections::HashMap;

use crate::symbolic::lex::{Kind, Lang, Tok, close_of, unescape};
use crate::symbolic::module::{ConstVal, Module, Param, is_exact_f64_int, parse_num, split_commas};
use crate::symbolic::replay::if_chain;
use crate::symbolic::scan::{self, Range, block_open, rebound, terminates_at};

pub(super) const MAX_REC: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Num {
    Int,
    Uint,
    Real,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Val {
    Num(f64, Num),
    Str(String),
    Bool(bool),
    /// A sequence/list/set without elements.
    Empty,
    /// A map/dict/object without entries.
    EmptyMap,
    Nil,
    /// A value the model cannot determine.
    Tainted,
    /// An input nobody has chosen yet. It decides nothing until a witness pins it.
    Free,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tri {
    True,
    False,
    Unknown,
}

pub type Env<'a> = HashMap<&'a str, Val>;

pub(super) fn truth(v: &Val, lang: Lang) -> Tri {
    let dynamic = matches!(lang, Lang::Python | Lang::Web);
    let known = |b: bool| if b { Tri::True } else { Tri::False };
    match v {
        Val::Bool(b) => known(*b),
        Val::Nil if dynamic => Tri::False,
        Val::Num(n, _) if dynamic => known(if n.is_nan() {
            lang == Lang::Python
        } else {
            *n != 0.0
        }),
        Val::Str(s) if dynamic => known(!s.is_empty()),
        Val::Empty | Val::EmptyMap if dynamic => known(lang == Lang::Web),
        _ => Tri::Unknown,
    }
}

pub(super) fn not(t: Tri) -> Tri {
    match t {
        Tri::True => Tri::False,
        Tri::False => Tri::True,
        Tri::Unknown => Tri::Unknown,
    }
}

pub(super) fn both(a: Tri, b: Tri) -> Tri {
    match (a, b) {
        (Tri::False, _) | (_, Tri::False) => Tri::False,
        (Tri::True, Tri::True) => Tri::True,
        _ => Tri::Unknown,
    }
}

fn from_tri(t: Tri) -> Val {
    match t {
        Tri::True => Val::Bool(true),
        Tri::False => Val::Bool(false),
        Tri::Unknown => Val::Tainted,
    }
}

/// Control effects are independent of the expression value. In particular
/// arithmetic, a discarded result or an enclosing call cannot swallow `?`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum TryFlow {
    #[default]
    Continue,
    Return,
    Unknown,
}

impl TryFlow {
    fn then(self, next: Self) -> Self {
        match self {
            Self::Continue => next,
            other => other,
        }
    }

    /// Flow of a choice between two expressions of which one runs.
    fn either(self, other: Self) -> Self {
        if self == other { self } else { Self::Unknown }
    }
}

const EXACT_LIMIT: f64 = (1u64 << 53) as f64;

fn exact_int(n: f64) -> bool {
    n.abs() < EXACT_LIMIT && n.fract() == 0.0
}

fn exact_number(n: f64, kind: Num) -> Val {
    if kind == Num::Real || exact_int(n) {
        Val::Num(n, kind)
    } else {
        Val::Tainted
    }
}

/// Binding strength of a binary operator. The languages disagree on bit operators and on whether
/// equality binds weaker than ordering.
pub(super) fn binding_power(lang: Lang, op: &str) -> Option<u8> {
    use Lang::{Go, Python, Web};
    Some(match (lang, op) {
        (Python, "or") => 2,
        (Python, "and") => 3,
        (Python, "in" | "is" | "not") => 5,
        (Python, "//") => 11,
        (Python | Web, "**") => EXPONENT,
        (_, "||" | "??") => 2,
        (_, "&&") => 3,
        (Go, "|" | "^") => 10,
        (Go, "&" | "<<") => 11,
        (Web, "|") => 4,
        (Web, "^") => 5,
        (Web, "&") => 6,
        (Web, "==" | "!=" | "===" | "!==") => 7,
        (Web, "<" | "<=" | ">" | ">=" | "in" | "instanceof") => 8,
        (_, "==" | "!=" | "<" | "<=" | ">" | ">=") => 5,
        (_, "|") => 6,
        (_, "^") => 7,
        (_, "&") => 8,
        (_, "<<") => 9,
        (_, "+" | "-") => 10,
        (_, "*" | "/" | "%") => 11,
        _ => return None,
    })
}

pub(super) const EXPONENT: u8 = 13;
pub(super) const PYTHON_COMPARISON: u8 = 5;

/// Text of a string literal, or `None` when an escape does not decode exactly.
pub(super) fn literal(tok: &Tok<'_>, lang: Lang) -> Option<String> {
    let mut rest = if tok.raw { "" } else { tok.text };
    while let Some(at) = rest.find('\\') {
        let mut tail = rest.get(at + 1..)?.chars();
        let escape = tail.next()?;
        let code = tail.as_str();
        let hex = |digits: &str| {
            u32::from_str_radix(digits, 16)
                .ok()
                .and_then(char::from_u32)
                .is_some()
        };
        let exact = match escape {
            'n' | 't' | 'r' | '\\' | '"' | '\'' => true,
            '`' | '/' | '$' => lang == Lang::Web,
            '0' => {
                matches!(lang, Lang::Rust | Lang::Web)
                    && !code.starts_with(|c: char| c.is_ascii_digit())
            }
            'x' => code.get(..2).is_some_and(hex) && lang != Lang::Go,
            'u' => match code.strip_prefix('{') {
                Some(braced) => braced
                    .split_once('}')
                    .is_some_and(|(digits, _)| hex(digits)),
                None => code.get(..4).is_some_and(hex),
            },
            '\n' => lang != Lang::Rust,
            _ => false,
        };
        if !exact {
            return None;
        }
        rest = code;
    }
    Some(unescape(tok))
}

/// Expression evaluator over a token range.
pub struct Eval<'m, 'a> {
    m: &'m Module<'a>,
    env: &'m Env<'a>,
    params: &'m [Param<'a>],
    pub(super) try_flow: TryFlow,
    /// Operator token whose operand values should be captured.
    probe: Option<usize>,
    pub operands: Option<(Val, Val)>,
    depth: usize,
}

impl<'m, 'a> Eval<'m, 'a> {
    pub fn new(m: &'m Module<'a>, env: &'m Env<'a>, params: &'m [Param<'a>]) -> Self {
        Self {
            m,
            env,
            params,
            probe: None,
            operands: None,
            depth: 0,
            try_flow: TryFlow::Continue,
        }
    }

    pub fn probing(m: &'m Module<'a>, env: &'m Env<'a>, probe: usize) -> Self {
        let params = m
            .func_at(probe)
            .map_or(&[][..], |i| m.funcs[i].params.as_slice());
        Self {
            probe: Some(probe),
            ..Self::new(m, env, params)
        }
    }

    fn subrange(&mut self, lo: usize, hi: usize) -> Val {
        let mut child = Self {
            depth: self.depth + 1,
            ..Self::new(self.m, self.env, self.params)
        };
        let v = child.range(lo, hi);
        self.leave(child.try_flow);
        v
    }

    fn leave(&mut self, flow: TryFlow) {
        self.try_flow = self.try_flow.then(flow);
    }

    /// Locals (including Free shadows) take precedence over parameters,
    /// parameters over module constants. Absence is never permission to
    /// manufacture an independent input.
    pub(super) fn binding(&self, name: &str) -> Option<Val> {
        if let Some(v) = self.env.get(name) {
            return Some(v.clone());
        }
        if self.params.iter().any(|p| p.name == name) {
            return Some(Val::Free);
        }
        self.m.consts.get(name).map(|c| match c {
            ConstVal::Int(n) => Val::Num(*n, Num::Int),
            ConstVal::Uint(n) => Val::Num(*n, Num::Uint),
            ConstVal::Real(n) => Val::Num(*n, Num::Real),
            ConstVal::Opaque => Val::Tainted,
        })
    }

    pub fn range(&mut self, lo: usize, hi: usize) -> Val {
        if lo >= hi || hi > self.m.toks.len() {
            return Val::Tainted;
        }
        let mut pos = lo;
        let v = self.expr(&mut pos, hi, 0);
        debug_assert!(pos <= hi);
        if pos == hi && self.try_flow == TryFlow::Continue {
            v
        } else {
            self.opaque(pos, hi)
        }
    }

    pub(super) fn expr(&mut self, pos: &mut usize, hi: usize, min: u8) -> Val {
        if self.depth >= MAX_REC {
            return self.give_up(*pos, pos, hi);
        }
        self.depth += 1;
        let before = std::mem::take(&mut self.try_flow);
        let result = self.expr_inner(pos, hi, min);
        self.try_flow = before.then(self.try_flow);
        self.depth -= 1;
        result
    }

    fn expr_inner(&mut self, pos: &mut usize, hi: usize, min: u8) -> Val {
        let lang = self.m.lang;
        let start = *pos;
        let mut left = self.cast(pos, hi);
        // Python reads `a < b == c` as `a < b and b == c`: keep the middle operand.
        let mut middle: Option<(Val, Range)> = None;
        while *pos < hi {
            let conditional = match lang {
                Lang::Python => "if",
                _ => "?",
            };
            if min == 0
                && matches!(lang, Lang::Python | Lang::Web)
                && self.m.text(*pos) == conditional
            {
                let Some(chosen) = self.choice(left, pos, hi) else {
                    return Val::Tainted;
                };
                left = chosen;
                continue;
            }
            // `>>` and `>>>` are separate tokens, because generics close with them.
            let shift = *pos + 1 < hi && self.m.text(*pos) == ">" && self.m.text(*pos + 1) == ">";
            let mut op = if shift { "<<" } else { self.m.text(*pos) };
            let Some(power) = binding_power(lang, op).filter(|p| *p >= min.max(1)) else {
                break;
            };
            let at = *pos;
            *pos += 1;
            if shift {
                *pos += 1;
                *pos += usize::from(*pos < hi && lang == Lang::Web && self.m.text(*pos) == ">");
            } else if op == "is" && *pos < hi && self.m.text(*pos) == "not" {
                op = "is not";
                *pos += 1;
            } else if op == "not" {
                if *pos >= hi || self.m.text(*pos) != "in" {
                    return Val::Tainted;
                }
                op = "not in";
                *pos += 1;
            }
            // Parse both operands for precedence, but only propagate an exit
            // from the right operand when it actually executes.
            let prior = std::mem::take(&mut self.try_flow);
            let from = *pos;
            // `**` is right-associative.
            let right = self.expr(pos, hi, power + u8::from(op != "**"));
            let skipped = match op {
                "&&" | "and" => truth(&left, lang) == Tri::False,
                "||" | "or" => truth(&left, lang) == Tri::True,
                "??" => !matches!(left, Val::Nil | Val::Free | Val::Tainted),
                _ => false,
            };
            let runs = match op {
                "&&" | "and" | "||" | "or" => !skipped && truth(&left, lang) != Tri::Unknown,
                "??" => left == Val::Nil,
                _ => true,
            };
            self.try_flow = prior.then(if skipped {
                TryFlow::Continue
            } else if runs || self.try_flow == TryFlow::Continue {
                self.try_flow
            } else {
                TryFlow::Unknown
            });
            if self.probe == Some(at) {
                self.operands = Some((left.clone(), right.clone()));
            }
            if matches!(op, "/" | "%" | "//") && self.traps(op, &left, &right, at) {
                self.leave(TryFlow::Unknown);
            }
            let (here, there) = ((start, at), (from, *pos));
            let comparison = lang == Lang::Python && power == PYTHON_COMPARISON;
            left = match middle.take().filter(|_| comparison) {
                Some((shared, span)) => {
                    let link = self.binary(op, shared, right.clone(), span, there);
                    from_tri(both(truth(&left, lang), truth(&link, lang)))
                }
                None => self.binary(op, left, right.clone(), here, there),
            };
            middle = comparison.then_some((right, there));
        }
        left
    }

    /// `yes if c else no` with `yes` in `left`, or `c ? yes : no` with `c` in `left`.
    /// Only the selected branch runs.
    fn choice(&mut self, left: Val, pos: &mut usize, hi: usize) -> Option<Val> {
        let python = self.m.lang == Lang::Python;
        let first = std::mem::take(&mut self.try_flow);
        *pos += 1;
        let second_value = self.expr(pos, hi, u8::from(python));
        let second = std::mem::take(&mut self.try_flow);
        if *pos >= hi || self.m.text(*pos) != if python { "else" } else { ":" } {
            self.try_flow = first.then(second);
            return None;
        }
        *pos += 1;
        let no_value = self.expr(pos, hi, 0);
        let no = std::mem::take(&mut self.try_flow);
        let (test, yes_value, test_flow, yes) = if python {
            (second_value, left, second, first)
        } else {
            (left, second_value, first, second)
        };
        let (value, flow) = match truth(&test, self.m.lang) {
            Tri::True => (yes_value, yes),
            Tri::False => (no_value, no),
            Tri::Unknown => (Val::Tainted, yes.either(no)),
        };
        self.try_flow = test_flow.then(flow);
        Some(value)
    }

    /// Dividing by this right operand raises/panics instead of producing a value.
    fn traps(&self, op: &str, left: &Val, right: &Val, at: usize) -> bool {
        let zero = matches!(right, Val::Num(n, _) if *n == 0.0);
        let real = |v: &Val| matches!(v, Val::Num(_, Num::Real));
        if zero
            && match self.m.lang {
                // `'%s' % 0` formats.
                Lang::Python => !matches!(left, Val::Str(_)),
                Lang::Web => false,
                _ => !real(left) && !real(right),
            }
        {
            return true;
        }
        // W3-S5: Two's-complement `INT_MIN / -1` and `INT_MIN % -1` panic in Rust even when
        // the expression result is discarded (`let _ = m % -1;`).
        matches!(op, "/" | "%")
            && self.m.lang == Lang::Rust
            && matches!(
                (left, right),
                (Val::Num(x, Num::Int), Val::Num(y, Num::Int))
                    if *y == -1.0 && !self.fits(-*x, at)
            )
    }

    /// The operand is one variable whose declared type is an unsigned integer.
    fn unsigned(&self, v: &Val, r: Range) -> bool {
        let Some(name) = self.m.ident(r.0).filter(|_| r.1 == r.0 + 1) else {
            return false;
        };
        let declared = matches!(self.m.lang, Lang::Rust | Lang::Go)
            && self
                .params
                .iter()
                .any(|p| p.name == name && p.class == super::Ty::Uint && !p.optional);
        if !declared || !matches!(v, Val::Free | Val::Tainted) {
            return false;
        }
        // Plain assignments keep the type. A new binding of the same name may not.
        !self.env.contains_key(name)
            || self.m.func_at(r.0).is_some_and(|f| {
                let body = self.m.funcs[f].body;
                self.m.occurrences(name, body).iter().all(|&i| {
                    !matches!(
                        self.m.text(i.wrapping_sub(1)),
                        "let" | "mut" | "ref" | "var" | "for" | "|" | "(" | "," | "[" | "&"
                    ) && self.m.text(i + 1) != ":="
                        && self.m.text(i + 1) != ","
                })
            })
    }

    pub(super) fn binary(&self, op: &str, a: Val, b: Val, left: Range, right: Range) -> Val {
        let lang = self.m.lang;
        let strict = matches!(lang, Lang::Rust | Lang::Go);
        match op {
            "&&" | "and" | "||" | "or" if lang != Lang::Web => {
                let stop = if matches!(op, "&&" | "and") {
                    Tri::False
                } else {
                    Tri::True
                };
                match truth(&a, lang) {
                    t if t == stop => a,
                    // Both operands are `bool`, so a deciding right side fixes the result.
                    Tri::Unknown if strict && truth(&b, lang) == stop => b,
                    Tri::Unknown => Val::Tainted,
                    _ => b,
                }
            }
            "&&" | "||" | "??" => Val::Tainted,
            "&" | "|" | "^" | "<<" => Val::Tainted,
            "==" | "===" | "is" => self.equal(op, &a, &b),
            "!=" | "!==" | "is not" => {
                let eq_op = match op {
                    "is not" => "is",
                    "!==" => "===",
                    _ => "==",
                };
                from_tri(not(truth(&self.equal(eq_op, &a, &b), lang)))
            }
            "in" | "not in" if lang == Lang::Python => {
                let found = match (&a, &b) {
                    (_, Val::Empty | Val::EmptyMap) => Tri::False,
                    (Val::Str(x), Val::Str(y)) => {
                        if y.contains(x.as_str()) {
                            Tri::True
                        } else {
                            Tri::False
                        }
                    }
                    _ => Tri::Unknown,
                };
                from_tri(if op == "in" { found } else { not(found) })
            }
            _ => match (&a, &b) {
                (Val::Num(x, kx), Val::Num(y, ky)) => {
                    self.arithmetic(op, (*x, *kx), (*y, *ky), left.0)
                }
                (Val::Str(x), Val::Str(y)) if op == "+" => Val::Str(format!("{x}{y}")),
                // An unsigned value is never negative, whatever it is.
                (_, Val::Num(y, _)) if *y == 0.0 && self.unsigned(&a, left) => match op {
                    "<" => Val::Bool(false),
                    ">=" => Val::Bool(true),
                    _ => Val::Tainted,
                },
                (Val::Num(x, _), _) if *x == 0.0 && self.unsigned(&b, right) => match op {
                    ">" => Val::Bool(false),
                    "<=" => Val::Bool(true),
                    _ => Val::Tainted,
                },
                _ => Val::Tainted,
            },
        }
    }

    /// The integer fits every fixed-width type named around token `at`, so it cannot have wrapped.
    pub(super) fn fits(&self, n: f64, at: usize) -> bool {
        if (0.0..=127.0).contains(&n) || !matches!(self.m.lang, Lang::Rust | Lang::Go) {
            return true;
        }
        self.m.func_at(at).is_none_or(|f| {
            let (min, max) = self.m.funcs[f].int_range;
            (min..=max).contains(&n)
        })
    }

    fn arithmetic(&self, op: &str, (x, kx): (f64, Num), (y, ky): (f64, Num), at: usize) -> Val {
        let kind = if kx == Num::Real || ky == Num::Real {
            Num::Real
        } else if kx == Num::Uint || ky == Num::Uint {
            Num::Uint
        } else {
            Num::Int
        };
        let integral = kind != Num::Real && self.m.lang != Lang::Web;
        if integral && (!exact_int(x) || !exact_int(y)) {
            return Val::Tainted;
        }
        let value = match op {
            "<" => return Val::Bool(x < y),
            "<=" => return Val::Bool(x <= y),
            ">" => return Val::Bool(x > y),
            ">=" => return Val::Bool(x >= y),
            "+" => x + y,
            "-" if kind == Num::Uint && x < y => return Val::Tainted,
            "-" => x - y,
            "*" => x * y,
            "/" | "%" | "//" if y == 0.0 && (integral || self.m.lang == Lang::Python) => {
                return Val::Tainted;
            }
            // WR-S4: Two's-complement `INT_MIN / -1` and `INT_MIN % -1` overflow/panic in Rust.
            "/" | "%" if integral && kind == Num::Int && y == -1.0 && !self.fits(-x, at) => {
                return Val::Tainted;
            }
            "/" if integral && self.m.lang != Lang::Python => ((x as i128) / (y as i128)) as f64,
            "/" if self.m.lang == Lang::Python => return Val::Num(x / y, Num::Real),
            "/" => x / y,
            "//" if integral => {
                let (a, b) = (x as i128, y as i128);
                (a / b - i128::from(a % b != 0 && (a < 0) != (b < 0))) as f64
            }
            "//" => (x / y).floor(),
            "%" if self.m.lang == Lang::Python => {
                let rem = x % y;
                if rem != 0.0 && (rem < 0.0) != (y < 0.0) {
                    rem + y
                } else {
                    rem
                }
            }
            "%" => x % y,
            "**" if integral => {
                let Some(n) = u32::try_from(y as i128)
                    .ok()
                    .and_then(|power| (x as i128).checked_pow(power))
                else {
                    return Val::Tainted;
                };
                n as f64
            }
            "**" => x.powf(y),
            _ => return Val::Tainted,
        };
        if self.m.lang == Lang::Web && value.is_finite() && value.fract() != 0.0 {
            Val::Num(value, Num::Real)
        } else if kind != Num::Real && !self.fits(value, at) {
            Val::Tainted
        } else {
            exact_number(value, kind)
        }
    }

    pub(super) fn equal(&self, op: &str, a: &Val, b: &Val) -> Val {
        let lang = self.m.lang;
        match (a, b) {
            (Val::Tainted | Val::Free, _) | (_, Val::Tainted | Val::Free) => Val::Tainted,
            // Identity of numbers and strings depends on interning.
            (Val::Num(..), Val::Num(..)) | (Val::Str(_), Val::Str(_)) if op == "is" => Val::Tainted,
            (Val::Num(x, _), Val::Num(y, _)) => Val::Bool(x == y),
            (Val::Str(x), Val::Str(y)) => Val::Bool(x == y),
            (Val::Bool(x), Val::Bool(y)) => Val::Bool(x == y),
            // `null === undefined` is false, and both are `Nil` here.
            (Val::Nil, Val::Nil) if op == "===" => Val::Tainted,
            (Val::Nil, Val::Nil) => Val::Bool(true),
            (Val::Empty | Val::EmptyMap, Val::Empty | Val::EmptyMap)
                if op == "is" || lang == Lang::Web =>
            {
                Val::Tainted
            }
            // `() == []` is false, and the witness does not fix the kind of the sequence.
            (Val::Empty, Val::Empty) if lang == Lang::Python => Val::Tainted,
            (Val::Empty, Val::Empty) | (Val::EmptyMap, Val::EmptyMap) => Val::Bool(true),
            (Val::Empty, Val::EmptyMap) | (Val::EmptyMap, Val::Empty) => Val::Bool(false),
            // An empty Go slice may or may not be nil.
            (Val::Nil, Val::Empty) | (Val::Empty, Val::Nil) if lang == Lang::Go => Val::Tainted,
            (Val::Nil, _) | (_, Val::Nil) => Val::Bool(false),
            _ if op == "===" && lang == Lang::Web => Val::Bool(false),
            _ => Val::Tainted,
        }
    }

    /// A prefix expression with its type conversions. `-1 as u8` converts the negated value.
    fn cast(&mut self, pos: &mut usize, hi: usize) -> Val {
        let start = *pos;
        let mut v = self.unary(pos, hi);
        while *pos < hi {
            match (self.m.lang, self.m.text(*pos)) {
                (Lang::Rust, "as") => {
                    if *pos + 1 >= hi {
                        return self.give_up(start, pos, hi);
                    }
                    v = rust_cast(&v, self.m.text(*pos + 1));
                    *pos += 2;
                }
                (Lang::Web, "as" | "satisfies") => {
                    let Some(end) = web_type_end(self.m, *pos + 1, hi) else {
                        return self.give_up(start, pos, hi);
                    };
                    *pos = end;
                }
                _ => break,
            }
        }
        v
    }

    fn unary(&mut self, pos: &mut usize, hi: usize) -> Val {
        if self.depth >= MAX_REC {
            return self.give_up(*pos, pos, hi);
        }
        self.depth += 1;
        let result = self.unary_inner(pos, hi);
        self.depth -= 1;
        result
    }

    fn unary_inner(&mut self, pos: &mut usize, hi: usize) -> Val {
        if *pos >= hi {
            return Val::Tainted;
        }
        let start = *pos;
        let lang = self.m.lang;
        match (lang, self.m.text(start)) {
            (_, "!") => {
                *pos += 1;
                let v = self.unary(pos, hi);
                from_tri(not(truth(&v, lang)))
            }
            (Lang::Python, "not") => {
                *pos += 1;
                let v = self.expr(pos, hi, 4);
                from_tri(not(truth(&v, lang)))
            }
            (_, sign @ ("-" | "+")) => {
                *pos += 1;
                let v = if lang == Lang::Python {
                    // `-2 ** 2` is `-(2 ** 2)`.
                    self.expr(pos, hi, EXPONENT)
                } else {
                    self.unary(pos, hi)
                };
                match v {
                    // JavaScript's unary plus converts strings, dates and booleans.
                    _ if sign == "+" && lang == Lang::Web => Val::Tainted,
                    Val::Num(..) if sign == "+" => v,
                    Val::Num(n, Num::Real) => Val::Num(-n, Num::Real),
                    Val::Num(n, k) if (k == Num::Int || n == 0.0) && self.fits(-n, start) => {
                        Val::Num(-n, Num::Int)
                    }
                    _ => Val::Tainted,
                }
            }
            (Lang::Rust, "&" | "*" | "&&" | "mut" | "move")
            | (Lang::Web | Lang::Python, "await") => {
                *pos += 1;
                self.unary(pos, hi)
            }
            // A Go address is a non-nil pointer, and `*xs` or `...xs` unpacks an unknown number of
            // values.
            (_, "&" | "*" | "**" | "...") => {
                *pos += 1;
                self.unary(pos, hi);
                Val::Tainted
            }
            _ => {
                let v = self.primary(pos, hi);
                self.postfix(v, start, pos, hi)
            }
        }
    }

    fn give_up(&mut self, start: usize, pos: &mut usize, hi: usize) -> Val {
        *pos = hi;
        self.opaque(start, hi)
    }

    /// Skipping syntax cannot prove that an embedded exit was taken or
    /// skipped. Only executed subexpressions can decide that.
    fn opaque(&mut self, lo: usize, hi: usize) -> Val {
        if scan::exits(self.m, (lo, hi)) {
            self.leave(TryFlow::Unknown);
        }
        Val::Tainted
    }

    fn args(&mut self, open: usize, close: usize) -> Vec<Val> {
        if scan::callback_fails(self.m, (open + 1, close - 1)) {
            self.leave(TryFlow::Unknown);
        }
        split_commas(&self.m.toks, open + 1, close - 1, false)
            .into_iter()
            .map(|(a, b)| self.subrange(a, b))
            .collect()
    }

    /// Evaluate the parts of a group only for their control effects.
    fn args_effect(&mut self, open: usize, close: usize) {
        if scan::exits(self.m, (open, close)) {
            self.args(open, close);
        }
    }

    fn primary(&mut self, pos: &mut usize, hi: usize) -> Val {
        if self.depth >= MAX_REC {
            return self.give_up(*pos, pos, hi);
        }
        let start = *pos;
        let Some(t) = self.m.toks.get(start).copied().filter(|_| start < hi) else {
            return Val::Tainted;
        };
        *pos += 1;
        match t.kind {
            Kind::Num => number(t.text, self.m.lang),
            // A Go rune is an integer.
            Kind::Char if self.m.lang == Lang::Go => Val::Tainted,
            Kind::Str | Kind::Char => literal(&t, self.m.lang).map_or(Val::Tainted, Val::Str),
            Kind::Template | Kind::Regex => Val::Tainted,
            Kind::Layout => self.give_up(start, pos, hi),
            Kind::Punct => match t.text {
                "(" => {
                    let Some(close) = close_of(&self.m.toks, start).filter(|c| *c <= hi) else {
                        return self.give_up(start, pos, hi);
                    };
                    let parts = split_commas(&self.m.toks, start + 1, close - 1, false);
                    *pos = close;
                    // `(x,)` is a tuple of one.
                    let tuple = self.m.text(close - 2) == ",";
                    if let ([(a, b)], false) = (&parts[..], tuple) {
                        let mut inner = *a;
                        let v = self.expr(&mut inner, *b, 0);
                        if inner == *b {
                            v
                        } else {
                            self.opaque(inner, *b)
                        }
                    } else {
                        self.args_effect(start, close);
                        Val::Tainted
                    }
                }
                "[" | "{" => {
                    let Some(close) = close_of(&self.m.toks, start).filter(|c| *c <= hi) else {
                        return self.give_up(start, pos, hi);
                    };
                    *pos = close;
                    let map = matches!(self.m.lang, Lang::Python | Lang::Web);
                    match (close == start + 2, t.text) {
                        (true, "[") => Val::Empty,
                        (true, _) if map => Val::EmptyMap,
                        (_, "[") => {
                            self.args_effect(start, close);
                            Val::Tainted
                        }
                        _ if self.m.lang == Lang::Rust
                            && scan::exits(self.m, (start + 1, close - 1)) =>
                        {
                            self.subrange(start + 1, close - 1);
                            Val::Tainted
                        }
                        _ => self.opaque(start, close),
                    }
                }
                _ => self.give_up(start, pos, hi),
            },
            Kind::Ident => self.name(t.text, start, pos, hi),
        }
    }

    fn name(&mut self, name: &'a str, start: usize, pos: &mut usize, hi: usize) -> Val {
        if let Some(binding) = self.binding(name) {
            return binding;
        }
        if terminates_at(self.m, start) {
            let open = scan::top_level(self.m, (start, hi), |t| matches!(t, "(" | "[" | "{"));
            *pos = open
                .and_then(|o| close_of(&self.m.toks, o))
                .filter(|c| *c <= hi)
                .unwrap_or(hi);
            self.leave(TryFlow::Return);
            return Val::Tainted;
        }
        match (self.m.lang, name) {
            (Lang::Python, "True") | (Lang::Rust | Lang::Go | Lang::Web, "true") => {
                return Val::Bool(true);
            }
            (Lang::Python, "False") | (Lang::Rust | Lang::Go | Lang::Web, "false") => {
                return Val::Bool(false);
            }
            (Lang::Go, "nil")
            | (Lang::Python | Lang::Rust, "None")
            | (Lang::Web, "null" | "undefined") => return Val::Nil,
            (Lang::Web, "NaN") => return Val::Num(f64::NAN, Num::Real),
            (Lang::Rust, "if") => return self.conditional(start, pos, hi),
            (_, "return") => {
                self.leave(TryFlow::Return);
                return self.give_up(start, pos, hi);
            }
            (Lang::Rust, "match" | "unsafe" | "loop" | "while" | "for" | "break" | "continue")
            | (Lang::Web, "new" | "function" | "typeof" | "void" | "delete" | "yield")
            | (Lang::Python, "lambda" | "yield") => return self.give_up(start, pos, hi),
            _ => {}
        }
        // Resolve `a::b::c` and the few namespaces whose functions are modelled.
        let mut last = name;
        let mut path = false;
        while self.m.text(*pos) == "::" && *pos + 1 < hi {
            if self.m.text(*pos + 1) == "<" {
                if self.m.lang == Lang::Rust && name == "Option" && last == "None" {
                    return Val::Nil;
                }
                return self.give_up(start, pos, hi);
            }
            path = true;
            last = self.m.ident(*pos + 1).unwrap_or("");
            *pos += 2;
        }
        let namespace = match self.m.lang {
            Lang::Web => matches!(name, "Math" | "Number"),
            Lang::Python => matches!(name, "math" | "np" | "numpy"),
            Lang::Go => name == "math",
            Lang::Rust => false,
        };
        if *pos + 1 < hi && namespace && self.m.text(*pos) == "." {
            path = true;
            last = self.m.ident(*pos + 1).unwrap_or("");
            *pos += 2;
        }
        if *pos + 1 < hi
            && self.m.text(*pos) == "!"
            && self.m.lang == Lang::Rust
            && matches!(self.m.text(*pos + 1), "(" | "[" | "{")
        {
            let Some(close) = close_of(&self.m.toks, *pos + 1).filter(|c| *c <= hi) else {
                return self.give_up(start, pos, hi);
            };
            let empty = last == "vec" && close == *pos + 3;
            *pos = close;
            return if empty {
                Val::Empty
            } else {
                self.opaque(start, close)
            };
        }
        if *pos < hi && self.m.lang == Lang::Go && name == "map" && self.m.text(*pos) == "[" {
            // `map[K]V{}` is an allocated, empty map; a filled literal is allocated as well.
            let open = block_open(self.m, *pos).filter(|o| *o < hi);
            let Some(close) = open
                .and_then(|o| close_of(&self.m.toks, o))
                .filter(|c| *c <= hi)
            else {
                return self.give_up(start, pos, hi);
            };
            *pos = close;
            return if open == Some(close - 2) {
                Val::EmptyMap
            } else {
                Val::Tainted
            };
        }
        if *pos < hi && self.m.text(*pos) == "(" {
            let open = *pos;
            let Some(close) = close_of(&self.m.toks, open).filter(|c| *c <= hi) else {
                return self.give_up(start, pos, hi);
            };
            if self.m.lang == Lang::Go
                && name == "make"
                && self.m.text(open + 1) == "map"
                && !rebound(self.m, name)
            {
                *pos = close;
                return Val::EmptyMap;
            }
            let args = self.args(open, close);
            *pos = close;
            let known = if path {
                namespace || self.m.lang == Lang::Rust && rust_std_path(name)
            } else {
                !rebound(self.m, name)
            };
            return known
                .then(|| function(self.m.lang, path.then_some(name), last, &args))
                .flatten()
                .unwrap_or(Val::Tainted);
        }
        // Qualified constants (`u32::MAX`, `f64::INFINITY`, `Math.PI`) are fixed values, never
        // unconstrained inputs.
        match (path, name, last) {
            (true, "f64" | "f32" | "math" | "np", "NAN" | "nan") => Val::Num(f64::NAN, Num::Real),
            (true, "Option", "None") if self.m.lang == Lang::Rust => Val::Nil,
            _ => Val::Tainted,
        }
    }

    /// Rust `if` in expression position. Other keyword expressions are opaque.
    fn conditional(&mut self, start: usize, pos: &mut usize, hi: usize) -> Val {
        if self.depth >= MAX_REC {
            return self.give_up(start, pos, hi);
        }
        let Some(chain) = if_chain(self.m, start).filter(|c| c.end <= hi) else {
            return self.give_up(start, pos, hi);
        };
        *pos = chain.end;
        for (cond, body) in &chain.branches {
            let taken = match cond {
                None => Tri::True,
                Some(c) if (c.0..c.1).any(|k| self.m.text(k) == "let") => Tri::Unknown,
                Some(c) => truth(&self.subrange(c.0, c.1), Lang::Rust),
            };
            match taken {
                Tri::True => {
                    let plain = !(body.0..body.1).any(|k| self.m.text(k) == ";");
                    if self.m.text(body.0) == "return" || terminates_at(self.m, body.0) {
                        self.leave(TryFlow::Return);
                        return Val::Tainted;
                    }
                    return if plain {
                        self.subrange(body.0, body.1)
                    } else {
                        self.opaque(body.0, body.1)
                    };
                }
                Tri::False => {}
                Tri::Unknown => return self.opaque(start, *pos),
            }
        }
        Val::Tainted
    }

    fn postfix(&mut self, mut v: Val, start: usize, pos: &mut usize, hi: usize) -> Val {
        while *pos < hi {
            match self.m.text(*pos) {
                "::" if self.m.lang == Lang::Rust
                    && *pos + 1 < hi
                    && self.m.text(*pos + 1) == "<" =>
                {
                    // W3-S4: Skip Rust turbofish type arguments (`None::<()>.unwrap()`)
                    // so chained `.unwrap()` / `.expect()` still fires `TryFlow::Return`.
                    let mut depth = 0usize;
                    let mut k = *pos + 1;
                    while k < hi {
                        match self.m.text(k) {
                            "<" => depth += 1,
                            ">" => {
                                depth -= 1;
                                if depth == 0 {
                                    k += 1;
                                    break;
                                }
                            }
                            _ => {}
                        }
                        k += 1;
                    }
                    if depth != 0 {
                        return self.give_up(start, pos, hi);
                    }
                    *pos = k;
                }
                "." | "?." => {
                    let Some(name) = self.m.toks.get(*pos + 1).filter(|_| *pos + 1 < hi) else {
                        return self.give_up(start, pos, hi);
                    };
                    let name = name.text;
                    let mut open = *pos + 2;
                    let mut target = None;
                    if self.m.text(open) == "::" {
                        // `sum::<f64>()` names its result type.
                        target = self
                            .m
                            .ident(open + 2)
                            .filter(|_| self.m.text(open + 3) == ">");
                        while open < hi && self.m.text(open) != "(" {
                            open += 1;
                        }
                    }
                    if open < hi && self.m.text(open) == "(" {
                        let Some(close) = close_of(&self.m.toks, open).filter(|c| *c <= hi) else {
                            return self.give_up(start, pos, hi);
                        };
                        let args = self.args(open, close);
                        *pos = close;
                        if self.m.lang == Lang::Rust {
                            if v == Val::Nil && matches!(name, "unwrap" | "expect") {
                                self.leave(TryFlow::Return);
                            } else if name == "clamp"
                                && let [Val::Num(lo, _), Val::Num(hi_b, _)] = args.as_slice()
                                && lo.partial_cmp(hi_b).is_none_or(|o| o.is_gt())
                            {
                                // W3-S4/W3-S5: `clamp(lo, hi)` panics unconditionally when `!(lo <= hi)`,
                                // even on unknown/NaN `v` or when the result is discarded (`let _ = ...`).
                                self.leave(TryFlow::Return);
                            } else if name == "split_at"
                                && let [Val::Num(idx, _)] = args.as_slice()
                            {
                                let out_of_bounds = match &v {
                                    Val::Str(s) => {
                                        *idx < 0.0
                                            || !exact_int(*idx)
                                            || (*idx as usize) > s.len()
                                            || !s.is_char_boundary(*idx as usize)
                                    }
                                    Val::Empty => *idx != 0.0,
                                    _ => false,
                                };
                                if out_of_bounds {
                                    self.leave(TryFlow::Return);
                                }
                            }
                        }
                        v = self
                            .method(&v, name, &args, target, start)
                            .unwrap_or(Val::Tainted);
                    } else {
                        *pos += 2;
                        v = match (&v, name) {
                            _ if self.m.lang != Lang::Web => Val::Tainted,
                            (Val::Str(s), "length") => {
                                Val::Num(s.encode_utf16().count() as f64, Num::Int)
                            }
                            (Val::Empty, "length" | "size") | (Val::EmptyMap, "size") => {
                                Val::Num(0.0, Num::Int)
                            }
                            _ => Val::Tainted,
                        };
                    }
                }
                "[" | "(" => {
                    let Some(close) = close_of(&self.m.toks, *pos).filter(|c| *c <= hi) else {
                        return self.give_up(start, pos, hi);
                    };
                    self.args_effect(*pos, close);
                    *pos = close;
                    v = Val::Tainted;
                }
                "?" if self.m.lang == Lang::Rust => {
                    *pos += 1;
                    let flow = match v {
                        Val::Nil => TryFlow::Return,
                        Val::Tainted | Val::Free => TryFlow::Unknown,
                        _ => TryFlow::Continue,
                    };
                    self.leave(flow);
                    if flow != TryFlow::Continue {
                        v = Val::Tainted;
                    }
                }
                "!" if self.m.lang == Lang::Web => *pos += 1,
                _ => break,
            }
        }
        v
    }

    fn method(
        &self,
        v: &Val,
        name: &str,
        args: &[Val],
        target: Option<&str>,
        at: usize,
    ) -> Option<Val> {
        let lang = self.m.lang;
        let size = if lang == Lang::Rust {
            Num::Uint
        } else {
            Num::Int
        };
        match name {
            "to_string" | "toString" if args.is_empty() => {
                return match v {
                    Val::Str(_) => Some(v.clone()),
                    Val::Num(n, _) if exact_int(*n) && !(*n == 0.0 && n.is_sign_negative()) => {
                        Some(Val::Str((*n as i64).to_string()))
                    }
                    _ => None,
                };
            }
            // The wrapper is transparent: `Some(5)` is the value 5 and `None` is `Nil`.
            "clone" | "to_owned" | "copied" | "cloned" | "as_deref" | "as_mut" | "unwrap"
            | "expect" | "borrow" | "copy"
                if !matches!(v, Val::Nil | Val::Free | Val::Tainted) =>
            {
                return Some(v.clone());
            }
            "as_ref" if matches!(v, Val::Num(..) | Val::Bool(_) | Val::Empty) => {
                return Some(v.clone());
            }
            "as_str" if matches!(v, Val::Str(_)) => return Some(v.clone()),
            "iter" | "into_iter" | "to_vec" | "as_slice" | "collect" if *v == Val::Empty => {
                return Some(Val::Empty);
            }
            "iter" | "into_iter" if *v == Val::EmptyMap => return Some(Val::Empty),
            "is_some" | "is_none" => {
                return match v {
                    Val::Free | Val::Tainted => None,
                    other => Some(Val::Bool((*other == Val::Nil) == (name == "is_none"))),
                };
            }
            "unwrap_or" | "unwrap_or_default" | "unwrap_or_else" => {
                return match v {
                    Val::Nil if name == "unwrap_or" => args.first().cloned(),
                    Val::Nil | Val::Free | Val::Tainted => None,
                    known => Some(known.clone()),
                };
            }
            _ => {}
        }
        match v {
            Val::Num(n, k) => number_method(*n, *k, name, args, |n| self.fits(n, at)),
            Val::Str(s) => string_method(s, name, args, size, lang),
            Val::Empty | Val::EmptyMap => match (lang, name) {
                (_, "len" | "count") => Some(Val::Num(0.0, size)),
                // The result type decides between integer and float zero.
                (Lang::Rust, "sum") => match target? {
                    "f64" => Some(Val::Num(0.0, Num::Real)),
                    "usize" | "u128" | "u64" | "u32" | "u16" | "u8" => {
                        Some(Val::Num(0.0, Num::Uint))
                    }
                    "isize" | "i128" | "i64" | "i32" | "i16" | "i8" => {
                        Some(Val::Num(0.0, Num::Int))
                    }
                    _ => None,
                },
                (_, "is_empty") => Some(Val::Bool(true)),
                (Lang::Rust, "first" | "last" | "max" | "min" | "next" | "get" | "pop") => {
                    Some(Val::Nil)
                }
                (Lang::Web, "get" | "at" | "pop" | "shift" | "find") => Some(Val::Nil),
                // `{}.get(k)` is None, `{}.pop(k)` raises, and a default replaces both.
                (Lang::Python, "get" | "pop") if *v == Val::EmptyMap => match args {
                    [_] if name == "get" => Some(Val::Nil),
                    [_, default] => Some(default.clone()),
                    _ => None,
                },
                (
                    _,
                    "map" | "filter" | "filter_map" | "rev" | "skip" | "take" | "keys" | "values"
                    | "items" | "enumerate" | "slice" | "flat_map",
                ) => Some(Val::Empty),
                _ => None,
            },
            _ => None,
        }
    }
}

/// Integer type of a Rust literal suffix or an untyped literal, exact values only.
fn number(text: &str, lang: Lang) -> Val {
    let clean = text.replace('_', "");
    let base_prefix = ["0x", "0X", "0b", "0B", "0o", "0O"]
        .iter()
        .any(|p| clean.starts_with(p));
    // Single-precision `f32` literals are tainted conservatively to avoid f64/f32
    // rounding, subnormal, and untyped-float-inference mismatches.
    if !base_prefix && clean.ends_with("f32") {
        return Val::Tainted;
    }
    let suffix = |names: &[&str]| names.iter().any(|s| clean.ends_with(s));
    let kind = if !base_prefix && clean.ends_with("f64") {
        Num::Real
    } else if suffix(&["usize", "u128", "u64", "u32", "u16", "u8"]) {
        Num::Uint
    } else if suffix(&["isize", "i128", "i64", "i32", "i16", "i8", "n"]) {
        Num::Int
    } else if !base_prefix && clean.contains(['.', 'e', 'E']) {
        Num::Real
    } else {
        Num::Int
    };
    if kind != Num::Real && !is_exact_f64_int(text) {
        return Val::Tainted;
    }
    parse_num(text, lang).map_or(Val::Tainted, |n| Val::Num(n, kind))
}

/// Standard library heads whose modelled functions keep their meaning.
fn rust_std_path(head: &str) -> bool {
    matches!(
        head,
        "std"
            | "core"
            | "cmp"
            | "Ord"
            | "Option"
            | "Result"
            | "String"
            | "Vec"
            | "VecDeque"
            | "HashSet"
            | "BTreeSet"
            | "HashMap"
            | "BTreeMap"
            | "f64"
    )
}

/// Result of a builtin. `head` is the first segment of a qualified name.
fn function(lang: Lang, head: Option<&str>, name: &str, args: &[Val]) -> Option<Val> {
    let one = args.first();
    let number = |v: Option<&Val>| match v {
        Some(Val::Num(n, k)) => Some((*n, *k)),
        _ => None,
    };
    let bare = head.is_none();
    match (lang, name) {
        (Lang::Rust, "Some" | "Ok") => match one? {
            Val::Nil | Val::Free | Val::Tainted => None,
            v => Some(v.clone()),
        },
        (Lang::Rust, "new") => match head? {
            "String" => Some(Val::Str(String::new())),
            "HashMap" | "BTreeMap" => Some(Val::EmptyMap),
            "Vec" | "HashSet" | "VecDeque" | "BTreeSet" => Some(Val::Empty),
            _ => None,
        },
        (Lang::Python, "list" | "tuple" | "sorted" | "set" | "reversed") if bare => match args {
            [] if matches!(name, "list" | "tuple" | "set") => Some(Val::Empty),
            [Val::Empty | Val::EmptyMap] => Some(Val::Empty),
            [Val::Str(s)] if s.is_empty() => Some(Val::Empty),
            _ => None,
        },
        (Lang::Python, "dict") if bare && args.is_empty() => Some(Val::EmptyMap),
        (Lang::Python, "range") if bare => {
            let bound = |v: &Val| match v {
                Val::Num(n, Num::Int | Num::Uint) => Some(*n),
                _ => None,
            };
            let empty = match args {
                [stop] => bound(stop)? <= 0.0,
                [start, stop] => bound(start)? >= bound(stop)?,
                _ => return None,
            };
            empty.then_some(Val::Empty)
        }
        (Lang::Python, "str") | (Lang::Web, "String") | (Lang::Go, "string") if bare => match one {
            Some(Val::Str(_)) => one.cloned(),
            None if lang != Lang::Go => Some(Val::Str(String::new())),
            _ => None,
        },
        (Lang::Python | Lang::Go, "len") | (Lang::Go, "cap") if bare => match one? {
            Val::Empty | Val::EmptyMap => Some(Val::Num(0.0, Num::Int)),
            Val::Nil if lang == Lang::Go => Some(Val::Num(0.0, Num::Int)),
            Val::Str(s) if lang == Lang::Python => {
                Some(Val::Num(s.chars().count() as f64, Num::Int))
            }
            Val::Str(s) => Some(Val::Num(s.len() as f64, Num::Int)),
            _ => None,
        },
        (Lang::Python, "sum") if bare => match args {
            [Val::Empty | Val::EmptyMap] => Some(Val::Num(0.0, Num::Int)),
            [Val::Empty | Val::EmptyMap, start] => Some(start.clone()),
            _ => None,
        },
        (Lang::Python, "bool") | (Lang::Web, "Boolean") if bare => {
            Some(from_tri(truth(one?, lang)))
        }
        (_, "max" | "min") if args.len() >= 2 && (bare || lang != Lang::Go) => {
            if bare && lang == Lang::Web {
                return None;
            }
            let (mut best, mut kind) = number(one)?;
            for arg in &args[1..] {
                let (b, kb) = number(Some(arg))?;
                if kb == Num::Real {
                    kind = Num::Real;
                }
                best = match (name, lang) {
                    // `Math.max` propagates NaN and `f64::max` drops it. Python's result depends
                    // on the order of the arguments.
                    (_, Lang::Web) if best.is_nan() || b.is_nan() => f64::NAN,
                    (_, Lang::Python | Lang::Go) if best.is_nan() || b.is_nan() => return None,
                    ("max", _) => best.max(b),
                    _ => best.min(b),
                };
            }
            Some(Val::Num(best, kind))
        }
        (Lang::Python, "abs") | (Lang::Web, "abs") if bare == (lang == Lang::Python) => {
            number(one).map(|(n, k)| Val::Num(n.abs(), k))
        }
        (Lang::Python, "isnan") | (Lang::Web, "isNaN") | (Lang::Go, "IsNaN") => {
            number(one).map(|(n, _)| Val::Bool(n.is_nan()))
        }
        (Lang::Python, "isfinite") | (Lang::Web, "isFinite") => {
            number(one).map(|(n, _)| Val::Bool(n.is_finite()))
        }
        (Lang::Python, "float") | (Lang::Go, "float64") if bare => {
            number(one).map(|(n, _)| Val::Num(n, Num::Real))
        }
        (
            Lang::Go,
            "int8" | "int16" | "int32" | "uint8" | "uint16" | "uint32" | "byte" | "rune",
        ) if bare => {
            let (n, k) = number(one)?;
            if k == Num::Real || n.abs() >= EXACT_LIMIT {
                return None;
            }
            let n = n as i128;
            Some(match name {
                "int8" => Val::Num((n as i8) as f64, Num::Int),
                "int16" => Val::Num((n as i16) as f64, Num::Int),
                "int32" | "rune" => Val::Num((n as i32) as f64, Num::Int),
                "uint8" | "byte" => Val::Num((n as u8) as f64, Num::Uint),
                "uint16" => Val::Num((n as u16) as f64, Num::Uint),
                _ => Val::Num((n as u32) as f64, Num::Uint),
            })
        }
        (Lang::Python, "int") | (Lang::Go, "int" | "int64") if bare => {
            number(one).map(|(n, _)| exact_number(n.trunc(), Num::Int))
        }
        (Lang::Go, "uint" | "uint64") if bare => number(one)
            .filter(|(n, _)| *n >= 0.0)
            .map(|(n, _)| exact_number(n.trunc(), Num::Uint)),
        _ => None,
    }
}

/// `v as ty`: float conversions saturate, integer conversions keep the low bits.
fn rust_cast(v: &Val, ty: &str) -> Val {
    let Val::Num(n, k) = *v else {
        return Val::Tainted;
    };
    if ty == "f64" {
        return Val::Num(n, Num::Real);
    }
    let bounds = match ty {
        "u8" => (0.0, f64::from(u8::MAX)),
        "u16" => (0.0, f64::from(u16::MAX)),
        "u32" => (0.0, f64::from(u32::MAX)),
        "i8" => (f64::from(i8::MIN), f64::from(i8::MAX)),
        "i16" => (f64::from(i16::MIN), f64::from(i16::MAX)),
        "i32" => (f64::from(i32::MIN), f64::from(i32::MAX)),
        "u64" | "u128" | "usize" => (0.0, f64::INFINITY),
        "i64" | "i128" | "isize" => (f64::NEG_INFINITY, f64::INFINITY),
        _ => return Val::Tainted,
    };
    let kind = if ty.starts_with('u') {
        Num::Uint
    } else {
        Num::Int
    };
    if k == Num::Real {
        let n = if n.is_nan() {
            0.0
        } else {
            n.clamp(bounds.0, bounds.1).trunc()
        };
        return exact_number(n, kind);
    }
    if !exact_int(n) {
        return Val::Tainted;
    }
    let i = n as i128;
    let wrapped = match ty {
        "u8" => (i as u8) as f64,
        "u16" => (i as u16) as f64,
        "u32" => (i as u32) as f64,
        "i8" => (i as i8) as f64,
        "i16" => (i as i16) as f64,
        "i32" => (i as i32) as f64,
        _ if n < bounds.0 => return Val::Tainted,
        _ => n,
    };
    Val::Num(wrapped, kind)
}

/// Consume a TypeScript assertion as a type, never as value-level bitwise
/// operators. A malformed or unbalanced type invalidates the expression.
fn web_type_end(m: &Module<'_>, mut pos: usize, hi: usize) -> Option<usize> {
    let mut need_type = true;
    while pos < hi {
        match m.text(pos) {
            "readonly" | "keyof" | "typeof" | "unique" if need_type => pos += 1,
            "(" | "{" | "[" if need_type || m.text(pos) == "[" => {
                pos = close_of(&m.toks, pos).filter(|c| *c <= hi)?;
                need_type = false;
            }
            "<" if !need_type => {
                let mut depth = 1;
                pos += 1;
                while pos < hi && depth > 0 {
                    match m.text(pos) {
                        "(" | "[" | "{" => {
                            pos = close_of(&m.toks, pos).filter(|c| *c <= hi)?;
                            continue;
                        }
                        "<" => depth += 1,
                        ">" => depth -= 1,
                        _ => {}
                    }
                    pos += 1;
                }
                if depth != 0 {
                    return None;
                }
            }
            "." | "|" | "&" | "=>" if !need_type => {
                need_type = true;
                pos += 1;
            }
            _ if need_type && matches!(m.toks[pos].kind, Kind::Ident | Kind::Str | Kind::Num) => {
                pos += 1;
                need_type = false;
            }
            _ => break,
        }
    }
    (!need_type).then_some(pos)
}

/// `fits` tells whether an integer stays inside every type the surrounding code names. Outside of
/// it the saturated, wrapped or overflowing result depends on a width the value does not carry.
fn number_method(
    n: f64,
    k: Num,
    name: &str,
    args: &[Val],
    fits: impl Fn(f64) -> bool,
) -> Option<Val> {
    let arg = |i: usize| match args.get(i) {
        Some(Val::Num(a, _)) => Some(*a),
        _ => None,
    };
    let in_range = |v: f64| {
        let inside = k == Num::Real || (fits(v) && (k != Num::Uint || v >= 0.0));
        if inside {
            exact_number(v, k)
        } else {
            Val::Tainted
        }
    };
    let result = |op: &str| -> Option<f64> {
        let a = arg(0)?;
        Some(match op {
            "add" => n + a,
            "sub" => n - a,
            "mul" => n * a,
            _ => return None,
        })
    };
    if k != Num::Real
        && let Some((mode, op)) = name.split_once('_')
        && matches!(mode, "checked" | "saturating" | "wrapping")
        && let Some(v) = result(op)
    {
        return Some(match mode {
            "saturating" if k == Num::Uint && v < 0.0 => Val::Num(0.0, k),
            "checked" if k == Num::Uint && v < 0.0 => Val::Nil,
            _ => in_range(v),
        });
    }
    Some(match name {
        "is_nan" => Val::Bool(n.is_nan()),
        "is_finite" => Val::Bool(n.is_finite()),
        "is_infinite" => Val::Bool(n.is_infinite()),
        "is_normal" => Val::Bool(n.is_normal()),
        "is_positive" => Val::Bool(n > 0.0),
        "is_sign_positive" => Val::Bool(n.is_sign_positive()),
        // IEEE-754: `f64::max`/`min` drop a NaN operand, `clamp` keeps it —
        // BUT Rust `f64::clamp(min, max)` asserts `min <= max` FIRST (panicking even on `NaN.clamp(1.0, 0.0)` or `NaN.clamp(NaN, 1.0)`!).
        "max" => Val::Num(n.max(arg(0)?), k),
        "min" => Val::Num(n.min(arg(0)?), k),
        "clamp" => {
            let (lo, hi) = (arg(0)?, arg(1)?);
            if lo <= hi {
                if n.is_nan() {
                    Val::Num(n, k)
                } else {
                    Val::Num(n.max(lo).min(hi), k)
                }
            } else {
                // Inverted or NaN bounds panic before returning.
                return None;
            }
        }
        "abs" => in_range(n.abs()),
        "sqrt" | "floor" | "ceil" | "round" | "trunc" | "powi" | "powf" | "exp" | "ln"
            if n.is_nan() =>
        {
            Val::Num(n, k)
        }
        "checked_div" | "checked_rem" if k != Num::Real => match arg(0)? {
            0.0 => Val::Nil,
            // Two's-complement `INT_MIN / -1` and `INT_MIN % -1` both overflow to `None`.
            // Stay conservatively `Val::Tainted` when `-n` exceeds the narrowest named type.
            a if k == Num::Int && a == -1.0 && !fits(-n) => Val::Tainted,
            a if name == "checked_div" => in_range((n / a).trunc()),
            a => in_range(n % a),
        },
        "partial_cmp" if n.is_nan() || arg(0)?.is_nan() => Val::Nil,
        _ => return None,
    })
}

fn string_method(s: &str, name: &str, args: &[Val], size: Num, lang: Lang) -> Option<Val> {
    // A second argument moves the search position, which is not modelled.
    let text = match args {
        [Val::Str(t)] => Some(t.as_str()),
        _ => None,
    };
    // Python counts characters, JavaScript counts UTF-16 units, the rest count bytes.
    let index = |found: Option<usize>| match found {
        Some(i) => {
            let before = s.get(..i).unwrap_or("");
            let units = match lang {
                Lang::Python => before.chars().count(),
                Lang::Web => before.encode_utf16().count(),
                _ => i,
            };
            Val::Num(units as f64, size)
        }
        None if matches!(lang, Lang::Rust) => Val::Nil,
        None => Val::Num(-1.0, Num::Int),
    };
    let offset = || match args {
        [Val::Num(n, _)] if *n >= 0.0 => Some(*n as usize),
        _ => None,
    };
    Some(match name {
        "len" => Val::Num(s.len() as f64, size),
        "is_empty" => Val::Bool(s.is_empty()),
        "is_ascii" | "isascii" => Val::Bool(s.is_ascii()),
        "is_char_boundary" => Val::Bool(s.is_char_boundary(offset()?)),
        "floor_char_boundary" => {
            let mut i = offset()?.min(s.len());
            while !s.is_char_boundary(i) {
                i -= 1;
            }
            Val::Num(i as f64, size)
        }
        "starts_with" | "startswith" | "startsWith" => Val::Bool(s.starts_with(text?)),
        "ends_with" | "endswith" | "endsWith" => Val::Bool(s.ends_with(text?)),
        "contains" | "includes" => Val::Bool(s.contains(text?)),
        "find" if lang != Lang::Web => index(s.find(text?)),
        "indexOf" => index(s.find(text?)),
        "rfind" | "lastIndexOf" => index(s.rfind(text?)),
        // The languages agree on ASCII blanks only.
        "trim" | "strip" if args.is_empty() && s.is_ascii() && !has_separator(s) => {
            Val::Str(s.trim().to_string())
        }
        "trim" if args.is_empty() && lang == Lang::Rust => Val::Str(s.trim().to_string()),
        "trim" | "strip"
            if args.is_empty()
                && !s.starts_with(|c: char| c.is_whitespace() || !c.is_alphanumeric())
                && !s.ends_with(|c: char| c.is_whitespace() || !c.is_alphanumeric()) =>
        {
            Val::Str(s.to_string())
        }
        "trim_start_matches" => Val::Str(s.trim_start_matches(text?).to_string()),
        "trim_end_matches" => Val::Str(s.trim_end_matches(text?).to_string()),
        "to_lowercase" | "lower" | "toLowerCase" => Val::Str(s.to_lowercase()),
        "to_uppercase" | "upper" | "toUpperCase" => Val::Str(s.to_uppercase()),
        _ => return None,
    })
}

/// Python strips the four ASCII separators as blanks, Rust and JavaScript do not.
fn has_separator(s: &str) -> bool {
    s.contains(|c: char| ('\u{1c}'..='\u{1f}').contains(&c) || c == '\u{b}')
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slicer::SourceFile;

    fn eval(lang: &'static str, expr: &str) -> Val {
        let file = SourceFile {
            rel_path: "test".into(),
            lang,
            lines: vec![expr.into()],
        };
        let m = Module::build(&file, expr).unwrap();
        let hi = m
            .toks
            .iter()
            .position(|t| t.kind == Kind::Layout)
            .unwrap_or(m.toks.len());
        Eval::new(&m, &Env::new(), &[]).range(0, hi)
    }

    /// Value of the last statement of the first function, with `env` bound.
    fn last(lang: &'static str, src: &str, env: &[(&'static str, Val)]) -> Val {
        let file = SourceFile {
            rel_path: "test".into(),
            lang,
            lines: src.lines().map(str::to_string).collect(),
        };
        let text = file.lines.join("\n");
        let m = Module::build(&file, &text).unwrap();
        let f = &m.funcs[0];
        let env = env.iter().cloned().collect();
        let mut hi = f.body.1;
        while m.text(hi - 1) == ";" {
            hi -= 1;
        }
        let lo = f.body.0 + usize::from(m.text(f.body.0) == "return");
        Eval::new(&m, &env, &f.params).range(lo, hi)
    }

    const INT: fn(f64) -> Val = |n| Val::Num(n, Num::Int);

    #[test]
    fn pass10_prefix_operators_keep_their_language_meaning() {
        for (lang, expr, want) in [
            ("typescript", "+\"5\"", Val::Tainted),
            ("typescript", "+1", Val::Tainted),
            ("go", "&x", Val::Tainted),
            ("go", "+1", INT(1.0)),
            ("python", "-2 ** 2", INT(-4.0)),
            ("python", "2 ** 3 ** 2", INT(512.0)),
            ("python", "(-2) ** 2", INT(4.0)),
            ("python", "2 ** -1", Val::Tainted),
            ("rust", "-1 as u8", Val::Num(255.0, Num::Uint)),
            ("rust", "300 as u8", Val::Num(44.0, Num::Uint)),
            ("rust", "-1.5 as u32", Val::Num(0.0, Num::Uint)),
        ] {
            assert_eq!(eval(lang, expr), want, "{lang}: {expr}");
        }
        let nil = [("p", Val::Nil)];
        let address = last(
            "go",
            "package p\nfunc f(p int) bool {\n\treturn &p == nil\n}",
            &nil,
        );
        assert_eq!(address, Val::Tainted);
    }

    #[test]
    fn pass10_python_comparisons_chain() {
        for (expr, want) in [
            ("1 < 2 == 2", true),
            ("3 > 2 == 1", false),
            ("1 < 3 < 2", false),
            ("0 == 0 != 1", true),
            ("1 == 1 in ''", false),
            ("(1 < 2) == True", true),
        ] {
            let want = match expr {
                // A number in a string is a type error.
                "1 == 1 in ''" => Val::Tainted,
                _ => Val::Bool(want),
            };
            assert_eq!(eval("python", expr), want, "{expr}");
        }
        // `a < b == c` with a tainted middle stays open unless a concrete link is false.
        assert_eq!(eval("python", "1 < missing == 2"), Val::Tainted);
        assert_eq!(eval("python", "2 < 1 < missing"), Val::Bool(false));
    }

    #[test]
    fn pass10_concrete_logic_is_exact_in_rust_and_go() {
        for lang in ["rust", "go"] {
            for (expr, want) in [
                ("true && false", Val::Bool(false)),
                ("true && true", Val::Bool(true)),
                ("false && missing", Val::Bool(false)),
                ("missing && false", Val::Bool(false)),
                ("true || missing", Val::Bool(true)),
                ("false || false", Val::Bool(false)),
                ("missing || false", Val::Tainted),
                ("missing && true", Val::Tainted),
                ("1 == 0 || 1 == 1", Val::Bool(true)),
            ] {
                assert_eq!(eval(lang, expr), want, "{lang}: {expr}");
            }
        }
    }

    #[test]
    fn pass10_free_operands_decide_nothing_outside_their_domain() {
        for (op, want) in [
            ("i < 0", Val::Bool(false)),
            ("i >= 0", Val::Bool(true)),
            ("0 > i", Val::Bool(false)),
            ("0 <= i", Val::Bool(true)),
            ("i < 1", Val::Tainted),
            ("i > 0", Val::Tainted),
            ("i == 0", Val::Tainted),
            ("i != 0", Val::Tainted),
            ("i == i", Val::Tainted),
            ("s < 0", Val::Tainted),
            ("s >= 0", Val::Tainted),
            ("i < 0 || s > 0", Val::Tainted),
        ] {
            let src = format!("fn f(i: u32, s: i32) -> bool {{ {op} }}");
            assert_eq!(last("rust", &src, &[]), want, "{op}");
            let tainted = [("i", Val::Tainted)];
            assert_eq!(last("rust", &src, &tainted), want, "tainted {op}");
        }
        for (lang, expr) in [
            ("python", "def f(x):\n    return bool(x)\n"),
            ("python", "def f(x):\n    return x and x\n"),
            ("typescript", "function f(x) { return Boolean(x); }"),
            ("typescript", "function f(x) { return x || x; }"),
        ] {
            assert_eq!(last(lang, expr, &[]), Val::Tainted, "{expr}");
        }
    }

    #[test]
    fn pass10_fixed_width_results_outside_the_type_are_unknown() {
        let uint = |n: f64| Val::Num(n, Num::Uint);
        let u8_200 = [("x", Val::Num(200.0, Num::Uint))];
        for (lang, src, want) in [
            (
                "go",
                "package p\nfunc f(x uint8) uint8 {\n\treturn x + 100\n}",
                Val::Tainted,
            ),
            (
                "go",
                "package p\nfunc f(x uint8) uint8 {\n\treturn x + 50\n}",
                uint(250.0),
            ),
            (
                "go",
                "package p\nfunc f(x uint) uint {\n\treturn x + 100\n}",
                uint(300.0),
            ),
            (
                "rust",
                "fn f(x: u8) -> u8 { x.saturating_add(100) }",
                Val::Tainted,
            ),
            (
                "rust",
                "fn f(x: u8) -> u8 { x.saturating_add(5) }",
                uint(205.0),
            ),
            (
                "rust",
                "fn f(x: u8) -> u8 { x.saturating_sub(250) }",
                uint(0.0),
            ),
            (
                "rust",
                "fn f(x: u8) -> u8 { x.wrapping_add(100) }",
                Val::Tainted,
            ),
            (
                "rust",
                "fn f(x: u8) -> u8 { x.wrapping_sub(201) }",
                Val::Tainted,
            ),
            (
                "rust",
                "fn f(x: u8) -> Option<u8> { x.checked_add(100) }",
                Val::Tainted,
            ),
            (
                "rust",
                "fn f(x: u8) -> Option<u8> { x.checked_sub(201) }",
                Val::Nil,
            ),
            (
                "rust",
                "fn f(x: u32) -> u32 { x.saturating_add(100) }",
                uint(300.0),
            ),
        ] {
            assert_eq!(last(lang, src, &u8_200), want, "{src}");
        }
        let low = [("x", INT(-100.0))];
        let src = "fn f(x: i8) -> i8 { x.saturating_sub(100) }";
        assert_eq!(last("rust", src, &low), Val::Tainted);
    }

    #[test]
    fn pass10_methods_do_not_invent_types_defaults_or_positions() {
        let empty = [
            ("xs", Val::Empty),
            ("d", Val::EmptyMap),
            ("n", Val::Num(3.0, Num::Uint)),
        ];
        for (lang, src, want) in [
            ("rust", "fn f(n: u32) -> i64 { n.into() }", Val::Tainted),
            (
                "rust",
                "fn f(xs: &[f64]) -> f64 { xs.iter().sum() }",
                Val::Tainted,
            ),
            (
                "rust",
                "fn f(xs: &[f64]) -> f64 { xs.iter().sum::<f64>() }",
                Val::Num(0.0, Num::Real),
            ),
            ("python", "def f(d):\n    return d.get('k', 7)\n", INT(7.0)),
            ("python", "def f(d):\n    return d.pop('k', 7)\n", INT(7.0)),
            ("python", "def f(d):\n    return d.pop('k')\n", Val::Tainted),
            ("python", "def f(d):\n    return d.get('k')\n", Val::Nil),
        ] {
            assert_eq!(last(lang, src, &empty), want, "{src}");
        }
        for (lang, expr, want) in [
            ("typescript", "\"abc\".startsWith(\"b\", 1)", Val::Tainted),
            ("typescript", "\"abc\".includes(\"a\", 1)", Val::Tainted),
            ("typescript", "\"abc\".indexOf(\"a\", 1)", Val::Tainted),
            ("python", "'abc'.startswith('b', 1)", Val::Tainted),
            ("python", "'abc'.endswith('b', 0, 2)", Val::Tainted),
            ("typescript", "\"abc\".startsWith(\"a\")", Val::Bool(true)),
            // Offsets use the unit of the language.
            ("python", "'éb'.find('b')", INT(1.0)),
            ("python", "'ébéb'.rfind('b')", INT(3.0)),
            ("python", "'😀b'.find('b')", INT(1.0)),
            ("typescript", "\"éb\".indexOf(\"b\")", INT(1.0)),
            ("typescript", "\"😀b\".indexOf(\"b\")", INT(2.0)),
            ("typescript", "\"😀bb\".lastIndexOf(\"b\")", INT(3.0)),
            ("rust", "\"éb\".find(\"b\")", Val::Num(2.0, Num::Uint)),
            ("python", "'abc'.find('z')", INT(-1.0)),
        ] {
            assert_eq!(eval(lang, expr), want, "{lang}: {expr}");
        }
    }

    #[test]
    fn pass10_precedence_follows_the_language() {
        // Go shifts bind like `*`, so the right operand of `-` is opaque.
        let src = "package p\nfunc f(n uint, d uint) uint {\n\treturn n - d << 1\n}";
        let file = SourceFile {
            rel_path: "test".into(),
            lang: "go",
            lines: src.lines().map(str::to_string).collect(),
        };
        let m = Module::build(&file, src).unwrap();
        let f = &m.funcs[0];
        let op = (f.body.0..f.body.1).find(|&i| m.text(i) == "-").unwrap();
        let env: Env<'_> = [("n", INT(4.0)), ("d", INT(1.0))].into_iter().collect();
        let got = crate::symbolic::replay::operands(&m, op, f.body.1, &env);
        assert_eq!(got, Some((INT(4.0), Val::Tainted)));
        // JavaScript compares before it tests equality.
        assert_eq!(eval("typescript", "true === 1 < 2"), Val::Bool(true));
    }

    #[test]
    fn pass10_shadowed_builtins_are_not_builtins() {
        let src = "def f(xs):\n    return len(xs)\ndef len(xs):\n    return 1\n";
        assert_eq!(last("python", src, &[("xs", Val::Empty)]), Val::Tainted);
        let src = "from lib import size, len\ndef f(xs):\n    return len(xs)\n";
        assert_eq!(last("python", src, &[("xs", Val::Empty)]), Val::Tainted);
        assert_eq!(eval("python", "('a',)"), Val::Tainted);
        assert_eq!(eval("python", "'\\a'"), Val::Tainted);
    }
}
