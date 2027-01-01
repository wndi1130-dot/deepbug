//! Witness replay: run a concrete counterexample along the path conditions to one token.
//!
//! Every defect law asks the same question: "does this input reach that expression, and which
//! operands does it see there?". Answering it once replaces a per-law list of guard patterns.
//! Values are concrete when they follow from the witness, `Free` when they are independent of it
//! (a solver may pick them), and `Tainted` when they depend on it through code we do not model.
//! A `Tainted` path condition makes the answer `Unknown`; it is never rounded up to a proof.

use std::collections::{HashMap, HashSet};

use crate::symbolic::lex::{Kind, Lang, close_of, unescape};
use crate::symbolic::module::{ConstVal, Module, is_exact_f64_int, parse_num, split_commas};

const MAX_REC: usize = 64;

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
    Tainted,
    Free,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tri {
    True,
    False,
    Unknown,
    Free,
}

pub type Env<'a> = HashMap<&'a str, Val>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reach {
    Yes,
    /// Blocked by the guard on this zero-based line.
    No(usize),
    Unknown,
}

pub struct Arrival<'a> {
    pub reach: Reach,
    pub env: Env<'a>,
    /// True when replay existentially picked one branch of a `Tri::Free` fork whose
    /// paths diverged in `env` — valid for existential `PROVEN`, never universal `DISCHARGED`.
    pub existential: bool,
}

fn truth(v: &Val, lang: Lang) -> Tri {
    let dynamic = matches!(lang, Lang::Python | Lang::Web);
    let known = |b: bool| if b { Tri::True } else { Tri::False };
    match v {
        Val::Bool(b) => known(*b),
        Val::Free => Tri::Free,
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

fn not(t: Tri) -> Tri {
    match t {
        Tri::True => Tri::False,
        Tri::False => Tri::True,
        other => other,
    }
}

fn from_tri(t: Tri) -> Val {
    match t {
        Tri::True => Val::Bool(true),
        Tri::False => Val::Bool(false),
        Tri::Unknown => Val::Tainted,
        Tri::Free => Val::Free,
    }
}

/// Expression evaluator over a token range.
pub struct Eval<'m, 'a> {
    m: &'m Module<'a>,
    env: &'m Env<'a>,
    /// Operator token whose operand values should be captured.
    probe: Option<usize>,
    pub operands: Option<(Val, Val)>,
    depth: usize,
}

impl<'m, 'a> Eval<'m, 'a> {
    pub fn new(m: &'m Module<'a>, env: &'m Env<'a>) -> Self {
        Self {
            m,
            env,
            probe: None,
            operands: None,
            depth: 0,
        }
    }

    pub fn probing(m: &'m Module<'a>, env: &'m Env<'a>, probe: usize) -> Self {
        Self {
            probe: Some(probe),
            ..Self::new(m, env)
        }
    }

    fn nested(&self) -> Self {
        Self {
            m: self.m,
            env: self.env,
            probe: None,
            operands: None,
            depth: self.depth + 1,
        }
    }

    /// `Tainted` when the range uses a witness-dependent name, module constant/global, or `f32` literal; `Free` otherwise.
    fn mix(&self, lo: usize, hi: usize) -> Val {
        let uses = |i: usize| {
            let t = &self.m.toks[i];
            match t.kind {
                Kind::Ident => {
                    !matches!(self.m.text(i.wrapping_sub(1)), "." | "?.")
                        && (self.env.contains_key(t.text) || self.m.consts.contains_key(t.text))
                }
                Kind::Num => {
                    let clean = t.text.replace('_', "");
                    let base = clean.starts_with("0x")
                        || clean.starts_with("0X")
                        || clean.starts_with("0b")
                        || clean.starts_with("0B")
                        || clean.starts_with("0o")
                        || clean.starts_with("0O");
                    !base && clean.ends_with("f32")
                }
                Kind::Template | Kind::Str => t
                    .text
                    .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                    .any(|w| t.text.contains('{') && self.env.contains_key(w)),
                _ => false,
            }
        };
        if (lo..hi.min(self.m.toks.len())).any(uses) {
            Val::Tainted
        } else {
            Val::Free
        }
    }

    fn fallback(&self, vals: &[&Val], lo: usize, hi: usize) -> Val {
        if vals.iter().any(|v| matches!(v, Val::Tainted)) {
            Val::Tainted
        } else {
            self.mix(lo, hi)
        }
    }

    /// Value of a complete range; anything the grammar does not cover degrades to `fallback`.
    pub fn range(&mut self, lo: usize, hi: usize) -> Val {
        if lo >= hi {
            return Val::Free;
        }
        let mut pos = lo;
        let v = self.expr(&mut pos, hi, 0);
        if pos >= hi {
            v
        } else {
            self.fallback(&[&v], lo, hi)
        }
    }

    fn power(&self, i: usize) -> Option<(u8, &'a str)> {
        let op = self.m.text(i);
        let p = match op {
            "||" | "or" | "??" => 2,
            "&&" | "and" => 3,
            "==" | "!=" | "<" | "<=" | ">" | ">=" | "===" | "!==" | "in" | "is" | "not"
            | "instanceof" => 5,
            "|" | "^" | "&" => 6,
            "<<" => 7,
            "+" | "-" => 8,
            "*" | "/" | "%" | "//" => 9,
            "**" => 11,
            _ => return None,
        };
        let python_word = matches!(op, "or" | "and" | "is" | "not");
        (!python_word || self.m.lang == Lang::Python).then_some((p, op))
    }

    fn expr(&mut self, pos: &mut usize, hi: usize, min: u8) -> Val {
        if self.depth >= MAX_REC {
            *pos = hi;
            return Val::Tainted;
        }
        self.depth += 1;
        let result = self.expr_inner(pos, hi, min);
        self.depth -= 1;
        result
    }

    fn expr_inner(&mut self, pos: &mut usize, hi: usize, min: u8) -> Val {
        let start = *pos;
        let mut left = self.unary(pos, hi);
        while *pos < hi {
            // `a if c else b` and `c ? a : b`.
            if min == 0 && self.m.lang == Lang::Python && self.m.text(*pos) == "if" {
                *pos += 1;
                let c = self.expr(pos, hi, 1);
                if self.m.text(*pos) != "else" {
                    return self.fallback(&[&left, &c], start, hi);
                }
                *pos += 1;
                let other = self.expr(pos, hi, 0);
                left = match truth(&c, self.m.lang) {
                    Tri::True => left,
                    Tri::False => other,
                    Tri::Unknown => Val::Tainted,
                    Tri::Free => {
                        if matches!((&left, &other), (Val::Free, Val::Free)) {
                            self.fallback(&[&left, &c, &other], start, *pos)
                        } else {
                            // Constrained choice (e.g. `1 if flag else 2`) is NOT unconstrained Free!
                            Val::Tainted
                        }
                    }
                };
                continue;
            }
            if min == 0 && self.m.lang == Lang::Web && self.m.text(*pos) == "?" {
                *pos += 1;
                let yes = self.expr(pos, hi, 0);
                if self.m.text(*pos) != ":" {
                    return self.fallback(&[&left, &yes], start, hi);
                }
                *pos += 1;
                let no = self.expr(pos, hi, 0);
                left = match truth(&left, self.m.lang) {
                    Tri::True => yes,
                    Tri::False => no,
                    Tri::Unknown => Val::Tainted,
                    Tri::Free => {
                        if matches!((&yes, &no), (Val::Free, Val::Free)) {
                            self.fallback(&[&left, &yes, &no], start, *pos)
                        } else {
                            Val::Tainted
                        }
                    }
                };
                continue;
            }
            // Handle 2-token `>>` (and JS `>>>`) right-shift without breaking nested generics `Vec<Option<T>>`!
            let (power, mut op) = if self.m.text(*pos) == ">" && self.m.text(*pos + 1) == ">" {
                (7, ">>")
            } else if let Some(pair) = self.power(*pos) {
                pair
            } else {
                break;
            };
            if power < min.max(1) {
                break;
            }
            let at = *pos;
            *pos += 1;
            if op == ">>" {
                *pos += 1;
                if self.m.lang == Lang::Web && self.m.text(*pos) == ">" {
                    *pos += 1;
                }
            } else if op == "is" && self.m.text(*pos) == "not" {
                op = "is not";
                *pos += 1;
            } else if op == "not" {
                if self.m.text(*pos) != "in" {
                    return self.fallback(&[&left], start, hi);
                }
                op = "not in";
                *pos += 1;
            }
            let right = self.expr(pos, hi, power + 1);
            if self.probe == Some(at) {
                self.operands = Some((left.clone(), right.clone()));
            }
            left = self.binary(op, left, right, start, *pos);
        }
        left
    }

    fn binary(&self, op: &str, a: Val, b: Val, lo: usize, hi: usize) -> Val {
        let lang = self.m.lang;
        match op {
            "&&" | "and" | "||" | "or" => {
                let or = matches!(op, "||" | "or");
                let stop = if or { Tri::True } else { Tri::False };
                let (ta, tb) = (truth(&a, lang), truth(&b, lang));
                if ta == stop {
                    a
                } else if ta == not(stop) {
                    b
                } else if tb == stop {
                    from_tri(stop)
                } else {
                    self.fallback(&[&a, &b], lo, hi)
                }
            }
            "??" => match a {
                Val::Nil => b,
                Val::Tainted => Val::Tainted,
                Val::Free => self.fallback(&[&a, &b], lo, hi),
                known => known,
            },
            "==" | "===" | "is" => self.equal(op, &a, &b, lo, hi),
            "!=" | "!==" | "is not" => {
                let eq_op = if op == "is not" { "is" } else { "==" };
                from_tri(not(truth(&self.equal(eq_op, &a, &b, lo, hi), lang)))
            }
            "in" | "not in" => {
                let found = match (&a, &b) {
                    (_, Val::Empty | Val::EmptyMap) => Tri::False,
                    (Val::Str(x), Val::Str(y)) => {
                        if y.contains(x.as_str()) {
                            Tri::True
                        } else {
                            Tri::False
                        }
                    }
                    _ => truth(&self.fallback(&[&a, &b], lo, hi), lang),
                };
                from_tri(if op == "in" { found } else { not(found) })
            }
            _ => match (&a, &b) {
                (Val::Num(x, kx), Val::Num(y, ky)) => self.arithmetic(op, (*x, *kx), (*y, *ky)),
                (Val::Str(x), Val::Str(y)) if op == "+" => Val::Str(format!("{x}{y}")),
                _ => self.fallback(&[&a, &b], lo, hi),
            },
        }
    }

    fn arithmetic(&self, op: &str, (x, kx): (f64, Num), (y, ky): (f64, Num)) -> Val {
        let kind = if kx == Num::Real || ky == Num::Real {
            Num::Real
        } else if kx == Num::Uint || ky == Num::Uint {
            Num::Uint
        } else {
            Num::Int
        };
        let integral = kind != Num::Real && self.m.lang != Lang::Web;
        let value = match op {
            "<" => return Val::Bool(x < y),
            "<=" => return Val::Bool(x <= y),
            ">" => return Val::Bool(x > y),
            ">=" => return Val::Bool(x >= y),
            "+" => x + y,
            "-" if kind == Num::Uint && x < y => return Val::Tainted,
            "-" => x - y,
            "*" => x * y,
            "/" | "%" | "//" if y == 0.0 && integral => return Val::Tainted,
            "/" if integral && self.m.lang != Lang::Python => (x / y).trunc(),
            "/" => x / y,
            "//" => (x / y).floor(),
            "%" => x % y,
            "**" => x.powf(y),
            _ => return Val::Tainted,
        };
        Val::Num(value, kind)
    }

    fn equal(&self, op: &str, a: &Val, b: &Val, lo: usize, hi: usize) -> Val {
        match (a, b) {
            (Val::Tainted, _) | (_, Val::Tainted) => Val::Tainted,
            (Val::Free, _) | (_, Val::Free) => self.mix(lo, hi),
            (Val::Num(x, _), Val::Num(y, _)) => Val::Bool(x == y),
            (Val::Str(x), Val::Str(y)) => Val::Bool(x == y),
            (Val::Bool(x), Val::Bool(y)) => Val::Bool(x == y),
            (Val::Nil, Val::Nil) => Val::Bool(true),
            (Val::Empty | Val::EmptyMap, Val::Empty | Val::EmptyMap)
                if op == "is" || self.m.lang == Lang::Web =>
            {
                self.mix(lo, hi)
            }
            (Val::Empty, Val::Empty) | (Val::EmptyMap, Val::EmptyMap) => Val::Bool(true),
            (Val::Empty, Val::EmptyMap) | (Val::EmptyMap, Val::Empty) => Val::Bool(false),
            (Val::Nil, _) | (_, Val::Nil) => Val::Bool(false),
            _ => self.mix(lo, hi),
        }
    }

    fn unary(&mut self, pos: &mut usize, hi: usize) -> Val {
        if self.depth >= MAX_REC {
            *pos = hi;
            return Val::Tainted;
        }
        self.depth += 1;
        let result = self.unary_inner(pos, hi);
        self.depth -= 1;
        result
    }

    fn unary_inner(&mut self, pos: &mut usize, hi: usize) -> Val {
        let start = *pos;
        let lang = self.m.lang;
        match self.m.text(start) {
            "!" => {
                *pos += 1;
                let v = self.unary(pos, hi);
                from_tri(not(truth(&v, lang)))
            }
            "not" if lang == Lang::Python => {
                *pos += 1;
                let v = self.expr(pos, hi, 4);
                from_tri(not(truth(&v, lang)))
            }
            "-" => {
                *pos += 1;
                match self.unary(pos, hi) {
                    Val::Num(n, k) => {
                        Val::Num(-n, if k == Num::Real { Num::Real } else { Num::Int })
                    }
                    other => other,
                }
            }
            "&" | "*" | "&&" | "mut" | "+" | "await" | "move" => {
                *pos += 1;
                self.unary(pos, hi)
            }
            _ => {
                let v = self.primary(pos, hi);
                self.postfix(v, start, pos, hi)
            }
        }
    }

    fn give_up(&self, _start: usize, pos: &mut usize, hi: usize) -> Val {
        *pos = hi;
        // Unmodeled syntax (`~0`, `size_of::<u32>()`, `match 1 { ... }`, `new Foo()`) is opaque
        // (`Val::Tainted`), NEVER an unconstrained caller-chosen `Val::Free`!
        Val::Tainted
    }

    fn args(&mut self, open: usize, close: usize) -> Vec<Val> {
        split_commas(&self.m.toks, open + 1, close - 1, false)
            .into_iter()
            .map(|(a, b)| {
                let mut sub = self.nested();
                sub.range(a, b)
            })
            .collect()
    }

    fn primary(&mut self, pos: &mut usize, hi: usize) -> Val {
        if self.depth >= MAX_REC {
            *pos = hi;
            return Val::Tainted;
        }
        let start = *pos;
        let Some(t) = self.m.toks.get(start).copied().filter(|_| start < hi) else {
            return Val::Free;
        };
        *pos += 1;
        match t.kind {
            Kind::Num => {
                let clean = t.text.replace('_', "");
                let base_prefix = clean.starts_with("0x")
                    || clean.starts_with("0X")
                    || clean.starts_with("0b")
                    || clean.starts_with("0B")
                    || clean.starts_with("0o")
                    || clean.starts_with("0O");
                // Single-precision `f32` literals are tainted conservatively to avoid f64/f32
                // rounding, subnormal, and untyped-float-inference mismatches.
                if !base_prefix && clean.ends_with("f32") {
                    return Val::Tainted;
                }
                let kind = if !base_prefix && clean.ends_with("f64") {
                    Num::Real
                } else if ["usize", "u128", "u64", "u32", "u16", "u8"]
                    .iter()
                    .any(|s| clean.ends_with(s))
                {
                    Num::Uint
                } else if ["isize", "i128", "i64", "i32", "i16", "i8", "n"]
                    .iter()
                    .any(|s| clean.ends_with(s))
                {
                    Num::Int
                } else if !base_prefix
                    && (clean.contains('.') || clean.contains('e') || clean.contains('E'))
                {
                    Num::Real
                } else {
                    Num::Int
                };
                if kind != Num::Real && !is_exact_f64_int(t.text) {
                    return Val::Tainted;
                }
                parse_num(t.text).map_or(Val::Tainted, |n| Val::Num(n, kind))
            }
            Kind::Str | Kind::Char => Val::Str(unescape(&t)),
            Kind::Template if !t.text.contains('{') => Val::Str(unescape(&t)),
            Kind::Template | Kind::Regex => self.mix(start, start + 1),
            Kind::Layout => self.give_up(start, pos, hi),
            Kind::Punct => match t.text {
                "(" => {
                    let Some(close) = close_of(&self.m.toks, start).filter(|c| *c <= hi) else {
                        return self.give_up(start, pos, hi);
                    };
                    let parts = split_commas(&self.m.toks, start + 1, close - 1, false);
                    *pos = close;
                    if let [(a, b)] = parts[..] {
                        let mut inner = a;
                        let v = self.expr(&mut inner, b, 0);
                        if inner >= b {
                            v
                        } else {
                            self.fallback(&[&v], a, b)
                        }
                    } else {
                        Val::Tainted
                    }
                }
                "[" | "{" => {
                    let Some(close) = close_of(&self.m.toks, start).filter(|c| *c <= hi) else {
                        return self.give_up(start, pos, hi);
                    };
                    *pos = close;
                    if close == start + 2 {
                        if t.text == "{" {
                            Val::EmptyMap
                        } else {
                            Val::Empty
                        }
                    } else {
                        Val::Tainted
                    }
                }
                _ => self.give_up(start, pos, hi),
            },
            Kind::Ident => self.name(t.text, start, pos, hi),
        }
    }

    fn name(&mut self, name: &'a str, start: usize, pos: &mut usize, hi: usize) -> Val {
        match name {
            "true" | "True" => return Val::Bool(true),
            "false" | "False" => return Val::Bool(false),
            "nil" | "null" | "None" | "undefined" => return Val::Nil,
            "NaN" => return Val::Num(f64::NAN, Num::Real),
            "if" | "match" | "lambda" | "function" | "async" | "unsafe" | "typeof" | "yield" => {
                return self.conditional(start, pos, hi);
            }
            "new" | "return" => return self.give_up(start, pos, hi),
            _ => {}
        }
        // Resolve `a::b::c` and the few namespaces whose functions are modelled.
        let mut last = name;
        let mut path = false;
        while self.m.text(*pos) == "::" && *pos + 1 < hi {
            if self.m.text(*pos + 1) == "<" {
                return self.give_up(start, pos, hi);
            }
            path = true;
            last = self.m.ident(*pos + 1).unwrap_or("");
            *pos += 2;
        }
        let namespace = matches!(name, "Math" | "Number" | "math" | "np" | "numpy");
        if namespace && self.m.text(*pos) == "." {
            path = true;
            last = self.m.ident(*pos + 1).unwrap_or("");
            *pos += 2;
        }
        if self.m.text(*pos) == "!"
            && self.m.lang == Lang::Rust
            && matches!(self.m.text(*pos + 1), "(" | "[" | "{")
        {
            let Some(close) = close_of(&self.m.toks, *pos + 1) else {
                return self.give_up(start, pos, hi);
            };
            let empty = last == "vec" && close == *pos + 3;
            *pos = close;
            return if empty {
                Val::Empty
            } else {
                self.mix(start, close)
            };
        }
        if self.m.lang == Lang::Go && name == "map" && self.m.text(*pos) == "[" {
            // `map[K]V{}` is an allocated, empty map; a filled literal is allocated as well.
            let open = block_open(self.m, *pos).filter(|o| *o < hi);
            let Some(close) = open.and_then(|o| close_of(&self.m.toks, o)) else {
                return self.give_up(start, pos, hi);
            };
            *pos = close;
            return if open == Some(close - 2) {
                Val::EmptyMap
            } else {
                Val::Free
            };
        }
        if self.m.text(*pos) == "(" {
            let open = *pos;
            let Some(close) = close_of(&self.m.toks, open).filter(|c| *c <= hi) else {
                return self.give_up(start, pos, hi);
            };
            if self.m.lang == Lang::Go && name == "make" && self.m.text(open + 1) == "map" {
                *pos = close;
                return Val::EmptyMap;
            }
            let args = self.args(open, close);
            *pos = close;
            return self.function(name, last, &args).unwrap_or_else(|| {
                if args.iter().any(|a| matches!(a, Val::Tainted)) {
                    Val::Tainted
                } else {
                    self.mix(start, close)
                }
            });
        }
        if path {
            return match (name, last) {
                ("f64" | "f32" | "math" | "np", "NAN" | "nan") => Val::Num(f64::NAN, Num::Real),
                // Qualified constants (`u32::MAX`, `f64::INFINITY`, `Math.PI`) are fixed values,
                // never unconstrained `Val::Free`!
                _ => Val::Tainted,
            };
        }
        if let Some(v) = self.env.get(name) {
            return v.clone();
        }
        self.m.consts.get(name).map_or(Val::Free, |c| match c {
            ConstVal::Int(n) => Val::Num(*n, Num::Int),
            ConstVal::Real(n) => Val::Num(*n, Num::Real),
            ConstVal::Opaque => Val::Tainted,
        })
    }

    /// Rust `if`/`match` in expression position. Other keyword expressions are opaque.
    fn conditional(&mut self, start: usize, pos: &mut usize, hi: usize) -> Val {
        if self.depth >= MAX_REC || self.m.text(start) != "if" || self.m.lang != Lang::Rust {
            return self.give_up(start, pos, hi);
        }
        let Some(chain) = if_chain(self.m, start) else {
            return self.give_up(start, pos, hi);
        };
        *pos = chain.end.min(hi);
        for (cond, body) in &chain.branches {
            let taken = match cond {
                None => Tri::True,
                Some(c) if (c.0..c.1).any(|k| self.m.text(k) == "let") => Tri::Unknown,
                Some(c) => truth(&self.nested().range(c.0, c.1), Lang::Rust),
            };
            match taken {
                Tri::True => {
                    let plain = !(body.0..body.1).any(|k| self.m.text(k) == ";");
                    return if plain {
                        self.nested().range(body.0, body.1)
                    } else {
                        Val::Tainted
                    };
                }
                Tri::False => {}
                _ => return Val::Tainted,
            }
        }
        Val::Tainted
    }

    fn function(&self, head: &str, name: &str, args: &[Val]) -> Option<Val> {
        let one = args.first();
        let number = |v: Option<&Val>| match v {
            Some(Val::Num(n, k)) => Some((*n, *k)),
            _ => None,
        };
        match name {
            "Some" | "Ok" | "Box" | "list" | "tuple" | "sorted" | "set" | "reversed" => {
                if args.is_empty() && matches!(name, "list" | "tuple" | "set") {
                    Some(Val::Empty)
                } else {
                    one.cloned()
                }
            }
            "dict" if args.is_empty() => Some(Val::EmptyMap),
            "String" | "str" | "string" => match one {
                Some(Val::Str(_)) => one.cloned(),
                None => Some(Val::Str(String::new())),
                _ => None,
            },
            "len" | "cap" => match one? {
                Val::Empty | Val::EmptyMap | Val::Nil => Some(Val::Num(0.0, Num::Int)),
                Val::Str(s) if self.m.lang == Lang::Python => {
                    Some(Val::Num(s.chars().count() as f64, Num::Int))
                }
                Val::Str(s) => Some(Val::Num(s.len() as f64, Num::Int)),
                _ => None,
            },
            "sum" => match (args.len(), one?) {
                (1, Val::Empty | Val::EmptyMap | Val::Nil) => Some(Val::Num(0.0, Num::Int)),
                (2, Val::Empty | Val::EmptyMap | Val::Nil) => args.get(1).cloned(),
                _ => None,
            },
            "bool" | "Boolean" => Some(from_tri(truth(one?, self.m.lang))),
            "max" | "min" if args.len() >= 2 => {
                let (mut best, mut kind) = number(one)?;
                for arg in &args[1..] {
                    let (b, kb) = number(Some(arg))?;
                    if kb == Num::Real {
                        kind = Num::Real;
                    }
                    best = match (name, self.m.lang) {
                        // `Math.max` propagates NaN; the Rust and Go forms are not NaN witnesses here.
                        (_, Lang::Web) if best.is_nan() || b.is_nan() => f64::NAN,
                        ("max", _) => best.max(b),
                        _ => best.min(b),
                    };
                }
                Some(Val::Num(best, kind))
            }
            "abs" => number(one).map(|(n, k)| Val::Num(n.abs(), k)),
            "isnan" | "isNaN" | "IsNaN" => number(one).map(|(n, _)| Val::Bool(n.is_nan())),
            "isfinite" | "isFinite" => number(one).map(|(n, _)| Val::Bool(n.is_finite())),
            "float" | "float64" => number(one).map(|(n, _)| Val::Num(n, Num::Real)),
            "float32" => Some(Val::Tainted),
            "int" | "int64" | "int32" | "uint" | "uint64" | "uint32" => {
                number(one).map(|(n, _)| Val::Num(n.trunc(), Num::Int))
            }
            "new" if head == "String" => Some(Val::Str(String::new())),
            "new" if matches!(head, "HashMap" | "BTreeMap") => Some(Val::EmptyMap),
            "new" if matches!(head, "Vec" | "HashSet" | "VecDeque") => Some(Val::Empty),
            _ => None,
        }
    }

    fn postfix(&mut self, mut v: Val, start: usize, pos: &mut usize, hi: usize) -> Val {
        while *pos < hi {
            match self.m.text(*pos) {
                "." | "?." => {
                    let Some(name) = self.m.toks.get(*pos + 1).filter(|_| *pos + 1 < hi) else {
                        return self.give_up(start, pos, hi);
                    };
                    let name = name.text;
                    let mut open = *pos + 2;
                    if self.m.text(open) == "::" {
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
                        v = self.method(&v, name, &args).unwrap_or_else(|| {
                            if matches!(v, Val::Tainted)
                                || args.iter().any(|a| matches!(a, Val::Tainted))
                            {
                                Val::Tainted
                            } else {
                                self.mix(start, close)
                            }
                        });
                    } else {
                        *pos += 2;
                        v = match (&v, name) {
                            (Val::Str(s), "length") => {
                                Val::Num(s.encode_utf16().count() as f64, Num::Int)
                            }
                            (Val::Empty | Val::EmptyMap, "length" | "size") => {
                                Val::Num(0.0, Num::Int)
                            }
                            (Val::Tainted, _) => Val::Tainted,
                            _ => self.mix(start, *pos),
                        };
                    }
                }
                "[" => {
                    let Some(close) = close_of(&self.m.toks, *pos).filter(|c| *c <= hi) else {
                        return self.give_up(start, pos, hi);
                    };
                    *pos = close;
                    v = if matches!(v, Val::Tainted) {
                        Val::Tainted
                    } else {
                        self.mix(start, close)
                    };
                }
                "(" => {
                    let Some(close) = close_of(&self.m.toks, *pos).filter(|c| *c <= hi) else {
                        return self.give_up(start, pos, hi);
                    };
                    *pos = close;
                    v = if matches!(v, Val::Tainted) {
                        Val::Tainted
                    } else {
                        self.mix(start, close)
                    };
                }
                "?" if self.m.lang == Lang::Rust => *pos += 1,
                "!" if self.m.lang == Lang::Web => *pos += 1,
                "as" if self.m.lang == Lang::Rust => {
                    let ty = self.m.ident(*pos + 1).unwrap_or("");
                    *pos += 2;
                    if let Val::Num(n, k) = v {
                        const EXACT_MAX: f64 = (1u64 << 53) as f64;
                        v = if k == Num::Real {
                            match ty {
                                "f64" => Val::Num(n, Num::Real),
                                "f32" => Val::Tainted,
                                "u8" => Val::Num(
                                    if n.is_nan() {
                                        0.0
                                    } else {
                                        n.clamp(0.0, u8::MAX as f64).trunc()
                                    },
                                    Num::Uint,
                                ),
                                "u16" => Val::Num(
                                    if n.is_nan() {
                                        0.0
                                    } else {
                                        n.clamp(0.0, u16::MAX as f64).trunc()
                                    },
                                    Num::Uint,
                                ),
                                "u32" => Val::Num(
                                    if n.is_nan() {
                                        0.0
                                    } else {
                                        n.clamp(0.0, u32::MAX as f64).trunc()
                                    },
                                    Num::Uint,
                                ),
                                "u64" | "u128" | "usize" => {
                                    if n.is_nan() || n <= 0.0 {
                                        Val::Num(0.0, Num::Uint)
                                    } else if n <= EXACT_MAX {
                                        Val::Num(n.trunc(), Num::Uint)
                                    } else {
                                        Val::Tainted
                                    }
                                }
                                "i8" => Val::Num(
                                    if n.is_nan() {
                                        0.0
                                    } else {
                                        n.clamp(i8::MIN as f64, i8::MAX as f64).trunc()
                                    },
                                    Num::Int,
                                ),
                                "i16" => Val::Num(
                                    if n.is_nan() {
                                        0.0
                                    } else {
                                        n.clamp(i16::MIN as f64, i16::MAX as f64).trunc()
                                    },
                                    Num::Int,
                                ),
                                "i32" => Val::Num(
                                    if n.is_nan() {
                                        0.0
                                    } else {
                                        n.clamp(i32::MIN as f64, i32::MAX as f64).trunc()
                                    },
                                    Num::Int,
                                ),
                                "i64" | "i128" | "isize" => {
                                    if n.is_nan() {
                                        Val::Num(0.0, Num::Int)
                                    } else if n.abs() <= EXACT_MAX {
                                        Val::Num(n.trunc(), Num::Int)
                                    } else {
                                        Val::Tainted
                                    }
                                }
                                _ => Val::Tainted,
                            }
                        } else if ty == "f64" {
                            Val::Num(n, Num::Real)
                        } else if ty == "f32" || !n.is_finite() || n.abs() > EXACT_MAX {
                            Val::Tainted
                        } else {
                            let iv = n.trunc() as i128;
                            match ty {
                                "u8" => Val::Num((iv as u8) as f64, Num::Uint),
                                "u16" => Val::Num((iv as u16) as f64, Num::Uint),
                                "u32" => Val::Num((iv as u32) as f64, Num::Uint),
                                "u64" | "u128" | "usize" => {
                                    if iv < 0 {
                                        Val::Tainted
                                    } else {
                                        Val::Num(iv as f64, Num::Uint)
                                    }
                                }
                                "i8" => Val::Num((iv as i8) as f64, Num::Int),
                                "i16" => Val::Num((iv as i16) as f64, Num::Int),
                                "i32" => Val::Num((iv as i32) as f64, Num::Int),
                                "i64" | "i128" | "isize" => Val::Num(iv as f64, Num::Int),
                                _ => Val::Tainted,
                            }
                        };
                    }
                }
                "as" if self.m.lang == Lang::Web => {
                    *pos += 2;
                }
                _ => break,
            }
        }
        v
    }

    fn method(&self, v: &Val, name: &str, args: &[Val]) -> Option<Val> {
        let size = if matches!(self.m.lang, Lang::Rust) {
            Num::Uint
        } else {
            Num::Int
        };
        match name {
            "as_ref" | "into" if matches!(v, Val::Str(_)) => return None,
            "clone" | "to_owned" | "copied" | "cloned" | "as_ref" | "as_deref" | "as_mut"
            | "into" | "unwrap" | "expect" | "iter" | "into_iter" | "to_vec" | "as_slice"
            | "collect" | "borrow" | "as_str" | "to_string" | "copy" | "toString"
                if !matches!(v, Val::Nil | Val::Free | Val::Tainted) =>
            {
                return Some(v.clone());
            }
            "is_some" => {
                return match v {
                    Val::Free | Val::Tainted => None,
                    other => Some(Val::Bool(*other != Val::Nil)),
                };
            }
            "is_none" => {
                return match v {
                    Val::Free | Val::Tainted => None,
                    other => Some(Val::Bool(*other == Val::Nil)),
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
            Val::Num(n, k) => number_method(*n, *k, name, args),
            Val::Str(s) => string_method(s, name, args, size, self.m.lang),
            Val::Empty | Val::EmptyMap => match name {
                "len" | "count" | "sum" => Some(Val::Num(0.0, size)),
                "is_empty" => Some(Val::Bool(true)),
                "first" | "last" | "max" | "min" | "next" | "get" | "pop" => Some(Val::Nil),
                "map" | "filter" | "filter_map" | "rev" | "skip" | "take" | "keys" | "values"
                | "items" | "enumerate" | "slice" | "flat_map" => Some(Val::Empty),
                _ => None,
            },
            _ => None,
        }
    }
}

fn number_method(n: f64, k: Num, name: &str, args: &[Val]) -> Option<Val> {
    let arg = |i: usize| match args.get(i) {
        Some(Val::Num(a, _)) => Some(*a),
        _ => None,
    };
    let checked = |v: f64| {
        if v < 0.0 && k == Num::Uint {
            Val::Nil
        } else {
            Val::Num(v, k)
        }
    };
    Some(match name {
        "is_nan" => Val::Bool(n.is_nan()),
        "is_finite" => Val::Bool(n.is_finite()),
        "is_infinite" => Val::Bool(n.is_infinite()),
        "is_normal" => Val::Bool(n.is_normal()),
        "is_positive" => Val::Bool(n > 0.0),
        "is_sign_positive" => Val::Bool(n.is_sign_positive()),
        // IEEE-754: `f64::max`/`min` drop a NaN operand, `clamp` keeps it.
        "max" => Val::Num(n.max(arg(0)?), k),
        "min" => Val::Num(n.min(arg(0)?), k),
        "clamp" if n.is_nan() => Val::Num(n, k),
        "clamp" => Val::Num(n.max(arg(0)?).min(arg(1)?), k),
        "abs" => Val::Num(n.abs(), k),
        "sqrt" | "floor" | "ceil" | "round" | "trunc" | "powi" | "powf" | "exp" | "ln"
            if n.is_nan() =>
        {
            Val::Num(n, k)
        }
        "saturating_sub" if k == Num::Uint => Val::Num((n - arg(0)?).max(0.0), k),
        "saturating_add" => Val::Num(n + arg(0)?, k),
        "checked_sub" => checked(n - arg(0)?),
        "checked_div" | "checked_rem" if arg(0)? == 0.0 => Val::Nil,
        "partial_cmp" if n.is_nan() || arg(0)?.is_nan() => Val::Nil,
        _ => return None,
    })
}

fn string_method(s: &str, name: &str, args: &[Val], size: Num, lang: Lang) -> Option<Val> {
    let text = match args.first() {
        Some(Val::Str(t)) => Some(t.as_str()),
        _ => None,
    };
    let index = |found: Option<usize>| match found {
        Some(i) => Val::Num(i as f64, size),
        None if matches!(lang, Lang::Rust) => Val::Nil,
        None => Val::Num(-1.0, Num::Int),
    };
    Some(match name {
        "len" => Val::Num(s.len() as f64, size),
        "is_empty" => Val::Bool(s.is_empty()),
        "is_ascii" | "isascii" => Val::Bool(s.is_ascii()),
        "is_char_boundary" => match args.first()? {
            Val::Num(n, _) if *n >= 0.0 => Val::Bool(s.is_char_boundary(*n as usize)),
            _ => return None,
        },
        "floor_char_boundary" => match args.first()? {
            Val::Num(n, _) if *n >= 0.0 => {
                let mut i = (*n as usize).min(s.len());
                while !s.is_char_boundary(i) {
                    i -= 1;
                }
                Val::Num(i as f64, size)
            }
            _ => return None,
        },
        "starts_with" | "startswith" | "startsWith" => Val::Bool(s.starts_with(text?)),
        "ends_with" | "endswith" | "endsWith" => Val::Bool(s.ends_with(text?)),
        "contains" | "includes" => Val::Bool(s.contains(text?)),
        "find" | "indexOf" => index(s.find(text?)),
        "rfind" | "lastIndexOf" => index(s.rfind(text?)),
        "trim" | "strip" if args.is_empty() => Val::Str(s.trim().to_string()),
        "trim_start_matches" => Val::Str(s.trim_start_matches(text?).to_string()),
        "trim_end_matches" => Val::Str(s.trim_end_matches(text?).to_string()),
        "to_lowercase" | "lower" | "toLowerCase" => Val::Str(s.to_lowercase()),
        "to_uppercase" | "upper" | "toUpperCase" => Val::Str(s.to_uppercase()),
        _ => return None,
    })
}

type Range = (usize, usize);

/// `if c {..} else if d {..} else {..}` flattened; the final `else` has no condition.
pub struct Chain {
    pub branches: Vec<(Option<Range>, Range)>,
    pub end: usize,
}

fn block_open(m: &Module<'_>, from: usize) -> Option<usize> {
    let mut i = from;
    while i < m.toks.len() {
        match m.text(i) {
            "{" if m.lang != Lang::Python || m.toks[i].kind == Kind::Layout => return Some(i),
            "(" | "[" | "{" => i = close_of(&m.toks, i)?,
            "}" | ")" | "]" => return None,
            ";" if m.lang != Lang::Go => return None,
            _ => i += 1,
        }
    }
    None
}

fn statement_end(m: &Module<'_>, from: usize, hi: usize) -> usize {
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

pub fn if_chain(m: &Module<'_>, at: usize) -> Option<Chain> {
    let mut branches = Vec::new();
    let mut i = at;
    loop {
        let (cond, body, end) = if m.lang == Lang::Web {
            let close = close_of(&m.toks, i + 1).filter(|_| m.text(i + 1) == "(")?;
            let (body, end) = web_body(m, close)?;
            ((i + 2, close - 1), body, end)
        } else {
            let open = block_open(m, i + 1)?;
            let close = close_of(&m.toks, open)?;
            let cond_end = if m.lang == Lang::Python {
                open - 1
            } else {
                open
            };
            ((i + 1, cond_end), (open + 1, close - 1), close)
        };
        branches.push((Some(cond), body));
        match m.text(end) {
            "elif" => i = end,
            "else" if m.text(end + 1) == "if" => i = end + 1,
            "else" => {
                let (body, end) = if m.lang == Lang::Web {
                    web_body(m, end + 1)?
                } else {
                    let open = block_open(m, end + 1)?;
                    let close = close_of(&m.toks, open)?;
                    ((open + 1, close - 1), close)
                };
                branches.push((None, body));
                return Some(Chain { branches, end });
            }
            _ => return Some(Chain { branches, end }),
        }
    }
}

/// A braced block or a single unbraced statement.
fn web_body(m: &Module<'_>, at: usize) -> Option<(Range, usize)> {
    if m.text(at) == "{" {
        let close = close_of(&m.toks, at)?;
        Some(((at + 1, close - 1), close))
    } else {
        let end = statement_end(m, at, m.toks.len());
        let next = if m.text(end) == ";" && m.text(end + 1) == "else" {
            end + 1
        } else {
            end
        };
        Some(((at, end), next))
    }
}

struct Arm {
    /// Pattern, or a condition when the switch has no scrutinee.
    head: Range,
    guard: Option<Range>,
    body: Range,
}

fn match_arms(m: &Module<'_>, lo: usize, hi: usize) -> Vec<Arm> {
    let mut arms = Vec::new();
    let mut i = lo;
    while i < hi {
        let start = i;
        let mut guard_at = None;
        while i < hi && m.text(i) != "=>" {
            if m.text(i) == "if" {
                guard_at = Some(i);
            }
            i = match m.text(i) {
                "(" | "[" | "{" => close_of(&m.toks, i).unwrap_or(hi),
                _ => i + 1,
            };
        }
        if i >= hi {
            break;
        }
        let arrow = i;
        i += 1;
        let body = if m.text(i) == "{" {
            let close = close_of(&m.toks, i).unwrap_or(hi);
            let body = (i + 1, close.saturating_sub(1));
            i = close;
            body
        } else {
            let body_start = i;
            while i < hi && m.text(i) != "," {
                i = match m.text(i) {
                    "(" | "[" | "{" => close_of(&m.toks, i).unwrap_or(hi),
                    _ => i + 1,
                };
            }
            (body_start, i)
        };
        if m.text(i) == "," {
            i += 1;
        }
        arms.push(Arm {
            head: (start, guard_at.unwrap_or(arrow)),
            guard: guard_at.map(|g| (g + 1, arrow)),
            body,
        });
    }
    arms
}

/// `case a, b:` clauses. `default` keeps an empty head.
fn switch_arms(m: &Module<'_>, lo: usize, hi: usize) -> Vec<Arm> {
    let mut starts = Vec::new();
    let mut i = lo;
    while i < hi {
        match m.text(i) {
            "case" | "default" => {
                starts.push(i);
                i += 1;
            }
            "(" | "[" | "{" => i = close_of(&m.toks, i).unwrap_or(hi),
            _ => i += 1,
        }
    }
    let mut arms = Vec::new();
    for (n, &s) in starts.iter().enumerate() {
        let end = starts.get(n + 1).copied().unwrap_or(hi);
        let mut colon = s + 1;
        while colon < end && m.text(colon) != ":" {
            colon = match m.text(colon) {
                "(" | "[" | "{" => close_of(&m.toks, colon).unwrap_or(end),
                _ => colon + 1,
            };
        }
        arms.push(Arm {
            head: (s + 1, colon),
            guard: None,
            body: ((colon + 1).min(end), end),
        });
    }
    arms
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    Arrived,
    Passed,
    Blocked(usize),
}

pub struct Replay<'m, 'a> {
    m: &'m Module<'a>,
    site: usize,
    env: Env<'a>,
    tainted: bool,
    existential: bool,
    depth: usize,
    in_loop: bool,
    scopes: Vec<HashMap<&'a str, Option<Val>>>,
    free_assumptions: HashSet<&'a str>,
    f32_vars: HashSet<&'a str>,
}

const EXITS: &[&str] = &[
    "return",
    "throw",
    "raise",
    "continue",
    "break",
    "panic",
    "bail",
    "unreachable",
    "todo",
    "exit",
    "Exit",
    "Fatal",
    "Fatalf",
    "abort",
    "goto",
];

/// Collect all variables typed or inferred as `f32`/`float32` (in function params or body
/// declarations) without over-tainting return types (`-> f32`) or RHS casts (`denom as f32`).
fn collect_f32_vars<'a>(m: &Module<'a>, body: Range) -> HashSet<&'a str> {
    let mut out = HashSet::new();
    let push_binding_idents = |lo: usize, hi: usize, out: &mut HashSet<&'a str>| {
        for j in lo..hi {
            if let Some(name) = m.ident(j)
                && !is_keyword(name)
                && !matches!(
                    name,
                    "f32" | "float32" | "mut" | "ref" | "let" | "var" | "const"
                )
                && name.starts_with(|c: char| c.is_lowercase() || c == '_')
                && name != "_"
            {
                out.insert(name);
            }
        }
    };
    // 1. Function parameters: check `f.params` directly AND Go shared-type params `func F(x, y float32)`.
    if let Some(f) = m.funcs.iter().find(|f| f.body == body) {
        for p in &f.params {
            if p.ty.contains("f32") || p.ty.contains("float32") {
                out.insert(p.name);
            }
        }
        if m.lang == Lang::Go
            && let Some(open_p) = (f.sig..body.0).find(|&k| m.text(k) == "(")
            && let Some(close_p) = close_of(&m.toks, open_p)
        {
            for (a, b) in split_commas(&m.toks, open_p + 1, close_p - 1, false) {
                if (a..b).any(|k| m.text(k) == "float32") {
                    push_binding_idents(a, b, &mut out);
                }
            }
            // In Go `func F(x, y float32)`, `split_commas` separates `x` and `y float32`:
            // propagate `float32` backwards across untyped comma-separated sibling params!
            let parts = split_commas(&m.toks, open_p + 1, close_p - 1, false);
            for idx in (0..parts.len()).rev() {
                let (a, b) = parts[idx];
                if (a..b).any(|k| m.text(k) == "float32") {
                    let mut back = idx;
                    while back > 0 {
                        back -= 1;
                        let (pa, pb) = parts[back];
                        if pb - pa == 1 && m.ident(pa).is_some() {
                            push_binding_idents(pa, pb, &mut out);
                        } else {
                            break;
                        }
                    }
                }
            }
        }
    }
    // 2. Body declarations: scan statement by statement (`;` / `{` / `}`), separating LHS vs RHS so
    // `let y = denom as f32;` taints ONLY `y` (never `denom`), and `let Some(mut x): Option<f32> = ...`
    // or `var x, y float32` taints ONLY LHS bindings!
    let hi = body.1.min(m.toks.len());
    let mut i = body.0;
    while i < hi {
        let mut end = i;
        let mut depth = 0i32;
        while end < hi {
            match m.text(end) {
                "(" | "[" => depth += 1,
                ")" | "]" => depth = (depth - 1).max(0),
                "{" | "}" if depth == 0 => break,
                ";" if depth == 0 => break,
                _ => {}
            }
            end += 1;
        }
        if end > i {
            let mut eq = i;
            let mut d = 0i32;
            while eq < end {
                match m.text(eq) {
                    "(" | "[" | "{" => d += 1,
                    ")" | "]" | "}" => d = (d - 1).max(0),
                    "=" | ":=" if d == 0 => break,
                    _ => {}
                }
                eq += 1;
            }
            let lhs_lo = i;
            let lhs_hi = eq.min(end);
            let is_decl = matches!(m.text(lhs_lo), "let" | "var" | "const")
                || (eq < end && m.text(eq) == ":=");
            if is_decl {
                let lhs_has_f32 = (lhs_lo..lhs_hi).any(|k| matches!(m.text(k), "f32" | "float32"));
                let rhs_has_f32 = eq < end
                    && (eq + 1..end).any(|k| {
                        let t = &m.toks[k];
                        (t.kind == Kind::Num && {
                            let c = t.text.replace('_', "");
                            !(c.starts_with("0x") || c.starts_with("0X")) && c.ends_with("f32")
                        }) || (t.text == "as" && m.text(k + 1) == "f32")
                            || (t.text == "float32" && m.text(k + 1) == "(")
                    });
                if lhs_has_f32 || rhs_has_f32 {
                    let colon = {
                        let mut cd = 0i32;
                        (lhs_lo..lhs_hi).find(|&k| {
                            match m.text(k) {
                                "(" | "[" | "{" | "<" => cd += 1,
                                ")" | "]" | "}" | ">" => cd = (cd - 1).max(0),
                                ":" if cd == 0 => return true,
                                _ => {}
                            }
                            false
                        })
                    };
                    let bind_hi = colon.unwrap_or(lhs_hi);
                    push_binding_idents(lhs_lo, bind_hi, &mut out);
                }
            }
        }
        i = end + 1;
    }
    out
}

/// Replay `env` from the start of a function body to `site`.
pub fn replay<'a>(m: &Module<'a>, body: Range, site: usize, env: Env<'a>) -> Arrival<'a> {
    let f32_vars = collect_f32_vars(m, body);
    let mut r = Replay {
        m,
        site,
        env,
        tainted: false,
        existential: false,
        depth: 0,
        in_loop: false,
        scopes: Vec::new(),
        free_assumptions: HashSet::new(),
        f32_vars,
    };
    let step = r.walk(body.0, body.1);
    let reach = match step {
        Step::Arrived if r.tainted => Reach::Unknown,
        Step::Arrived => Reach::Yes,
        Step::Blocked(line) if !r.tainted && !r.existential => Reach::No(line),
        _ => Reach::Unknown,
    };
    Arrival {
        reach,
        env: r.env,
        existential: r.existential,
    }
}

impl<'a> Replay<'_, 'a> {
    fn has(&self, r: Range) -> bool {
        r.0 <= self.site && self.site < r.1
    }

    fn line(&self, i: usize) -> usize {
        self.m.toks.get(i).map_or(0, |t| t.line)
    }

    fn eval(&self, r: Range) -> Val {
        Eval::new(self.m, &self.env).range(r.0, r.1)
    }

    fn set(&mut self, name: &'a str, v: Val) {
        let v = if self.f32_vars.contains(name) && !matches!(v, Val::Num(n, _) if n.is_nan()) {
            Val::Tainted
        } else {
            v
        };
        if v == Val::Free {
            self.env.remove(name);
        } else {
            self.env.insert(name, v);
        }
    }

    /// Block-scoped declaration: remember any outer binding so exiting the block restores it.
    fn declare(&mut self, name: &'a str, v: Val) {
        if let Some(frame) = self.scopes.last_mut() {
            frame
                .entry(name)
                .or_insert_with(|| self.env.get(name).cloned());
        }
        self.set(name, v);
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        if let Some(frame) = self.scopes.pop() {
            for (name, old) in frame {
                match old {
                    Some(v) => {
                        self.env.insert(name, v);
                    }
                    None => {
                        self.env.remove(name);
                    }
                }
            }
        }
    }

    fn walk_scoped(&mut self, lo: usize, hi: usize) -> Step {
        self.push_scope();
        let step = self.walk(lo, hi);
        if step != Step::Arrived {
            self.pop_scope();
        }
        step
    }

    fn is_exit_ident(t: &str) -> bool {
        EXITS.contains(&t)
            || matches!(
                t,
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

    /// Track free variables constrained by skipped/required `Tri::Free` guards.
    /// Re-constraining the same free variable across guards may be unsatisfiable, so taint it.
    fn record_free_guard(&mut self, c: Range) {
        self.record_free_guard_many(&[c]);
    }

    /// Deduplicate all free variable names across a single guard/switch/assertion before checking
    /// against prior `free_assumptions`, avoiding false self-taint across arms or operands.
    fn record_free_guard_many(&mut self, ranges: &[Range]) {
        let mut names = Vec::new();
        for &c in ranges {
            for i in c.0..c.1.min(self.m.toks.len()) {
                let Some(name) = self.m.ident(i) else {
                    continue;
                };
                if matches!(self.m.text(i.wrapping_sub(1)), "." | "?.")
                    || self.env.contains_key(name)
                    || is_keyword(name)
                    || matches!(
                        name,
                        "true" | "false" | "True" | "False" | "None" | "nil" | "null" | "undefined"
                    )
                {
                    continue;
                }
                if !names.contains(&name) {
                    names.push(name);
                }
            }
        }
        if names.iter().any(|n| self.free_assumptions.contains(n)) {
            self.tainted = true;
        }
        for n in names {
            self.free_assumptions.insert(n);
        }
    }

    /// Truth of a condition, binding `if let` patterns and Go init statements on the way.
    fn condition(&mut self, r: Range) -> Tri {
        let mut lo = r.0;
        if self.m.lang == Lang::Go {
            let semi = statement_end(self.m, lo, r.1);
            if semi < r.1 {
                self.effect((lo, semi));
                lo = semi + 1;
            }
        }
        if !(self.m.lang == Lang::Rust && (lo..r.1).any(|i| self.m.text(i) == "let")) {
            return truth(&self.eval((lo, r.1)), self.m.lang);
        }
        let mut result = Tri::True;
        let mut start = lo;
        let mut i = lo;
        while i <= r.1 {
            if i == r.1 || self.m.text(i) == "&&" {
                let t = if self.m.text(start) == "let" {
                    let eq = (start..i).find(|&k| self.m.text(k) == "=").unwrap_or(i);
                    let v = self.eval((eq + 1, i));
                    self.pattern((start + 1, eq), &v)
                } else {
                    truth(&self.eval((start, i)), self.m.lang)
                };
                result = match (result, t) {
                    (Tri::False, _) | (_, Tri::False) => Tri::False,
                    (Tri::Unknown, _) | (_, Tri::Unknown) => Tri::Unknown,
                    (Tri::Free, _) | (_, Tri::Free) => Tri::Free,
                    _ => Tri::True,
                };
                start = i + 1;
                i += 1;
                continue;
            }
            i = match self.m.text(i) {
                "(" | "[" | "{" => close_of(&self.m.toks, i).unwrap_or(r.1).min(r.1),
                _ => i + 1,
            };
        }
        result
    }

    fn free_idents_in(&self, sub: Range) -> Vec<&'a str> {
        (sub.0..sub.1.min(self.m.toks.len()))
            .filter_map(|i| {
                let n = self.m.ident(i)?;
                if matches!(self.m.text(i.wrapping_sub(1)), "." | "?.")
                    || self.env.contains_key(n)
                    || self.m.consts.contains_key(n)
                    || is_keyword(n)
                {
                    return None;
                }
                Some(n)
            })
            .collect()
    }

    /// Detect comparisons or correlated compound clauses with overlapping free variables
    /// (e.g. `tag != tag`, `tag == 0 || tag != 0`, `assert!(tag == 0 && tag != 0)`) that may be
    /// unsatisfiable under the required truth value `want`. Depth-capped at `MAX_REC` against DoS.
    fn has_overlapping_free_cmp(&self, r: Range, want: bool) -> bool {
        self.has_overlapping_free_cmp_rec(r, want, 0)
    }

    fn has_overlapping_free_cmp_rec(&self, mut r: Range, want: bool, rec: usize) -> bool {
        if rec >= MAX_REC {
            return true;
        }
        while r.1 >= r.0 + 2 && self.m.text(r.0) == "(" && close_of(&self.m.toks, r.0) == Some(r.1)
        {
            r = (r.0 + 1, r.1 - 1);
        }
        if r.0 >= r.1 {
            return false;
        }
        // Scan low-precedence logical operators BEFORE stripping leading `!`/`not` so
        // `!flag() || tag == tag` parses as `(!flag()) || (tag == tag)`, NOT `!(flag() || tag == tag)`!
        let mut depth = 0i32;
        for k in r.0..r.1 {
            match self.m.text(k) {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth -= 1,
                "||" | "or" if depth == 0 => {
                    let (lhs, rhs) = ((r.0, k), (k + 1, r.1));
                    if !want {
                        let fa = self.free_idents_in(lhs);
                        let fb = self.free_idents_in(rhs);
                        if fa.iter().any(|n| fb.contains(n)) {
                            return true;
                        }
                    }
                    return self.has_overlapping_free_cmp_rec(lhs, want, rec + 1)
                        || self.has_overlapping_free_cmp_rec(rhs, want, rec + 1);
                }
                _ => {}
            }
        }
        depth = 0;
        for k in r.0..r.1 {
            match self.m.text(k) {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth -= 1,
                "&&" | "and" if depth == 0 => {
                    let (lhs, rhs) = ((r.0, k), (k + 1, r.1));
                    if want {
                        let fa = self.free_idents_in(lhs);
                        let fb = self.free_idents_in(rhs);
                        if fa.iter().any(|n| fb.contains(n)) {
                            return true;
                        }
                    }
                    return self.has_overlapping_free_cmp_rec(lhs, want, rec + 1)
                        || self.has_overlapping_free_cmp_rec(rhs, want, rec + 1);
                }
                _ => {}
            }
        }
        if matches!(self.m.text(r.0), "!" | "not") {
            return self.has_overlapping_free_cmp_rec((r.0 + 1, r.1), !want, rec + 1);
        }
        depth = 0;
        let cmp_pos = (r.0..r.1).find(|&k| {
            match self.m.text(k) {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth -= 1,
                _ => {}
            }
            depth == 0
                && matches!(
                    self.m.text(k),
                    "!=" | "!==" | "==" | "===" | "<" | ">" | "<=" | ">="
                )
        });
        let Some(op_i) = cmp_pos else {
            return false;
        };
        let a = (r.0, op_i);
        let b = (op_i + 1, r.1);
        let identical = (a.0..a.1)
            .map(|i| self.m.text(i))
            .eq((b.0..b.1).map(|i| self.m.text(i)));
        let is_eq = matches!(self.m.text(op_i), "==" | "===");
        if identical && is_eq && want {
            return false;
        }
        let fa = self.free_idents_in(a);
        let fb = self.free_idents_in(b);
        fa.iter().any(|n| fb.contains(n))
    }

    fn require(&mut self, r: Range, want: bool) -> Option<Step> {
        let t = self.condition(r);
        match (if want { t } else { not(t) }, r) {
            (Tri::False, r) => Some(Step::Blocked(self.line(r.0))),
            (Tri::Unknown, _) => {
                self.tainted = true;
                None
            }
            (Tri::Free, r) => {
                if self.has_overlapping_free_cmp(r, want) {
                    self.tainted = true;
                }
                self.record_free_guard(r);
                None
            }
            _ => None,
        }
    }

    fn pattern(&mut self, r: Range, v: &Val) -> Tri {
        if self.depth >= MAX_REC {
            self.tainted = true;
            return Tri::Unknown;
        }
        self.depth += 1;
        let out = self.pattern_inner(r, v);
        self.depth -= 1;
        out
    }

    fn pattern_inner(&mut self, r: Range, v: &Val) -> Tri {
        let (mut lo, hi) = r;
        while lo < hi && matches!(self.m.text(lo), "&" | "ref" | "mut" | "|") {
            lo += 1;
        }
        if lo >= hi {
            return Tri::True;
        }
        let known = !matches!(v, Val::Free | Val::Tainted);
        let vague = match v {
            Val::Free => Tri::Free,
            _ => Tri::Unknown,
        };
        let verdict = |b: bool| if b { Tri::True } else { Tri::False };
        let mut bars = Vec::new();
        {
            let mut depth = 0i32;
            for i in lo..hi {
                match self.m.text(i) {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    "|" if depth == 0 => bars.push(i),
                    _ => {}
                }
            }
        }
        if !bars.is_empty() {
            let mut best = Tri::False;
            let mut from = lo;
            for end in bars.into_iter().chain([hi]) {
                match self.pattern((from, end), v) {
                    Tri::True => return Tri::True,
                    Tri::False => {}
                    other => best = other,
                }
                from = end + 1;
            }
            return best;
        }
        let head = self.m.text(lo);
        match head {
            "_" if hi - lo == 1 => return Tri::True,
            "None" | "nil" => {
                return if known {
                    verdict(*v == Val::Nil)
                } else {
                    vague
                };
            }
            "Some" | "Ok"
                if self.m.text(lo + 1) == "("
                    && close_of(&self.m.toks, lo + 1) == Some(hi)
                    && lo + 2 < hi =>
            {
                if *v == Val::Nil {
                    return Tri::False;
                }
                let inner = self.pattern((lo + 2, hi - 1), v);
                // The payload matches, but whether the wrapper is present is still open.
                return if known || inner == Tri::False {
                    inner
                } else {
                    vague
                };
            }
            _ => {}
        }
        let range = {
            let mut depth = 0i32;
            let mut found = None;
            for i in lo..hi {
                match self.m.text(i) {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    ".." | "..=" if depth == 0 => {
                        found = Some(i);
                        break;
                    }
                    _ => {}
                }
            }
            found
        };
        if let Some(range) = range {
            let has_from = lo < range;
            let has_to = range + 1 < hi;
            let from = if has_from {
                self.eval((lo, range))
            } else {
                Val::Free
            };
            let to = if has_to {
                self.eval((range + 1, hi))
            } else {
                Val::Free
            };
            if let Val::Num(n, _) = v {
                if n.is_nan() {
                    return Tri::False;
                }
                let above = if has_from {
                    match from {
                        Val::Num(a, _) if !a.is_nan() => *n >= a,
                        Val::Num(..) => return Tri::False,
                        _ => return vague,
                    }
                } else {
                    true
                };
                let inclusive = self.m.text(range) == "..=";
                let below = if has_to {
                    match to {
                        Val::Num(b, _) if !b.is_nan() => {
                            if inclusive {
                                *n <= b
                            } else {
                                *n < b
                            }
                        }
                        Val::Num(..) => return Tri::False,
                        _ => return vague,
                    }
                } else {
                    true
                };
                return verdict(above && below);
            }
            return vague;
        }
        if hi - lo == 1
            && let Some(name) = self.m.ident(lo)
            && name.starts_with(|c: char| c.is_lowercase() || c == '_')
            && !matches!(name, "true" | "false")
        {
            self.declare(name, v.clone());
            return Tri::True;
        }
        let literal = self.eval((lo, hi));
        if known && !matches!(literal, Val::Free | Val::Tainted) {
            return verdict(
                literal == *v
                    || matches!((&literal, v), (Val::Num(a, _), Val::Num(b, _)) if a == b),
            );
        }
        for i in lo..hi {
            if let Some(name) = self.m.ident(i)
                && name.starts_with(|c: char| c.is_lowercase())
            {
                let bound = if *v == Val::Free {
                    Val::Free
                } else {
                    Val::Tainted
                };
                self.declare(name, bound);
            }
        }
        vague
    }

    fn exits(&self, r: Range) -> bool {
        let mut i = r.0;
        while i < r.1 {
            let txt = self.m.text(i);
            let prev_dot = matches!(self.m.text(i.wrapping_sub(1)), "." | "?.");
            // Strictly language-gated nested function/class skips so normal identifiers like
            // `class` in Rust or `mod` in Go never swallow outer `if`/`return` blocks!
            let is_nested_fn = !prev_dot
                && match self.m.lang {
                    Lang::Rust => txt == "fn" && self.m.ident(i + 1).is_some(),
                    Lang::Python => matches!(txt, "def" | "class"),
                    Lang::Web => matches!(txt, "function" | "class"),
                    Lang::Go => txt == "func",
                };
            if is_nested_fn
                && let Some(open) = block_open(self.m, i + 1)
                && open < r.1
                && let Some(close) = close_of(&self.m.toks, open)
                && close <= r.1
            {
                i = close;
                continue;
            }
            if self.m.lang == Lang::Web
                && txt == "=>"
                && self.m.text(i + 1) == "{"
                && let Some(close) = close_of(&self.m.toks, i + 1)
                && close <= r.1
            {
                i = close;
                continue;
            }
            if self.m.ident(i).is_some_and(Self::is_exit_ident) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Names written anywhere in a range lose their concrete value.
    fn taint_writes(&mut self, r: Range) {
        for i in r.0..r.1 {
            if let Some(name) = self.m.ident(i)
                && self.env.contains_key(name)
                && !matches!(self.m.text(i.wrapping_sub(1)), "." | "?.")
                && self.writes(i)
            {
                self.env.insert(name, Val::Tainted);
            }
        }
    }

    fn writes(&self, i: usize) -> bool {
        match self.m.text(i + 1) {
            "=" | ":=" | "+=" | "-=" | "*=" | "/=" | "%=" | "|=" | "&=" | "^=" | "<<=" | ">>="
            | ">>>=" | "&&=" | "||=" | "??=" | "**=" | "//=" | "&^=" | "++" | "--" => true,
            "." => matches!(
                self.m.text(i + 2),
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
            ),
            "[" => close_of(&self.m.toks, i + 1).is_some_and(|c| self.m.text(c) == "="),
            _ => {
                // Multi-target / destructuring assignment LHS: `d, _ = 1, 0`, `(d, (x, y)) = ...`,
                // `d, s[0] = 1, 2`, `d, obj.x = 1, 2`
                let mut k = i + 1;
                let lim = (i + 24).min(self.m.toks.len());
                while k < lim {
                    let t = self.m.text(k);
                    if matches!(t, "=" | ":=") {
                        return true;
                    }
                    if matches!(
                        t,
                        "," | "(" | ")" | "[" | "]" | "{" | "}" | "." | "_" | "*" | "&" | ":"
                    ) || self.m.ident(k).is_some()
                        || self.m.toks[k].kind == Kind::Num
                    {
                        k += 1;
                    } else {
                        break;
                    }
                }
                false
            }
        }
    }

    fn walk(&mut self, lo: usize, hi: usize) -> Step {
        if self.depth >= MAX_REC {
            self.tainted = true;
            return Step::Arrived;
        }
        self.depth += 1;
        let step = self.walk_inner(lo, hi);
        self.depth -= 1;
        step
    }

    fn walk_inner(&mut self, lo: usize, hi: usize) -> Step {
        let mut i = lo;
        while i < hi {
            if i == self.site {
                return Step::Arrived;
            }
            let head = self.m.text(i);
            match head {
                ";" | "," | "}" => {
                    i += 1;
                    continue;
                }
                "if" => {
                    if let Some(chain) = if_chain(self.m, i) {
                        match self.chain(&chain, 0) {
                            Step::Passed => {}
                            done => return done,
                        }
                        i = chain.end;
                        continue;
                    }
                }
                "match" | "switch" if self.m.lang != Lang::Python => {
                    if let Some((step, end)) = self.switch(i) {
                        if step != Step::Passed {
                            return step;
                        }
                        i = end;
                        continue;
                    }
                }
                "for" | "while" | "loop" => {
                    if let Some((step, end)) = self.repeat(i) {
                        if step != Step::Passed {
                            return step;
                        }
                        i = end;
                        continue;
                    }
                }
                "fn" | "impl" | "struct" | "enum" | "mod" if self.m.lang == Lang::Rust => {
                    if (head != "fn" || self.m.ident(i + 1).is_some())
                        && let Some(open) = block_open(self.m, i + 1)
                        && let Some(close) = close_of(&self.m.toks, open)
                    {
                        if self.has((i, close)) {
                            return self.walk_scoped(open + 1, close - 1);
                        }
                        i = close;
                        continue;
                    }
                }
                "def" | "class" if self.m.lang == Lang::Python => {
                    if let Some(open) = block_open(self.m, i + 1)
                        && let Some(close) = close_of(&self.m.toks, open)
                    {
                        if self.has((i, close)) {
                            return self.walk_scoped(open + 1, close - 1);
                        }
                        i = close;
                        continue;
                    }
                }
                "function" | "class" if self.m.lang == Lang::Web => {
                    if let Some(open) = block_open(self.m, i + 1)
                        && let Some(close) = close_of(&self.m.toks, open)
                    {
                        if self.has((i, close)) {
                            return self.walk_scoped(open + 1, close - 1);
                        }
                        i = close;
                        continue;
                    }
                }
                "{" | "unsafe" | "try" | "finally" | "with" | "except" | "catch" | "do" => {
                    if let Some(open) = block_open(self.m, i)
                        && let Some(close) = close_of(&self.m.toks, open)
                        && close <= hi
                    {
                        if self.has((open, close)) {
                            return self.walk_scoped(open + 1, close - 1);
                        }
                        if self.has((i, open)) {
                            return self.enter(i, open);
                        }
                        if !matches!(head, "except" | "catch") {
                            match self.walk_scoped(open + 1, close - 1) {
                                Step::Passed => {}
                                // `try { return f() }` can still fall through its handler.
                                Step::Blocked(_) if head == "try" => {}
                                done => return done,
                            }
                        }
                        i = close;
                        continue;
                    }
                }
                _ => {}
            }
            let end = statement_end(self.m, i, hi);
            if self.has((i, end)) {
                return self.enter(i, end);
            }
            if let Some(step) = self.effect((i, end)) {
                return step;
            }
            i = end.max(i + 1);
        }
        Step::Passed
    }

    fn chain(&mut self, chain: &Chain, k: usize) -> Step {
        if self.depth >= MAX_REC {
            self.tainted = true;
            return Step::Arrived;
        }
        self.depth += 1;
        let step = self.chain_inner(chain, k);
        self.depth -= 1;
        step
    }

    fn chain_inner(&mut self, chain: &Chain, k: usize) -> Step {
        let Some((cond, body)) = chain.branches.get(k) else {
            return Step::Passed;
        };
        let inside = self.site < chain.end && self.site >= chain.branches[0].0.map_or(0, |c| c.0);
        if inside {
            if let Some(c) = cond {
                if self.has(*c) {
                    if self.m.lang == Lang::Go {
                        let semi = statement_end(self.m, c.0, c.1);
                        if semi < c.1 && self.site > semi {
                            self.push_scope();
                            if let Some(step) = self.effect((c.0, semi)) {
                                self.pop_scope();
                                return step;
                            }
                            let step = self.enter(semi + 1, c.1);
                            if step != Step::Arrived {
                                self.pop_scope();
                            }
                            return step;
                        }
                    }
                    return self.enter(c.0, c.1);
                }
                let take = self.has(*body);
                self.push_scope();
                if let Some(step) = self.require(*c, take) {
                    self.pop_scope();
                    return step;
                }
                if !take {
                    if self.m.lang == Lang::Go {
                        let step = self.chain(chain, k + 1);
                        if step != Step::Arrived {
                            self.pop_scope();
                        }
                        return step;
                    }
                    self.pop_scope();
                    return self.chain(chain, k + 1);
                }
                let step = self.walk(body.0, body.1);
                if step != Step::Arrived {
                    self.pop_scope();
                }
                return step;
            }
            return self.walk_scoped(body.0, body.1);
        }
        let Some(c) = cond else {
            return self.walk_scoped(body.0, body.1);
        };
        let saved = self.env.clone();
        self.push_scope();
        match self.condition(*c) {
            Tri::True => {
                let step = self.walk(body.0, body.1);
                if step != Step::Arrived {
                    self.pop_scope();
                }
                match step {
                    Step::Blocked(_) => Step::Blocked(self.line(c.0)),
                    done => done,
                }
            }
            Tri::False => {
                if self.m.lang == Lang::Go {
                    let step = self.chain(chain, k + 1);
                    if step != Step::Arrived {
                        self.pop_scope();
                    }
                    return step;
                }
                self.pop_scope();
                self.env = saved;
                self.chain(chain, k + 1)
            }
            Tri::Unknown => {
                // Unknown condition: neither `then` nor `else` can soundly overwrite `env` with
                // concrete values or discharge the post-if site unless BOTH branches block.
                let then_exits = self.exits(*body);
                if then_exits {
                    self.tainted = true;
                }
                let base_env = if self.m.lang == Lang::Go {
                    self.env.clone()
                } else {
                    saved.clone()
                };
                if self.m.lang != Lang::Go {
                    self.pop_scope();
                    self.env = saved;
                }
                let mut else_exits_or_writes = false;
                if k + 1 < chain.branches.len() {
                    let was_tainted = self.tainted;
                    let else_step = self.chain(chain, k + 1);
                    if matches!(else_step, Step::Blocked(_)) {
                        if then_exits {
                            if self.m.lang == Lang::Go {
                                self.pop_scope();
                            }
                            return else_step;
                        }
                        else_exits_or_writes = true;
                    } else if self.env != base_env {
                        else_exits_or_writes = true;
                    }
                    self.tainted = was_tainted || self.tainted || else_exits_or_writes;
                }
                self.env = base_env;
                if self.m.lang == Lang::Go {
                    self.pop_scope();
                }
                self.taint_writes(*body);
                for (_, eb) in &chain.branches[k + 1..] {
                    self.taint_writes(*eb);
                }
                Step::Passed
            }
            Tri::Free => {
                // The condition is ours to choose: evaluate BOTH `else` (skipping `then`) and
                // `then` cleanly, popping block/Go-init scopes BEFORE snapshotting branch envs!
                let is_go = self.m.lang == Lang::Go;
                let pre_env = saved.clone();
                let entered_env = if is_go {
                    self.env.clone()
                } else {
                    std::mem::replace(&mut self.env, saved)
                };
                let go_init_frame = is_go.then(|| self.scopes.last().cloned()).flatten();
                let saved_scope = if is_go { None } else { self.scopes.pop() };
                let was_tainted = self.tainted;
                let was_existential = self.existential;
                let saved_free = self.free_assumptions.clone();

                // Evaluate `else` path (`*body` did NOT execute). Pop Go `if`-init scope BEFORE
                // snapshotting `else_env` so `if d := 1; tag == 0` never leaks `d` past the `if`.
                let else_step = self.chain(chain, k + 1);
                if is_go {
                    self.pop_scope();
                }
                let else_env = self.env.clone();
                let else_tainted = self.tainted;
                let else_existential = self.existential;
                let else_free = self.free_assumptions.clone();

                // Evaluate `then` path (`*body` executes, `else` does NOT). Pop block/Go-init
                // scope BEFORE snapshotting `then_env` so inner `let d = ...` never leaks out!
                self.env = entered_env;
                self.tainted = was_tainted;
                self.existential = was_existential;
                self.free_assumptions = saved_free;
                if let Some(frame) = go_init_frame.or(saved_scope) {
                    self.scopes.push(frame);
                }
                let then_step = self.walk(body.0, body.1);
                self.pop_scope();
                let then_env = self.env.clone();
                let then_tainted = self.tainted;
                let then_existential = self.existential;
                let then_free = self.free_assumptions.clone();

                // Helper: count concrete witness bindings from `pre_env` preserved unchanged.
                let preserved = |e: &Env<'a>| -> usize {
                    pre_env
                        .iter()
                        .filter(|(k, v)| {
                            !matches!(v, Val::Free | Val::Tainted) && e.get(*k) == Some(*v)
                        })
                        .count()
                };

                match (else_step, then_step) {
                    (Step::Passed, Step::Passed) => {
                        // Prefer whichever clean passing branch preserves concrete witness values;
                        // when branches diverge in `env`, mark `existential = true` so `PROVEN`
                        // remains valid while universal `DISCHARGED` is soundly blocked!
                        let pick_then = (!then_tainted && else_tainted)
                            || (then_tainted == else_tainted
                                && preserved(&then_env) > preserved(&else_env));
                        if pick_then {
                            self.env = then_env.clone();
                            self.tainted = then_tainted;
                            self.existential = then_existential;
                            self.free_assumptions = then_free.clone();
                        } else {
                            self.env = else_env.clone();
                            self.tainted = else_tainted;
                            self.existential = else_existential;
                            self.free_assumptions = else_free.clone();
                        }
                        if then_env != else_env
                            || then_tainted != else_tainted
                            || then_free != else_free
                        {
                            if self.has_overlapping_free_cmp(*c, pick_then) {
                                self.tainted = true;
                            }
                            self.record_free_guard(*c);
                            if then_env != else_env {
                                self.existential = true;
                            }
                        }
                        Step::Passed
                    }
                    (Step::Passed, _) => {
                        self.env = else_env;
                        self.tainted = else_tainted;
                        self.existential = else_existential;
                        self.free_assumptions = else_free;
                        if self.has_overlapping_free_cmp(*c, false) {
                            self.tainted = true;
                        }
                        self.record_free_guard(*c);
                        Step::Passed
                    }
                    (_, Step::Passed) => {
                        self.env = then_env;
                        self.tainted = then_tainted;
                        self.existential = then_existential;
                        self.free_assumptions = then_free;
                        if self.has_overlapping_free_cmp(*c, true) {
                            self.tainted = true;
                        }
                        self.record_free_guard(*c);
                        Step::Passed
                    }
                    (e_blk, _) => {
                        self.env = else_env;
                        self.tainted = else_tainted || then_tainted;
                        self.existential = else_existential || then_existential;
                        self.free_assumptions = else_free;
                        e_blk
                    }
                }
            }
        }
    }

    fn has_direct_fallthrough(&self, r: Range) -> bool {
        if self.m.lang != Lang::Go {
            return false;
        }
        let mut i = r.0;
        while i < r.1 {
            let txt = self.m.text(i);
            if txt == "switch"
                && let Some(ob) = block_open(self.m, i + 1)
                && ob < r.1
                && let Some(cl) = close_of(&self.m.toks, ob)
            {
                i = cl;
                continue;
            }
            if txt == "fallthrough" {
                return true;
            }
            i += 1;
        }
        false
    }

    fn switch(&mut self, at: usize) -> Option<(Step, usize)> {
        if self.depth >= MAX_REC {
            self.tainted = true;
            return Some((Step::Arrived, self.m.toks.len()));
        }
        let rust = self.m.text(at) == "match";
        let open = block_open(self.m, at + 1)?;
        let close = close_of(&self.m.toks, open)?;
        let mut subject = (at + 1, open);
        let mut go_switch_scoped = false;
        if self.m.lang == Lang::Go {
            let semi = statement_end(self.m, subject.0, subject.1);
            if semi < subject.1 {
                if self.has((subject.0, semi)) {
                    return Some((self.enter(subject.0, semi), close));
                }
                self.push_scope();
                go_switch_scoped = true;
                if let Some(step) = self.effect((subject.0, semi)) {
                    self.pop_scope();
                    return Some((step, close));
                }
                subject = (semi + 1, subject.1);
            }
        }
        if self.has(subject) {
            let step = self.enter(subject.0, subject.1);
            if go_switch_scoped && step != Step::Arrived {
                self.pop_scope();
            }
            return Some((step, close));
        }
        let out = self.switch_body(at, rust, open, close, subject);
        if go_switch_scoped && !matches!(out, Some((Step::Arrived, _))) {
            self.pop_scope();
        }
        out
    }

    fn switch_body(
        &mut self,
        at: usize,
        rust: bool,
        open: usize,
        close: usize,
        subject: Range,
    ) -> Option<(Step, usize)> {
        let arms = if rust {
            match_arms(self.m, open + 1, close - 1)
        } else {
            switch_arms(self.m, open + 1, close - 1)
        };
        let value = (subject.0 < subject.1).then(|| self.eval(subject));
        let inside = self.has((open, close));
        let mut falling = false;
        let mut maybe_fall = false;
        let mut free_passed_clean = false;
        let mut free_passed_tainted = false;
        let mut any_free_tainted = false;
        let mut any_arm_free = false;
        let mut any_unknown_arm = false;
        let mut free_guard_ranges: Vec<Range> = Vec::new();
        let mut seen_true_arm = false;
        let mut seen_false_arm = false;
        for (arm_idx, arm) in arms.iter().enumerate() {
            if self.has(arm.head) || arm.guard.is_some_and(|g| self.has(g)) {
                self.tainted = true;
                return Some((Step::Arrived, close));
            }
            if arm.head.1 - arm.head.0 == 1 {
                match self.m.text(arm.head.0) {
                    "true" => seen_true_arm = true,
                    "false" => seen_false_arm = true,
                    _ => {}
                }
            }
            let saved = self.env.clone();
            self.push_scope();
            let mut hit = if falling {
                Tri::True
            } else {
                self.arm_matches(arm, value.as_ref())
            };
            if !falling && let (Some(g), true) = (arm.guard, hit != Tri::False) {
                hit = match (hit, self.condition(g)) {
                    (_, Tri::False) => Tri::False,
                    (Tri::True, t) => t,
                    (h, Tri::True) => h,
                    _ => Tri::Unknown,
                };
            }
            if hit == Tri::Free {
                any_arm_free = true;
                if subject.0 < subject.1 {
                    // Self-matching `switch tag { case tag: return 0 }` is always true!
                    let fs = self.free_idents_in(subject);
                    let fh = self.free_idents_in(arm.head);
                    if fs.iter().any(|n| fh.contains(n)) {
                        self.tainted = true;
                    }
                    free_guard_ranges.push(subject);
                } else {
                    if self.has_overlapping_free_cmp(arm.head, true)
                        || self.has_overlapping_free_cmp(arm.head, false)
                    {
                        self.tainted = true;
                    }
                    self.record_free_guard(arm.head);
                }
                if let Some(g) = arm.guard {
                    if self.has_overlapping_free_cmp(g, true)
                        || self.has_overlapping_free_cmp(g, false)
                    {
                        self.tainted = true;
                    }
                    self.record_free_guard(g);
                }
            }
            let go_fall = self.has_direct_fallthrough(arm.body);
            if inside {
                if self.has(arm.body) {
                    if !falling && hit == Tri::False {
                        self.pop_scope();
                        if maybe_fall {
                            self.tainted = true;
                            return Some((self.walk_scoped(arm.body.0, arm.body.1), close));
                        }
                        return Some((Step::Blocked(self.line(arm.head.0)), close));
                    }
                    if maybe_fall {
                        self.existential = true;
                    }
                    if !free_guard_ranges.is_empty() {
                        self.record_free_guard_many(&free_guard_ranges);
                    }
                    self.tainted |= hit == Tri::Unknown || any_unknown_arm;
                    let step = self.walk(arm.body.0, arm.body.1);
                    if step != Step::Arrived {
                        self.pop_scope();
                    }
                    return Some((step, close));
                }
                if hit == Tri::Unknown {
                    any_unknown_arm = true;
                }
                if hit == Tri::True {
                    if self.m.lang == Lang::Web || go_fall {
                        let step = self.walk(arm.body.0, arm.body.1);
                        self.pop_scope();
                        if matches!(step, Step::Blocked(_)) {
                            return Some((Step::Blocked(self.line(arm.head.0)), close));
                        }
                        falling = true;
                        continue;
                    }
                    self.pop_scope();
                    return Some((Step::Blocked(self.line(arm.head.0)), close));
                }
                if (self.m.lang == Lang::Web || go_fall)
                    && hit != Tri::False
                    && !self.exits(arm.body)
                {
                    maybe_fall = true;
                }
            } else if hit == Tri::True {
                let step = self.walk(arm.body.0, arm.body.1);
                if step != Step::Arrived {
                    self.pop_scope();
                }
                if (self.m.lang == Lang::Web || go_fall) && step == Step::Passed {
                    falling = true;
                    continue;
                }
                let has_break = (arm.body.0..arm.body.1).any(|k| self.m.text(k) == "break");
                let has_ret = self.returns(arm.body);
                let left = !rust && matches!(step, Step::Blocked(_)) && has_break && !has_ret;
                if left {
                    if any_unknown_arm {
                        self.tainted = true;
                    }
                    if free_passed_clean || free_passed_tainted || any_free_tainted {
                        self.existential = true;
                    }
                    if !free_guard_ranges.is_empty() {
                        self.record_free_guard_many(&free_guard_ranges);
                    }
                    return Some((Step::Passed, close));
                }
                if !rust && matches!(step, Step::Blocked(_)) && has_break && has_ret {
                    self.tainted = true;
                    return Some((Step::Passed, close));
                }
                if matches!(step, Step::Blocked(_))
                    && (free_passed_clean
                        || free_passed_tainted
                        || any_free_tainted
                        || any_unknown_arm)
                {
                    if !free_guard_ranges.is_empty() {
                        self.record_free_guard_many(&free_guard_ranges);
                    }
                    if !free_passed_clean {
                        self.tainted = true;
                    }
                    self.env = saved;
                    self.taint_writes((open + 1, close - 1));
                    return Some((Step::Passed, close));
                }
                if step == Step::Passed {
                    if any_unknown_arm {
                        self.tainted = true;
                    }
                    if free_passed_clean || free_passed_tainted || any_free_tainted {
                        self.existential = true;
                    }
                    if !free_guard_ranges.is_empty() {
                        self.record_free_guard_many(&free_guard_ranges);
                    }
                }
                return Some((step, close));
            } else if hit == Tri::Free {
                let was_tainted = self.tainted;
                self.tainted = false;
                let mut cur_step = self.walk(arm.body.0, arm.body.1);
                let mut arm_has_break = (arm.body.0..arm.body.1).any(|k| self.m.text(k) == "break");
                let mut arm_has_ret = self.returns(arm.body);
                let mut arm_left =
                    !rust && matches!(cur_step, Step::Blocked(_)) && arm_has_break && !arm_has_ret;
                let arm_ambig_break =
                    !rust && matches!(cur_step, Step::Blocked(_)) && arm_has_break && arm_has_ret;
                let arm_escaped = if self.m.lang == Lang::Web || go_fall {
                    if arm_left {
                        true
                    } else if cur_step == Step::Passed {
                        let mut escaped = true;
                        for next_arm in &arms[arm_idx + 1..] {
                            cur_step = self.walk(next_arm.body.0, next_arm.body.1);
                            arm_has_break = (next_arm.body.0..next_arm.body.1)
                                .any(|k| self.m.text(k) == "break");
                            arm_has_ret = self.returns(next_arm.body);
                            arm_left = matches!(cur_step, Step::Blocked(_))
                                && arm_has_break
                                && !arm_has_ret;
                            if arm_left {
                                escaped = true;
                                break;
                            }
                            if matches!(cur_step, Step::Blocked(_)) {
                                if arm_has_break && arm_has_ret {
                                    self.tainted = true;
                                }
                                escaped = false;
                                break;
                            }
                            if self.m.lang == Lang::Go
                                && !self.has_direct_fallthrough(next_arm.body)
                            {
                                escaped = true;
                                break;
                            }
                        }
                        escaped
                    } else {
                        false
                    }
                } else {
                    cur_step == Step::Passed || arm_left
                };
                if self.tainted || arm_ambig_break {
                    any_free_tainted = true;
                }
                if arm_escaped {
                    if self.tainted {
                        free_passed_tainted = true;
                    } else {
                        free_passed_clean = true;
                    }
                }
                self.tainted = was_tainted;
            } else if hit == Tri::Unknown {
                any_unknown_arm = true;
                if self.exits(arm.body) {
                    self.tainted = true;
                }
            }
            self.pop_scope();
            self.env = saved;
            if !inside && hit != Tri::False {
                self.taint_writes(arm.body);
            }
        }
        if inside {
            self.tainted = true;
            return Some((Step::Arrived, close));
        }
        if !free_guard_ranges.is_empty() {
            self.record_free_guard_many(&free_guard_ranges);
        }
        // Exhaustive `match` (Rust) or exhaustive boolean `switch` (`case true` + `case false`):
        // if no arm passed cleanly, either taint or block!
        let exhaustive = rust || (seen_true_arm && seen_false_arm);
        if exhaustive && (any_arm_free || any_unknown_arm) && !free_passed_clean {
            if free_passed_tainted || any_free_tainted || any_unknown_arm {
                self.tainted = true;
                return Some((Step::Passed, close));
            }
            return Some((Step::Blocked(self.line(at)), close));
        }
        Some((Step::Passed, close))
    }

    fn returns(&self, r: Range) -> bool {
        (r.0..r.1).any(|i| {
            self.m
                .ident(i)
                .is_some_and(|t| Self::is_exit_ident(t) && t != "break")
        })
    }

    fn arm_matches(&mut self, arm: &Arm, value: Option<&Val>) -> Tri {
        if arm.head.0 >= arm.head.1 {
            return Tri::True;
        }
        let Some(v) = value else {
            return self.condition(arm.head);
        };
        if self.m.text(arm.head.0.wrapping_sub(1)) != "case" {
            return self.pattern(arm.head, v);
        }
        let mut best = Tri::False;
        for (a, b) in split_commas(&self.m.toks, arm.head.0, arm.head.1, false) {
            let label = self.eval((a, b));
            let same = Eval::new(self.m, &self.env).equal("==", &label, v, a, b);
            match truth(&same, Lang::Rust) {
                Tri::True => return Tri::True,
                Tri::False => {}
                _ if matches!(v, Val::Free) => best = Tri::Free,
                _ => best = Tri::Unknown,
            }
        }
        best
    }

    fn repeat(&mut self, at: usize) -> Option<(Step, usize)> {
        let (header, body, end) = if self.m.lang == Lang::Web {
            let open = at + 1 + usize::from(self.m.text(at + 1) == "await");
            let close = close_of(&self.m.toks, open).filter(|_| self.m.text(open) == "(")?;
            let (body, end) = web_body(self.m, close)?;
            ((open + 1, close - 1), body, end)
        } else {
            let open = block_open(self.m, at + 1)?;
            let close = close_of(&self.m.toks, open)?;
            let header_end = if self.m.lang == Lang::Python {
                open - 1
            } else {
                open
            };
            ((at + 1, header_end), (open + 1, close - 1), close)
        };
        if self.has(header) {
            return Some((self.enter(header.0, header.1), end));
        }
        let word = if self.m.lang == Lang::Go {
            "range"
        } else {
            "in"
        };
        let each = (header.0..header.1)
            .find(|&i| matches!(self.m.text(i), w if w == word || (w == "of" && self.m.lang == Lang::Web)))
            .filter(|_| self.m.text(at) == "for");
        if let Some(k) = each {
            let mut source = self.eval((k + 1, header.1));
            let mut empty = match &source {
                Val::Empty | Val::EmptyMap | Val::Nil => true,
                Val::Str(s) => s.is_empty(),
                _ => false,
            };
            let dots = (k + 1..header.1).find(|&i| matches!(self.m.text(i), ".." | "..="));
            if let Some(d) = dots.filter(|_| self.m.lang == Lang::Rust) {
                // `a..b`: the first iteration binds `a`, and `a >= b` never iterates.
                source = self.eval((k + 1, d));
                if let (Val::Num(a, _), Val::Num(b, _)) = (&source, self.eval((d + 1, header.1))) {
                    empty = *a > b || (*a == b && self.m.text(d) == "..");
                }
            }
            if !self.has(body) {
                if !empty {
                    self.taint_writes(body);
                }
                return Some((Step::Passed, end));
            }
            if empty {
                return Some((Step::Blocked(self.line(at)), end));
            }
            let bound = match source {
                Val::Free => Val::Free,
                Val::Num(..) if dots.is_some() => source,
                _ => Val::Tainted,
            };
            self.push_scope();
            for i in header.0..k {
                if let Some(name) = self.m.ident(i) {
                    self.declare(name, bound.clone());
                }
            }
            let prev_loop = self.in_loop;
            self.in_loop = true;
            let step = self.walk(body.0, body.1);
            self.in_loop = prev_loop;
            if step != Step::Arrived {
                self.pop_scope();
            }
            return Some((step, end));
        }
        let mut cond = header;
        let first = statement_end(self.m, header.0, header.1);
        self.push_scope();
        if first < header.1 {
            self.effect((header.0, first));
            cond = (first + 1, statement_end(self.m, first + 1, header.1));
        }
        if self.has(body) {
            if cond.0 < cond.1
                && let Some(step) = self.require(cond, true)
            {
                self.pop_scope();
                return Some((step, end));
            }
            let prev_loop = self.in_loop;
            self.in_loop = true;
            let step = self.walk(body.0, body.1);
            self.in_loop = prev_loop;
            if step != Step::Arrived {
                self.pop_scope();
            }
            return Some((step, end));
        }
        self.pop_scope();
        self.taint_writes(body);
        Some((Step::Passed, end))
    }

    /// Run a statement that does not contain the site.
    fn effect(&mut self, r: Range) -> Option<Step> {
        let (lo, hi) = r;
        let head = self.m.text(lo);
        if head == "continue" && self.in_loop {
            // Skipping iteration 0 does not prove later iterations are blocked.
            self.tainted = true;
            return None;
        }
        if self.m.ident(lo).is_some_and(|t| EXITS.contains(&t)) {
            let macro_or_call = matches!(self.m.text(lo + 1), "!" | "(");
            let keyword = matches!(
                head,
                "return" | "throw" | "raise" | "continue" | "break" | "goto"
            );
            if keyword || macro_or_call {
                return Some(Step::Blocked(self.line(lo)));
            }
        }
        if matches!(self.m.text(lo + 1), "." | "::")
            && matches!(
                self.m.text(lo + 2),
                "exit" | "Exit" | "Fatal" | "Fatalf" | "process"
            )
        {
            return Some(Step::Blocked(self.line(lo)));
        }
        let assertion = matches!(head, "assert" | "debug_assert" | "ensure" | "invariant");
        if assertion {
            let open = lo + 1 + usize::from(self.m.text(lo + 1) == "!");
            let range = if self.m.lang == Lang::Python {
                (lo + 1, hi)
            } else {
                let close = close_of(&self.m.toks, open).filter(|_| self.m.text(open) == "(")?;
                (open + 1, close - 1)
            };
            let first = split_commas(&self.m.toks, range.0, range.1, false);
            return first.first().and_then(|c| self.require(*c, true));
        }
        if matches!(
            head,
            "assert_ne" | "assert_eq" | "debug_assert_ne" | "debug_assert_eq"
        ) {
            let close = close_of(&self.m.toks, lo + 2)?;
            let parts = split_commas(&self.m.toks, lo + 3, close - 1, false);
            if let [a, b, ..] = parts[..] {
                let same = Eval::new(self.m, &self.env).equal(
                    "==",
                    &self.eval(a),
                    &self.eval(b),
                    a.0,
                    b.1,
                );
                let t = truth(&same, Lang::Rust);
                let ok = if matches!(head, "assert_eq" | "debug_assert_eq") {
                    t
                } else {
                    not(t)
                };
                if ok == Tri::Free {
                    let identical_tokens = (a.0..a.1)
                        .map(|i| self.m.text(i))
                        .eq((b.0..b.1).map(|i| self.m.text(i)));
                    let is_eq = matches!(head, "assert_eq" | "debug_assert_eq");
                    if identical_tokens && is_eq {
                        self.record_free_guard_many(&[a, b]);
                    } else {
                        // Overlapping free vars between operands (e.g. `assert_ne!(tag, tag)` or
                        // `assert_eq!(tag, tag + 1)`) may be unsatisfiable — taint conservatively!
                        let free_in = |r: Range| -> Vec<&'a str> {
                            (r.0..r.1.min(self.m.toks.len()))
                                .filter_map(|i| {
                                    let n = self.m.ident(i)?;
                                    if matches!(self.m.text(i.wrapping_sub(1)), "." | "?.")
                                        || self.env.contains_key(n)
                                        || is_keyword(n)
                                    {
                                        return None;
                                    }
                                    Some(n)
                                })
                                .collect()
                        };
                        let fa = free_in(a);
                        let fb = free_in(b);
                        if fa.iter().any(|n| fb.contains(n)) {
                            self.tainted = true;
                        }
                        self.record_free_guard_many(&[a, b]);
                    }
                }
                self.tainted |= ok == Tri::Unknown;
                return (ok == Tri::False).then(|| Step::Blocked(self.line(lo)));
            }
            return None;
        }
        self.assign(r)
    }

    fn assign(&mut self, (lo, hi): Range) -> Option<Step> {
        let mut start = lo;
        let mut block_decl = false;
        while start < hi && matches!(self.m.text(start), "let" | "mut" | "const" | "var" | "ref") {
            if matches!(self.m.text(start), "let" | "const")
                || (self.m.lang == Lang::Go && self.m.text(start) == "var")
            {
                block_decl = true;
            }
            start += 1;
        }
        let mut eq = start;
        while eq < hi
            && !matches!(
                self.m.text(eq),
                "=" | ":="
                    | "+="
                    | "-="
                    | "*="
                    | "/="
                    | "%="
                    | "|="
                    | "&="
                    | "^="
                    | "<<="
                    | ">>="
                    | ">>>="
                    | "&&="
                    | "||="
                    | "??="
                    | "**="
                    | "//="
                    | "&^="
            )
        {
            eq = match self.m.text(eq) {
                "(" | "[" | "{" => close_of(&self.m.toks, eq).unwrap_or(hi),
                _ => eq + 1,
            };
        }
        if eq >= hi {
            // Go: `var m map[K]V` declares a nil map.
            if self.m.lang == Lang::Go
                && self.m.text(lo) == "var"
                && self.m.text(lo + 2) == "map"
                && let Some(name) = self.m.ident(lo + 1)
            {
                self.declare(name, Val::Nil);
                return None;
            }
            self.taint_writes((lo, hi));
            return None;
        }
        if self.m.text(eq) == ":=" && self.m.lang == Lang::Go {
            block_decl = true;
        }
        let colon = (start..eq).find(|&i| self.m.text(i) == ":");
        let target = (start, colon.unwrap_or(eq));
        let annotated_f32 =
            colon.is_some_and(|c| (c + 1..eq).any(|k| matches!(self.m.text(k), "f32" | "float32")));
        let mut rhs = (eq + 1, hi);
        if self.m.lang == Lang::Rust && self.m.text(lo) == "let" {
            // `let PAT = expr else { diverge };`
            let mut k = eq + 1;
            while k < hi && self.m.text(k) != "else" {
                k = match self.m.text(k) {
                    "if" | "match" => hi,
                    "(" | "[" | "{" => close_of(&self.m.toks, k).unwrap_or(hi),
                    _ => k + 1,
                };
            }
            if k < hi {
                rhs.1 = k;
                let v = if annotated_f32 {
                    Val::Tainted
                } else {
                    self.eval(rhs)
                };
                return match self.pattern(target, &v) {
                    Tri::False => Some(Step::Blocked(self.line(lo))),
                    t => {
                        self.tainted |= t == Tri::Unknown;
                        None
                    }
                };
            }
        }
        let value = if annotated_f32 {
            Val::Tainted
        } else {
            self.eval(rhs)
        };
        if target.1 - target.0 == 1
            && let Some(name) = self.m.ident(target.0)
        {
            let v = match self.m.text(eq) {
                "=" | ":=" => value,
                "&&=" | "||=" | "??=" => {
                    let old = self.env.get(name).cloned().unwrap_or(Val::Free);
                    Eval::new(self.m, &self.env).binary(
                        self.m.text(eq).trim_end_matches('='),
                        old,
                        value,
                        lo,
                        hi,
                    )
                }
                "|=" | "&=" | "^=" | "<<=" | ">>=" | ">>>=" | "**=" | "//=" | "&^=" => Val::Tainted,
                op => {
                    let old = self.env.get(name).cloned().unwrap_or(Val::Free);
                    Eval::new(self.m, &self.env).binary(
                        op.trim_end_matches('='),
                        old,
                        value,
                        lo,
                        hi,
                    )
                }
            };
            if block_decl {
                self.declare(name, v);
            } else {
                self.set(name, v);
            }
            return None;
        }
        let place = matches!(self.m.text(target.0 + 1), "[" | ".");
        if place {
            self.taint_writes((lo, hi));
            return None;
        }
        // Destructuring / multi-target assignments (`let (x, y) = (1, 2)`, `x, y := 1, 2`) ALWAYS
        // taint their LHS bindings conservatively rather than exposing fixed constants as `Val::Free`!
        let bound = Val::Tainted;
        for i in target.0..target.1 {
            if let Some(name) = self.m.ident(i) {
                if block_decl {
                    self.declare(name, bound.clone());
                } else {
                    self.set(name, bound.clone());
                }
            }
        }
        None
    }

    /// Descend into the expression `[lo, hi)` that contains the site, applying short-circuits.
    fn enter(&mut self, lo: usize, hi: usize) -> Step {
        if self.depth >= MAX_REC {
            self.tainted = true;
            return Step::Arrived;
        }
        self.depth += 1;
        let step = self.enter_inner(lo, hi);
        self.depth -= 1;
        step
    }

    fn enter_inner(&mut self, lo: usize, hi: usize) -> Step {
        let mut needs: Vec<(Range, bool)> = Vec::new();
        let mut or_start = lo;
        let mut and_start = lo;
        let mut ternary: Vec<Range> = Vec::new();
        let mut i = lo;
        while i < hi {
            let head = self.m.text(i);
            let group = matches!(head, "(" | "[" | "{");
            let mut stop = i + 1;
            if group {
                stop = close_of(&self.m.toks, i).unwrap_or(hi).min(hi);
            }
            if self.site == i || (group && self.site < stop) {
                for (r, want) in needs {
                    if let Some(step) = self.require(r, want) {
                        return step;
                    }
                }
                if self.m.lang == Lang::Python
                    && let Some(step) = self.python_suffix(stop, hi)
                {
                    return step;
                }
                if self.site == i || self.site + 1 == stop {
                    return Step::Arrived;
                }
                if let Some(step) = self.callback(i, stop) {
                    return step;
                }
                return if head == "{" {
                    self.walk(i + 1, stop - 1)
                } else {
                    self.enter_parts(i + 1, stop - 1)
                };
            }
            match head {
                "if" if self.m.lang == Lang::Rust => {
                    if let Some(chain) = if_chain(self.m, i) {
                        if self.site < chain.end {
                            for (r, want) in needs {
                                if let Some(step) = self.require(r, want) {
                                    return step;
                                }
                            }
                            return self.chain(&chain, 0);
                        }
                        stop = chain.end;
                    }
                }
                "match" if self.m.lang == Lang::Rust => {
                    let end = block_open(self.m, i + 1).and_then(|o| close_of(&self.m.toks, o));
                    if let Some(end) = end {
                        if self.site < end {
                            return self.switch(i).map_or(Step::Passed, |(s, _)| s);
                        }
                        stop = end;
                    }
                }
                "if" if self.m.lang == Lang::Python => {
                    // `x if c else <site>`
                    let other = (i..self.site).find(|&k| self.m.text(k) == "else");
                    if let Some(e) = other {
                        needs.push(((i + 1, e), false));
                        stop = e + 1;
                        or_start = stop;
                        and_start = stop;
                    }
                }
                "&&" | "and" => {
                    needs.push(((and_start, i), true));
                    and_start = i + 1;
                }
                "||" | "or" => {
                    needs.retain(|(r, _)| r.0 < or_start);
                    needs.push(((or_start, i), false));
                    and_start = i + 1;
                }
                "?" if self.m.lang == Lang::Web => {
                    needs.retain(|(r, _)| r.0 < or_start);
                    ternary.push((or_start, i));
                    needs.push(((or_start, i), true));
                    or_start = i + 1;
                    and_start = i + 1;
                }
                ":" if !ternary.is_empty() => {
                    if let Some(c) = ternary.pop() {
                        needs.retain(|(r, _)| *r != c && r.0 < c.1);
                        needs.push((c, false));
                    }
                    or_start = i + 1;
                    and_start = i + 1;
                }
                "=>" => {
                    self.forget_params(i);
                    needs.clear();
                    or_start = i + 1;
                    and_start = i + 1;
                }
                "|" if self.m.lang == Lang::Rust
                    && matches!(self.m.text(i.wrapping_sub(1)), "(" | "," | "=" | "move") =>
                {
                    if let Some(close) = (i + 1..hi).find(|&k| self.m.text(k) == "|") {
                        stop = close + 1;
                        or_start = stop;
                        and_start = stop;
                    }
                }
                "," | "=" | ":=" | "return" | ";" | ":" | "+=" | "-=" => {
                    needs.clear();
                    ternary.clear();
                    or_start = i + 1;
                    and_start = i + 1;
                }
                _ => {}
            }
            i = stop.max(i + 1);
        }
        Step::Passed
    }

    /// Within a group only the comma-separated part holding the site matters.
    fn enter_parts(&mut self, lo: usize, hi: usize) -> Step {
        let comprehension =
            self.m.lang == Lang::Python && (lo..hi).any(|i| self.m.text(i) == "for");
        let part = split_commas(&self.m.toks, lo, hi, false)
            .into_iter()
            .find(|r| self.has(*r))
            .filter(|_| !comprehension)
            .unwrap_or((lo, hi));
        // Rust closures carry commas inside `|a, b|`; keep their parameters in view.
        let bars = (lo..part.0).filter(|&i| self.m.text(i) == "|").count();
        if bars % 2 == 1 {
            self.enter(lo, hi)
        } else {
            self.enter(part.0, part.1)
        }
    }

    fn forget_params(&mut self, arrow: usize) {
        let prev = arrow.saturating_sub(1);
        if let Some(name) = self.m.ident(prev) {
            self.env.remove(name);
        } else if self.m.text(prev) == ")" {
            let mut depth = 0i32;
            for i in (0..=prev).rev() {
                match self.m.text(i) {
                    ")" => depth += 1,
                    "(" => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {
                        if let Some(name) = self.m.ident(i) {
                            self.env.remove(name);
                        }
                    }
                }
            }
        }
    }

    /// `receiver.map(|x| ... site ...)`: bind the payload, or block when nothing is iterated.
    fn callback(&mut self, open: usize, close: usize) -> Option<Step> {
        if self.m.lang != Lang::Rust || self.m.text(open) != "(" {
            return None;
        }
        let mut bar = open + 1;
        bar += usize::from(self.m.text(bar) == "move");
        if self.m.text(bar) != "|" {
            return None;
        }
        let end = (bar + 1..close).find(|&k| self.m.text(k) == "|")?;
        if self.site < end {
            return None;
        }
        let mut bound = Val::Free;
        if open >= 2 && self.m.text(open - 2) == "." {
            let from = receiver_start(self.m, open - 2);
            let receiver = self.eval((from, open - 2));
            if matches!(receiver, Val::Empty | Val::EmptyMap | Val::Nil) {
                return Some(Step::Blocked(self.line(open)));
            }
            let payload = matches!(
                self.m.text(open - 1),
                "map" | "and_then" | "map_or" | "is_some_and" | "inspect"
            );
            bound = match receiver {
                Val::Free => Val::Free,
                known if payload => known,
                _ => Val::Tainted,
            };
        }
        for i in bar + 1..end {
            if let Some(name) = self.m.ident(i).filter(|n| *n != "mut") {
                self.set(name, bound.clone());
            }
        }
        None
    }

    /// Conditions written after the expression: `x if c else y`, `[x for v in xs if c]`.
    fn python_suffix(&mut self, from: usize, hi: usize) -> Option<Step> {
        let mut i = from;
        while i < hi {
            match self.m.text(i) {
                "," | "else" => return None,
                "(" | "[" | "{" => {
                    i = close_of(&self.m.toks, i).unwrap_or(hi);
                    continue;
                }
                "for" => {
                    let inside = (i..hi).find(|&k| self.m.text(k) == "in")?;
                    let end = (inside..hi)
                        .find(|&k| matches!(self.m.text(k), "if" | "for"))
                        .unwrap_or(hi);
                    let source = self.eval((inside + 1, end));
                    if matches!(source, Val::Empty | Val::EmptyMap) {
                        return Some(Step::Blocked(self.line(i)));
                    }
                    for k in i + 1..inside {
                        if let Some(name) = self.m.ident(k) {
                            let bound = if source == Val::Free {
                                Val::Free
                            } else {
                                Val::Tainted
                            };
                            self.set(name, bound);
                        }
                    }
                    i = end;
                    continue;
                }
                "if" => {
                    let end = (i + 1..hi)
                        .find(|&k| matches!(self.m.text(k), "else" | "if" | "for"))
                        .unwrap_or(hi);
                    return self.require((i + 1, end), true);
                }
                _ => {}
            }
            i += 1;
        }
        None
    }
}

/// First token of the postfix chain ending just before `dot`.
pub fn receiver_start(m: &Module<'_>, dot: usize) -> usize {
    let mut i = dot;
    while i > 0 {
        let t = m.text(i - 1);
        if matches!(t, ")" | "]") {
            let mut depth = 0i32;
            let mut k = i;
            while k > 0 {
                k -= 1;
                match m.text(k) {
                    ")" | "]" | "}" => depth += 1,
                    "(" | "[" | "{" => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
            }
            i = k;
            continue;
        }
        let atom = m.toks.get(i - 1).is_some_and(|p| {
            matches!(p.kind, Kind::Ident | Kind::Num | Kind::Str) && !is_keyword(p.text)
        });
        if atom || matches!(t, "." | "?." | "::" | "?") {
            i -= 1;
            // Two adjacent words are two expressions, not one chain.
            if atom && !matches!(m.text(i.wrapping_sub(1)), "." | "?." | "::") {
                break;
            }
            continue;
        }
        break;
    }
    i
}

fn is_keyword(t: &str) -> bool {
    matches!(
        t,
        "return"
            | "in"
            | "if"
            | "else"
            | "let"
            | "mut"
            | "and"
            | "or"
            | "not"
            | "match"
            | "await"
            | "yield"
            | "of"
            | "case"
            | "as"
            | "is"
            | "const"
            | "var"
            | "typeof"
            | "move"
    )
}

/// First token of the arithmetic expression around the operator at `op`.
pub fn expression_start(m: &Module<'_>, op: usize) -> usize {
    let mut lo = op;
    while lo > 0 {
        let t = m.text(lo - 1);
        if matches!(t, ")" | "]") {
            lo = receiver_start(m, lo).min(lo - 1);
            continue;
        }
        let boundary = m.toks[lo - 1].kind == Kind::Layout
            || is_keyword(t)
            || matches!(
                t,
                "(" | "["
                    | "{"
                    | "}"
                    | ","
                    | ";"
                    | "="
                    | ":="
                    | "=>"
                    | "&&"
                    | "||"
                    | "=="
                    | "!="
                    | "<"
                    | ">"
                    | "<="
                    | ">="
                    | "?"
                    | ":"
                    | "+="
                    | "-="
                    | "*="
                    | "/="
                    | ".."
                    | "..="
                    | "==="
                    | "!=="
                    | "|"
                    | "??"
                    | "->"
            );
        if boundary {
            break;
        }
        lo -= 1;
    }
    lo
}

/// Operand values an operator token sees under `env`.
pub fn operands<'a>(m: &Module<'a>, op: usize, hi: usize, env: &Env<'a>) -> Option<(Val, Val)> {
    let mut eval = Eval::probing(m, env, op);
    let mut pos = expression_start(m, op);
    let _ = eval.expr(&mut pos, hi, 0);
    eval.operands.take()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slicer::SourceFile;

    /// Replays `env` to the first `op` token in the first function.
    fn probe(
        lang: &'static str,
        src: &str,
        op: &str,
        env: &[(&'static str, Val)],
    ) -> (Reach, Option<(Val, Val)>) {
        let file = SourceFile {
            rel_path: "m".into(),
            lang,
            lines: src.lines().map(str::to_string).collect(),
        };
        let text = file.lines.join("\n");
        let m = Module::build(&file, &text).unwrap();
        let f = &m.funcs[0];
        let site = (f.body.0..f.body.1).find(|&i| m.text(i) == op).unwrap();
        let env = env.iter().cloned().collect();
        let got = replay(&m, f.body, site, env);
        let hi = f.body.1;
        let ops = operands(&m, site, hi, &got.env);
        (got.reach, ops)
    }

    const ZERO: Val = Val::Num(0.0, Num::Uint);

    fn zero_reaches(lang: &'static str, src: &str) -> Reach {
        probe(lang, src, "/", &[("n", ZERO)]).0
    }

    #[test]
    fn early_exits_block_exactly_the_values_they_exclude() {
        assert_eq!(
            zero_reaches("rust", "fn f(t: u32, n: u32) -> u32 { t / n }"),
            Reach::Yes
        );
        assert_eq!(
            zero_reaches(
                "rust",
                "fn f(t: u32, n: u32) -> u32 {\n if n == 0 { return 0; }\n t / n }"
            ),
            Reach::No(1)
        );
        // `< 0` looks like a guard but lets zero through.
        assert_eq!(
            zero_reaches(
                "go",
                "package p\nfunc f(t, n int) int {\n if n < 0 {\n return 0\n }\n return t / n\n}"
            ),
            Reach::Yes
        );
        assert_eq!(
            zero_reaches(
                "python",
                "def f(t, n):\n    if not n:\n        return 0\n    return t / n\n"
            ),
            Reach::No(1)
        );
        assert_eq!(
            zero_reaches(
                "typescript",
                "function f(t: number, n: number) {\n if (n <= 0) return 0;\n return t / n;\n}"
            ),
            Reach::No(1)
        );
    }

    #[test]
    fn opaque_guards_on_the_witness_are_unknown_and_unrelated_ones_are_free() {
        assert_eq!(
            zero_reaches(
                "rust",
                "fn f(t: u32, n: u32) -> u32 { if bad(n) { return 0; } t / n }"
            ),
            Reach::Unknown
        );
        assert_eq!(
            zero_reaches(
                "rust",
                "fn f(t: u32, n: u32) -> u32 { if verbose() { return 0; } t / n }"
            ),
            Reach::Yes
        );
        assert_eq!(
            zero_reaches(
                "rust",
                "fn f(t: u32, n: u32) -> u32 { let ok = check(n); if !ok { return 0; } t / n }"
            ),
            Reach::Unknown
        );
    }

    #[test]
    fn short_circuits_ternaries_and_expression_conditionals_guard_the_site() {
        for (lang, src) in [
            (
                "rust",
                "fn f(t: u32, n: u32) -> bool { n != 0 && t / n > 1 }",
            ),
            (
                "rust",
                "fn f(t: u32, n: u32) -> bool { n == 0 || t / n > 1 }",
            ),
            (
                "rust",
                "fn f(t: u32, n: u32) -> u32 { let x = if n == 0 { 0 } else { t / n }; x }",
            ),
            (
                "rust",
                "fn f(t: u32, n: u32) -> u32 { match n { 0 => 0, _ => t / n } }",
            ),
            ("typescript", "function f(t, n) { return n ? t / n : 0 }"),
            (
                "typescript",
                "function f(t, n) { return n === 0 ? 0 : t / n }",
            ),
            ("python", "def f(t, n):\n    return t / n if n else 0\n"),
            (
                "python",
                "def f(t, n):\n    return 0 if n == 0 else t / n\n",
            ),
            (
                "python",
                "def f(t, n):\n    return (t / n) if n > 0 else 0\n",
            ),
            (
                "go",
                "package p\nfunc f(t, n int) int {\n switch {\n case n == 0:\n  return 0\n }\n return t / n\n}",
            ),
        ] {
            assert!(matches!(zero_reaches(lang, src), Reach::No(_)), "{src}");
        }
        assert_eq!(
            zero_reaches(
                "rust",
                "fn f(t: u32, n: u32) -> bool { t == 0 && t / n > 1 }"
            ),
            Reach::Yes
        );
    }

    #[test]
    fn values_flow_through_locals_clamps_and_payload_bindings() {
        let (reach, ops) = probe(
            "rust",
            "fn f(t: u32, n: u32) -> u32 { let d = n.max(1); t / d }",
            "/",
            &[("n", ZERO)],
        );
        assert_eq!(reach, Reach::Yes);
        assert_eq!(ops.unwrap().1, Val::Num(1.0, Num::Uint));
        let (reach, ops) = probe(
            "rust",
            "fn f(t: u32, n: Option<u32>) -> Option<u32> { n.map(|d| t / d) }",
            "/",
            &[("n", ZERO)],
        );
        assert_eq!((reach, ops.unwrap().1), (Reach::Yes, ZERO));
        let (reach, ops) = probe(
            "python",
            "def f(xs):\n    count = len(xs)\n    return sum(xs) / count\n",
            "/",
            &[("xs", Val::Empty)],
        );
        assert_eq!(
            (reach, ops.unwrap().1),
            (Reach::Yes, Val::Num(0.0, Num::Int))
        );
        assert!(matches!(
            probe(
                "python",
                "def f(xs):\n    for x in xs:\n        y = x / len(xs)\n",
                "/",
                &[("xs", Val::Empty)]
            )
            .0,
            Reach::No(_)
        ));
    }

    #[test]
    fn asserts_and_let_else_are_path_conditions() {
        assert!(matches!(
            zero_reaches(
                "rust",
                "fn f(t: u32, n: u32) -> u32 { assert!(n > 0, \"n\"); t / n }"
            ),
            Reach::No(_)
        ));
        assert!(matches!(
            zero_reaches("python", "def f(t, n):\n    assert n\n    return t / n\n"),
            Reach::No(_)
        ));
        let (reach, _) = probe(
            "rust",
            "fn f(t: u32, n: Option<u32>) -> u32 { let Some(d) = n else { return 0; }; if d == 0 { return 0; } t / d }",
            "/",
            &[("n", ZERO)],
        );
        assert!(matches!(reach, Reach::No(_)));
    }

    #[test]
    fn nan_follows_ieee_semantics() {
        let nan = Val::Num(f64::NAN, Num::Real);
        let env: Env<'_> = [("x", nan)].into_iter().collect();
        let file = SourceFile {
            rel_path: "m".into(),
            lang: "rust",
            lines: vec!["fn f(x: f64) { x.clamp(0.0, 1.0); x.max(0.0); }".into()],
        };
        let text = file.lines.join("\n");
        let m = Module::build(&file, &text).unwrap();
        let body = m.funcs[0].body;
        let semi = (body.0..body.1).find(|&i| m.text(i) == ";").unwrap();
        let clamped = Eval::new(&m, &env).range(body.0, semi);
        assert!(matches!(clamped, Val::Num(n, _) if n.is_nan()));
        let maxed = Eval::new(&m, &env).range(semi + 1, body.1 - 1);
        assert_eq!(maxed, Val::Num(0.0, Num::Real));
    }
}
