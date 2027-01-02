//! Deterministic proof obligations with counterexample witnesses.
//!
//! Each obligation ends in one of three states. `Proved` carries a witness that was replayed to
//! the violated precondition. `Discharged` means every witness of the bounded model class is
//! excluded by a guard or by all in-repository callers. `Open` means the code in between is not
//! modelled. No finite rule set can decide every semantic bug (Rice), so the third state is part of
//! the contract rather than a rounding error.
//!
//! `Proved` is a statement about code, not about intent. Whether a caller may pass the witness is
//! specified outside the code, so a reader or a model still has to answer that one question.
//! Known gaps: early returns inside macros (`try_opt!(x.checked_div(n))`), values returned by local
//! helpers, and mutations that change nothing on the default value (`[].sort()`).

mod arithmetic;
pub(crate) use arithmetic::contracts as arithmetic_contracts;
mod concat;
mod hoare;
pub use hoare::math_lift;
pub(crate) use hoare::shape;
#[cfg(test)]
mod corpus;
#[cfg(test)]
mod integration;
mod laws;
pub(crate) mod lex;
mod module;
mod par;
mod replay;
pub mod rx;

use std::cell::Cell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;
use std::time::Instant;

use crate::slicer::SourceFile;
use crate::symbolic::lex::{Kind, Lang, close_of, unescape};
use crate::symbolic::module::{Func, Module, Ty, split_commas};
use crate::symbolic::replay::{Env, Eval, Num, Reach, Val, replay};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Law {
    RegexAnchor,
    KeyInjectivity,
    PathPrefix,
    NanOrder,
    FiniteResult,
    Utf8Slice,
    ZeroDivisor,
    UnsignedUnderflow,
    MutableDefault,
    PrototypeKey,
    NilMapWrite,
    SiblingSafeguard,
}

impl Law {
    pub fn id(self) -> &'static str {
        match self {
            Self::RegexAnchor => "L1-regex-anchor",
            Self::KeyInjectivity => "L2-key-injectivity",
            Self::PathPrefix => "L3-path-prefix",
            Self::NanOrder => "L4-nan-order",
            Self::FiniteResult => "L4-finite-result",
            Self::Utf8Slice => "L5-utf8-slice",
            Self::ZeroDivisor => "L5-zero-divisor",
            Self::UnsignedUnderflow => "L5-unsigned-underflow",
            Self::MutableDefault => "L5-mutable-default",
            Self::PrototypeKey => "L5-prototype-key",
            Self::NilMapWrite => "L5-nil-map-write",
            Self::SiblingSafeguard => "L6-sibling-safeguard",
        }
    }

    pub fn category(self) -> &'static str {
        match self {
            Self::RegexAnchor => "parsing",
            Self::KeyInjectivity | Self::PathPrefix | Self::PrototypeKey => "logic",
            Self::NanOrder
            | Self::FiniteResult
            | Self::ZeroDivisor
            | Self::UnsignedUnderflow
            | Self::NilMapWrite => "panic",
            Self::Utf8Slice => "utf8_slice",
            Self::MutableDefault => "data_loss",
            Self::SiblingSafeguard => "encoding",
        }
    }

    /// The precondition the code needs, in the notation used by prompts and reports.
    pub fn precondition(self) -> &'static str {
        match self {
            Self::RegexAnchor => "L(^a|b) = L(^(a|b))",
            Self::KeyInjectivity => "(a,b) != (a',b') => enc(a,b) != enc(a',b')",
            Self::PathPrefix => "str_prefix(base,t) => component_prefix(base,t)",
            Self::NanOrder => "!is_nan(x) at x.partial_cmp(y).unwrap()",
            Self::FiniteResult => "the asserted finite-result predicate evaluates to true",
            Self::Utf8Slice => "i <= len(s) && is_char_boundary(s,i) at s[..i]",
            Self::ZeroDivisor => "d != 0 at n/d",
            Self::UnsignedUnderflow => "a >= b at a-b over unsigned",
            Self::MutableDefault => "default value is not shared between calls",
            Self::PrototypeKey => "k not in Object.prototype at obj[k]",
            Self::NilMapWrite => "m != nil at m[k]=v",
            Self::SiblingSafeguard => "escape(p) wherever a sibling builder escapes it",
        }
    }

    /// Vocabulary that ties a free-text claim to this law.
    fn vocabulary(self) -> &'static [&'static str] {
        match self {
            Self::RegexAnchor => &["regex", "anchor", "alternation", "regular expression"],
            Self::KeyInjectivity => &[
                "collision",
                "collide",
                "composite key",
                "delimiter",
                "injective",
            ],
            Self::PathPrefix => &[
                "prefix",
                "traversal",
                "containment",
                "startswith",
                "starts_with",
            ],
            Self::NanOrder => &["nan", "partial_cmp"],
            Self::FiniteResult => &["nan", "clamp", "finite"],
            Self::Utf8Slice => &[
                "utf8",
                "utf-8",
                "char boundary",
                "multibyte",
                "multi-byte",
                "byte index",
            ],
            Self::ZeroDivisor => &[
                "division by zero",
                "divide by zero",
                "zerodivision",
                "divisor",
                "modulo",
            ],
            Self::UnsignedUnderflow => &["underflow", "subtract"],
            Self::MutableDefault => &["mutable default", "default argument", "shared default"],
            Self::PrototypeKey => &["prototype", "__proto__", "constructor", "hasown"],
            Self::NilMapWrite => &["nil map", "nil-map"],
            Self::SiblingSafeguard => &["escape", "encod", "unescaped", "injection"],
        }
    }

    pub fn matches_claim(self, claim: &str) -> bool {
        let claim = claim.to_lowercase();
        self.vocabulary().iter().any(|w| claim.contains(w))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Status {
    Discharged,
    Open,
    Proved,
}

impl Status {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Proved => "PROVED",
            Self::Open => "OPEN",
            Self::Discharged => "DISCHARGED",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Obligation {
    pub law: Law,
    pub status: Status,
    pub file: String,
    /// One-based.
    pub line: usize,
    pub symbol: String,
    pub witness: String,
    pub reason: String,
}

/// Result of replaying one witness inside one function.
#[derive(Clone, Debug, PartialEq)]
pub enum Local {
    Hit,
    Safe(String),
    Open,
    /// The witness does not influence this site.
    Unrelated,
}

pub type Outcome = (Status, String);

pub fn stronger(best: Option<Outcome>, next: Option<Outcome>) -> Option<Outcome> {
    match (best, next) {
        (Some(a), Some(b)) => Some(if b.0 > a.0 { b } else { a }),
        (a, b) => a.or(b),
    }
}

pub struct Program<'a> {
    source_bytes: usize,
    pub modules: Vec<Module<'a>>,
    /// Innermost function of every token.
    inner: Vec<Vec<Option<u32>>>,
    /// Name -> call sites as `(module, token)`.
    calls: HashMap<&'a str, Vec<(usize, usize)>>,
    /// Name -> number of functions with that name.
    names: HashMap<&'a str, usize>,
}

enum Caller {
    Hit(String),
    Safe,
    Open,
}

const MAX_CALLERS: usize = 24;
const MAX_DEPTH: usize = 3;
/// Replays spent on the callers of one site. Chains multiply, so without a cap the cost is
/// exponential in the depth; running out leaves the obligation open, never decided.
const MAX_REPLAYS: u32 = 256;

struct Search {
    depth: usize,
    fuel: Rc<Cell<u32>>,
}

impl Default for Search {
    fn default() -> Self {
        Self {
            depth: 0,
            fuel: Rc::new(Cell::new(MAX_REPLAYS)),
        }
    }
}

impl Search {
    fn deeper(&self) -> Self {
        Self {
            depth: self.depth + 1,
            fuel: Rc::clone(&self.fuel),
        }
    }

    fn spend(&self) -> bool {
        // deepbug-invariant: 0 < left -> left - 1 < left
        let left = self.fuel.get();
        self.fuel.set(left.saturating_sub(1));
        left > 0
    }
}

impl<'a> Program<'a> {
    pub fn build(files: &'a [SourceFile], texts: &'a [String]) -> Self {
        let source_bytes = texts.iter().map(String::len).sum();
        let modules: Vec<Module<'a>> =
            crate::symbolic::par::map(files.len().min(texts.len()), source_bytes, |i| {
                Module::build(&files[i], &texts[i])
            })
            .into_iter()
            .flatten()
            .collect();
        let mut calls: HashMap<&'a str, Vec<(usize, usize)>> = HashMap::new();
        let mut names: HashMap<&'a str, usize> = HashMap::new();
        for m in &modules {
            for f in &m.funcs {
                *names.entry(f.name).or_default() += 1;
            }
        }
        let mut inner = Vec::with_capacity(modules.len());
        for (mi, m) in modules.iter().enumerate() {
            let mut owner = vec![None; m.toks.len()];
            let mut order: Vec<usize> = (0..m.funcs.len()).collect();
            order.sort_by_key(|&f| std::cmp::Reverse(m.funcs[f].body.1 - m.funcs[f].body.0));
            for f in order {
                let (lo, hi) = m.funcs[f].body;
                owner[lo..hi].fill(u32::try_from(f).ok());
            }
            inner.push(owner);
            for (i, t) in m.toks.iter().enumerate() {
                if t.is_ident() && names.contains_key(t.text) && call_open(m, i).is_some() {
                    calls.entry(t.text).or_default().push((mi, i));
                }
            }
        }
        for (mi, m) in modules.iter().enumerate() {
            for f in &m.funcs {
                if let Some(sites) = calls.get_mut(f.name) {
                    sites.retain(|s| *s != (mi, f.sig));
                }
            }
        }
        Self {
            source_bytes,
            modules,
            inner,
            calls,
            names,
        }
    }

    pub fn func_at(&self, module: usize, tok: usize) -> Option<usize> {
        self.inner[module]
            .get(tok)
            .copied()
            .flatten()
            .map(|f| f as usize)
    }

    pub fn defines(&self, name: &str) -> bool {
        self.names.contains_key(name)
    }

    pub fn call_count(&self, name: &str) -> usize {
        self.calls.get(name).map_or(0, Vec::len)
    }

    /// Call sites, or `None` when the name is shared and calls cannot be attributed.
    pub fn callers(&self, module: usize, func: usize) -> Option<Vec<(usize, usize)>> {
        let f = &self.modules[module].funcs[func];
        if self.names.get(f.name).copied().unwrap_or(0) > 1 {
            return None;
        }
        let lang = self.modules[module].lang;
        Some(
            self.calls
                .get(f.name)
                .into_iter()
                .flatten()
                .copied()
                .filter(|&(m, i)| self.modules[m].lang == lang && !(m == module && f.contains(i)))
                .take(MAX_CALLERS + 1)
                .collect(),
        )
    }

    /// Decide a witness for `func`, first locally and then through its callers.
    ///
    /// Calls inside the repository outrank the signature: a public function counts as an entry
    /// point only when nothing here calls it. `strict` laws also need the calls to be attributable,
    /// because a shared name hides callers that may exclude the witness.
    pub fn settle(
        &self,
        at: (usize, usize),
        env: &Env<'a>,
        strict: bool,
        run: &dyn Fn(&Env<'a>) -> Local,
    ) -> Option<Outcome> {
        self.settle_flags(at, env, strict, run, &Search::default())
    }

    fn settle_flags(
        &self,
        at: (usize, usize),
        env: &Env<'a>,
        strict: bool,
        run: &dyn Fn(&Env<'a>) -> Local,
        search: &Search,
    ) -> Option<Outcome> {
        // A free boolean gets one value for the entire execution. Treating
        // each guard independently would permit x && !x to reach the site.
        let f = &self.modules[at.0].funcs[at.1];
        let flags: Vec<_> = f
            .params
            .iter()
            .filter(|p| p.class == Ty::Bool && !p.optional && !env.contains_key(p.name))
            .map(|p| p.name)
            .collect();
        if flags.is_empty() {
            return self.settle_within(at, env, strict, run, search);
        }
        if flags.len() > 4 {
            return Some((Status::Open, "boolean path budget exhausted".into()));
        }
        let mut best = None;
        for bits in 0..(1 << flags.len()) {
            let mut assignment = env.clone();
            for (index, &flag) in flags.iter().enumerate() {
                assignment.insert(flag, Val::Bool(bits & (1 << index) != 0));
            }
            let mut outcome = self.settle_within(at, &assignment, strict, run, search);
            if let Some((Status::Proved, reason)) = &mut outcome {
                for flag in &flags {
                    reason.push_str(&format!(", {flag}={}", show(&assignment[flag])));
                }
                return outcome;
            }
            best = stronger(best, outcome);
        }
        best
    }

    fn settle_within(
        &self,
        at: (usize, usize),
        env: &Env<'a>,
        strict: bool,
        run: &dyn Fn(&Env<'a>) -> Local,
        search: &Search,
    ) -> Option<Outcome> {
        match run(env) {
            Local::Unrelated => return None,
            Local::Safe(reason) => return Some((Status::Discharged, reason)),
            Local::Open => {
                return Some((
                    Status::Open,
                    "a condition on the witness goes through code outside the model".into(),
                ));
            }
            Local::Hit => {}
        }
        let m = &self.modules[at.0];
        let f = &m.funcs[at.1];
        if strict && documents_precondition(&m.doc_of(f)) {
            return Some((
                Status::Discharged,
                "the function documents this precondition".into(),
            ));
        }
        let attributed = self.callers(at.0, at.1);
        let entry = f.public
            && match &attributed {
                Some(sites) => sites.is_empty(),
                None => !strict,
            };
        let callers = attributed.unwrap_or_default();
        let mut open = callers.len() > MAX_CALLERS;
        for &(cm, tok) in callers.iter().take(MAX_CALLERS) {
            match self.caller(at, (cm, tok), env, run, search) {
                Caller::Hit(chain) => return Some((Status::Proved, chain)),
                Caller::Safe => {}
                Caller::Open => open = true,
            }
        }
        if !callers.is_empty() && !open {
            return Some((
                Status::Discharged,
                format!(
                    "all {} in-repository callers exclude the witness",
                    callers.len()
                ),
            ));
        }
        Some(if entry {
            (
                Status::Proved,
                format!("entry point `{}` accepts the witness", f.name),
            )
        } else {
            (
                Status::Open,
                "no caller in the repository provably passes the witness".into(),
            )
        })
    }

    /// Replay an entire tuple as a unit. Two independent single-argument hits
    /// cannot establish an encoding collision (the caller may bind both to x).
    fn tuple_reaches(
        &self,
        at: (usize, usize),
        site: usize,
        values: &Env<'a>,
        search: &Search,
    ) -> Outcome {
        let m = &self.modules[at.0];
        let f = &m.funcs[at.1];
        let open = || {
            (
                Status::Open,
                "cannot establish joint input reachability".into(),
            )
        };
        if !search.spend() || search.depth > MAX_DEPTH {
            return open();
        }
        let arrival = replay(m, f.body, site, values.clone());
        match arrival.reach {
            Reach::No(line) => {
                return (
                    Status::Discharged,
                    format!("tuple blocked at {}:L{}", m.rel, line + 1),
                );
            }
            Reach::Unknown => return open(),
            Reach::Yes => {}
        }
        if !values.iter().all(|(k, v)| arrival.env.get(k) == Some(v)) {
            return open();
        }
        let Some(calls) = self.callers(at.0, at.1) else {
            return open();
        };
        if calls.is_empty() && f.public {
            return (
                Status::Proved,
                format!("entry {} accepts the tuple", f.name),
            );
        }
        for (mi, tok) in calls.into_iter().take(MAX_CALLERS) {
            let caller = &self.modules[mi];
            let (Some(fi), Some((start, end))) = (self.func_at(mi, tok), call_open(caller, tok))
            else {
                continue;
            };
            let args = split_commas(&caller.toks, start + 1, end - 1, false);
            let skip_self = usize::from(f.has_receiver && caller.text(tok.wrapping_sub(1)) != ".");
            let pos_args = args.get(skip_self..).unwrap_or(&[]);
            let mut forwarded = Env::new();
            for (p, &(a, b)) in f.params.iter().zip(pos_args) {
                if let Some(v) = values.get(p.name)
                    && b == a + 1
                    && let Some(name) = caller.ident(a)
                    && caller.funcs[fi]
                        .params
                        .iter()
                        .any(|q| q.name == name && accepts(q.class, v))
                {
                    forwarded.insert(name, v.clone());
                }
            }
            if forwarded.len() == values.len() {
                let (status, reason) =
                    self.tuple_reaches((mi, fi), tok, &forwarded, &search.deeper());
                if status == Status::Proved {
                    return (
                        status,
                        format!("{reason} via {}:L{}", caller.rel, caller.toks[tok].line + 1),
                    );
                }
            }
        }
        open()
    }

    /// One argument-to-parameter map for both evaluation and identity checks.
    fn arguments(
        &self,
        callee: (usize, usize),
        call: (usize, usize),
    ) -> Vec<Option<(usize, usize)>> {
        let cm = &self.modules[call.0];
        let f = &self.modules[callee.0].funcs[callee.1];
        let Some((open, close)) = call_open(cm, call.1) else {
            return Vec::new();
        };
        let args = split_commas(&cm.toks, open + 1, close - 1, false);
        let skip_self = usize::from(f.has_receiver && cm.text(call.1.wrapping_sub(1)) != ".");
        f.params
            .iter()
            .enumerate()
            .map(|(j, p)| {
                if cm.lang == Lang::Python
                    && let Some(&(a, b)) = args
                        .iter()
                        .find(|(a, _)| cm.text(*a) == p.name && cm.text(a + 1) == "=")
                {
                    return Some((a + 2, b));
                }
                args.get(j + skip_self)
                    .copied()
                    .filter(|(a, _)| cm.lang != Lang::Python || cm.text(a + 1) != "=")
            })
            .collect()
    }

    /// Arguments execute before the callee. A Rust `?` in any argument
    /// can prevent the call, including when that argument is unused.
    fn run_call(
        &self,
        callee: (usize, usize),
        call: (usize, usize),
        env: &Env<'a>,
        run: &dyn Fn(&Env<'a>) -> Local,
    ) -> Local {
        let cm = &self.modules[call.0];
        let f = &self.modules[callee.0].funcs[callee.1];
        let params = self
            .func_at(call.0, call.1)
            .map_or(&[][..], |i| cm.funcs[i].params.as_slice());
        let mut out = Env::new();
        let args = self.arguments(callee, call);
        if args.len() != f.params.len() {
            return Local::Open;
        }
        for (p, arg) in f.params.iter().zip(args) {
            let value = match arg {
                Some((a, b)) => {
                    let mut eval = Eval::new(cm, env, params);
                    let value = eval.range(a, b);
                    match eval.try_flow {
                        replay::TryFlow::Return => {
                            return Local::Safe("argument returned early".into());
                        }
                        replay::TryFlow::Unknown => return Local::Open,
                        replay::TryFlow::Continue => value,
                    }
                }
                None => match p.default {
                    // Python defaults run in module scope. A Web default
                    // can read earlier arguments already bound in this call.
                    Some((a, b)) if cm.lang == Lang::Python => {
                        Eval::new(&self.modules[callee.0], &Env::new(), &[]).range(a, b)
                    }
                    Some((a, b)) => Eval::new(&self.modules[callee.0], &out, &f.params).range(a, b),
                    None if p.optional => Val::Nil,
                    None => Val::Tainted,
                },
            };
            if !p.name.is_empty() {
                out.insert(p.name, value);
            }
        }
        run(&out)
    }

    fn caller(
        &self,
        callee: (usize, usize),
        call: (usize, usize),
        seen: &Env<'a>,
        run: &dyn Fn(&Env<'a>) -> Local,
        search: &Search,
    ) -> Caller {
        let cm = &self.modules[call.0];
        let at = format!("{}:L{}", cm.rel, cm.toks[call.1].line + 1);
        let Some(gi) = self.func_at(call.0, call.1) else {
            return match self.run_call(callee, call, &Env::new(), run) {
                Local::Hit => Caller::Hit(format!("called with the witness at {at}")),
                Local::Safe(_) => Caller::Safe,
                _ => Caller::Open,
            };
        };
        let g = &cm.funcs[gi];
        let resolve = |arrival: &replay::Arrival<'a>| -> Local {
            match arrival.reach {
                Reach::No(line) => Local::Safe(format!("guard at {}:L{}", cm.rel, line + 1)),
                Reach::Unknown => Local::Open,
                Reach::Yes => match self.run_call(callee, call, &arrival.env, run) {
                    Local::Safe(_) if arrival.existential => Local::Open,
                    other => other,
                },
            }
        };
        let through = |env: &Env<'a>| resolve(&replay(cm, g.body, call.1, env.clone()));
        let unconstrained = replay(cm, g.body, call.1, Env::new());
        match resolve(&unconstrained) {
            Local::Hit => {
                if search.depth >= MAX_DEPTH || !search.spend() {
                    return Caller::Open;
                }
                let next = search.deeper();
                return match self.settle_flags((call.0, gi), &Env::new(), true, &through, &next) {
                    Some((Status::Proved, chain)) => {
                        Caller::Hit(format!("{chain}, called with the witness at {at}"))
                    }
                    _ => Caller::Open,
                };
            }
            Local::Safe(_) => return Caller::Safe,
            _ => {}
        }
        // Only a bare, unmodified parameter has the same preimage as the
        // callee witness. A local write (even a Free shadow) invalidates it.
        if unconstrained.reach == Reach::Yes && !unconstrained.existential {
            let f = &self.modules[callee.0].funcs[callee.1];
            for (p, arg) in f.params.iter().zip(self.arguments(callee, call)) {
                if let Some((a, b)) = arg
                    && b == a + 1
                    && let Some(name) = cm.ident(a)
                    && let Some(w) = seen.get(p.name)
                    && g.params
                        .iter()
                        .any(|q| q.name == name && accepts(q.class, w) && in_range(q, w))
                    && !unconstrained.env.contains_key(name)
                    && search.spend()
                    && matches!(
                        replay(cm, g.body, call.1, witness_env(g, name, w)).reach,
                        Reach::No(_)
                    )
                {
                    return Caller::Safe;
                }
            }
        }
        // Probes are existential only. Exhausting them never proves safety.
        for p in g.params.iter().filter(|p| !p.name.is_empty()) {
            // The callee's own witness is the first value worth forwarding.
            let mut bindings: Vec<_> = seen.iter().collect();
            bindings.sort_unstable_by_key(|(name, _)| **name);
            let forwarded = bindings
                .into_iter()
                .map(|(_, v)| v)
                .filter(|v| accepts(p.class, v))
                .cloned();
            for w in forwarded
                .chain(parameter_witnesses(cm, g, p))
                .filter(|w| in_range(p, w))
            {
                if !search.spend() {
                    return Caller::Open;
                }
                let env = witness_env(g, p.name, &w);
                if through(&env) == Local::Hit
                    && search.depth < MAX_DEPTH
                    && let Some((Status::Proved, chain)) =
                        self.settle_flags((call.0, gi), &env, true, &through, &search.deeper())
                {
                    return Caller::Hit(format!(
                        "{chain}, {}={} passed on at {at}",
                        p.name,
                        show(&w)
                    ));
                }
            }
        }
        Caller::Open
    }
}

/// Parenthesised argument list of a call whose name is token `i`.
pub fn call_open(m: &Module<'_>, i: usize) -> Option<(usize, usize)> {
    let mut open = i + 1;
    if m.text(open) == "::" && m.text(open + 1) == "<" {
        open = (open..(open + 40).min(m.toks.len())).find(|&k| m.text(k) == "(")?;
    }
    if m.text(open) != "("
        || matches!(
            m.text(i.wrapping_sub(1)),
            "fn" | "def" | "func" | "function"
        )
    {
        return None;
    }
    close_of(&m.toks, open).map(|close| (open, close))
}

fn documents_precondition(doc: &str) -> bool {
    [
        "# panics",
        "panics if",
        "panics when",
        "must not be empty",
        "must be non-empty",
        "must not be nil",
        "must be non-nil",
        "must be non-zero",
        "must be nonzero",
        "must be positive",
        "must not be zero",
        "must be ascii",
        "must be greater than",
        "must be at least",
        "caller must",
        "callers must",
    ]
    .iter()
    .any(|w| doc.contains(w))
}

/// Witness for `name` alone (never pin unrelated `Ty::Uint` parameters to arbitrary constants,
/// which would allow guards on unrelated params like `if n == 1` to falsely `DISCHARGE` real bugs).
pub fn witness_env<'a>(_f: &Func<'a>, name: &'a str, w: &Val) -> Env<'a> {
    let mut env = Env::new();
    env.insert(name, w.clone());
    env
}

fn accepts(class: Ty, v: &Val) -> bool {
    match v {
        Val::Str(_) => matches!(class, Ty::Str | Ty::Untyped),
        Val::Num(_, Num::Real) => matches!(class, Ty::Float | Ty::Untyped),
        Val::Num(..) => matches!(class, Ty::Uint | Ty::Int | Ty::Untyped),
        Val::Empty => matches!(class, Ty::Seq | Ty::StrSeq | Ty::FloatSeq | Ty::Untyped),
        Val::EmptyMap => matches!(class, Ty::Map | Ty::Untyped),
        Val::Nil => class == Ty::Map,
        _ => false,
    }
}

fn in_range(p: &module::Param<'_>, w: &Val) -> bool {
    match (arithmetic::max_value(&p.ty), w) {
        (Some(upper), Val::Num(n, _)) => *n >= 0.0 && *n <= upper as f64,
        _ => true,
    }
}

/// Integer probes must belong to the declared type, including narrow inputs.
fn parameter_witnesses(m: &Module<'_>, f: &Func<'_>, p: &module::Param<'_>) -> Vec<Val> {
    let mut cases = witnesses(m, f, p.class);
    if let Some(max) = arithmetic::max_value(&p.ty) {
        for v in &mut cases {
            if !in_range(p, v) {
                *v = Val::Num(max as f64, Num::Uint);
            }
        }
    }
    cases
}

/// Bounded model class for a parameter type.
pub fn witnesses(m: &Module<'_>, f: &Func<'_>, class: Ty) -> Vec<Val> {
    match class {
        Ty::Uint => vec![Val::Num(0.0, Num::Uint), Val::Num(1e9, Num::Uint)],
        Ty::Int => vec![Val::Num(0.0, Num::Int)],
        Ty::Float => vec![Val::Num(f64::NAN, Num::Real)],
        Ty::Seq | Ty::StrSeq | Ty::FloatSeq => vec![Val::Empty],
        Ty::Map if m.lang == Lang::Go => vec![Val::Nil],
        Ty::Map => vec![Val::EmptyMap],
        Ty::Str if m.lang == Lang::Rust => utf8_witnesses(m, f),
        Ty::Str => vec![Val::Str(String::new())],
        Ty::Untyped if m.lang == Lang::Python => vec![Val::Empty],
        _ => Vec::new(),
    }
}

/// Strings whose character boundaries miss every odd or every even offset, plus variants that
/// carry the literals the function tests for, so that prefix checks do not hide a boundary bug.
fn utf8_witnesses(m: &Module<'_>, f: &Func<'_>) -> Vec<Val> {
    let wide = "é".repeat(120);
    let mut seen: HashSet<String> = HashSet::new();
    let mut out = Vec::new();
    let mut push = |s: String| {
        if seen.insert(s.clone()) {
            out.push(s);
        }
    };
    for s in [
        String::new(),
        "é".to_string(),
        "aé".to_string(),
        "éa".to_string(),
        wide.clone(),
        format!("a{wide}"),
        format!("{wide}a"),
    ] {
        push(s);
    }
    let mut literals = 0;
    let mut bounds = 0;
    for t in &m.toks[f.body.0..f.body.1] {
        if literals < 4
            && matches!(t.kind, Kind::Str | Kind::Char)
            && (1..=16).contains(&t.text.len())
        {
            let lit = unescape(t);
            if !lit.contains('{') {
                push(format!("{lit}éé"));
                push(format!("a{lit}éé"));
                literals += 1;
            }
        }
        if bounds < 4 {
            let bound = match t.kind {
                Kind::Num => crate::symbolic::module::parse_num(t.text, m.lang),
                Kind::Ident => m.consts.get(t.text).copied().and_then(|c| c.as_f64()),
                _ => None,
            };
            if let Some(n) = bound.filter(|n| (200.0..200_000.0).contains(n)) {
                push(format!("{}éééé", "a".repeat(n as usize - 1)));
                bounds += 1;
            }
        }
    }
    out.into_iter().map(Val::Str).collect()
}

pub fn show(v: &Val) -> String {
    match v {
        Val::Num(n, _) if n.is_nan() => "NaN".into(),
        Val::Num(n, _) => format!("{n}"),
        Val::Str(s) if s.chars().count() > 12 => {
            let head: String = s.chars().take(6).collect();
            format!("\"{head}..\" ({} bytes)", s.len())
        }
        Val::Str(s) => format!("{s:?}"),
        Val::Bool(b) => b.to_string(),
        Val::Empty => "[]".into(),
        Val::EmptyMap => "{}".into(),
        Val::Nil => "nil".into(),
        Val::Tainted | Val::Free => "?".into(),
    }
}

#[derive(Clone, Debug, Default)]
pub struct Report {
    pub files: usize,
    pub functions: usize,
    pub obligations: Vec<Obligation>,
    pub micros: u128,
}

impl Report {
    pub fn count(&self, status: Status) -> usize {
        self.obligations
            .iter()
            .filter(|o| o.status == status)
            .count()
    }

    /// Obligation of any status near a claimed defect, if the claim is about the same law.
    pub fn for_claim(&self, file: &str, line: usize, claim: &str) -> Option<&Obligation> {
        let file = file.replace('\\', "/");
        self.obligations
            .iter()
            .filter(|o| o.file == file && o.line.abs_diff(line) <= 3 && o.law.matches_claim(claim))
            .max_by_key(|o| (o.status, std::cmp::Reverse(o.line.abs_diff(line))))
    }
}

pub fn prove_sources(files: &[SourceFile]) -> Report {
    let started = Instant::now();
    let texts: Vec<String> = files.iter().map(|f| f.lines.join("\n")).collect();
    let program = Program::build(files, &texts);
    let mut report = prove_program(&program);
    report.files = files.len();
    report.micros = started.elapsed().as_micros();
    report
}

pub fn prove_program(program: &Program<'_>) -> Report {
    let started = Instant::now();
    let mut best: BTreeMap<(String, usize, Law), Obligation> = BTreeMap::new();
    for o in laws::run(program) {
        let key = (o.file.clone(), o.line, o.law);
        match best.get(&key) {
            Some(old) if old.status >= o.status => {}
            _ => {
                best.insert(key, o);
            }
        }
    }
    let mut obligations: Vec<Obligation> = best.into_values().collect();
    obligations.sort_by_key(|o| std::cmp::Reverse(o.status));
    Report {
        files: program.modules.len(),
        functions: program.modules.iter().map(|m| m.funcs.len()).sum(),
        obligations,
        micros: started.elapsed().as_micros(),
    }
}
