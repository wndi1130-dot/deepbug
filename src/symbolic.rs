//! Deterministic proof obligations with counterexample witnesses.
//!
//! Each obligation ends in one of three states. `Proved` carries a witness that was replayed to
//! the violated precondition, and the witness decides every branch on the way by value.
//! `Discharged` means no value can violate the precondition: the code has the structure that rules
//! it out, or every violating value was followed and is excluded by a guard or by all callers. A
//! sample of values never discharges anything. `Open` means the code in between is not
//! modelled. No finite rule set can decide every semantic bug (Rice), so the third state is part of
//! the contract rather than a rounding error.
//!
//! `Proved` is a statement about code, not about intent. Whether a caller may pass the witness is
//! specified outside the code, so a reader or a model still has to answer that one question.
//! Known gaps: early returns inside macros (`try_opt!(x.checked_div(n))`), values returned by local
//! helpers, and mutations that change nothing on the default value (`[].sort()`). A call outside the
//! repository is taken to return when its result is used.

mod arithmetic;
pub(crate) use arithmetic::contracts as arithmetic_contracts;
mod comparator;
mod concat;
mod hoare;
pub use hoare::math_lift;
pub(crate) use hoare::shape;
#[cfg(test)]
mod corpus;
mod defaults;
mod eval;
mod facts;
#[cfg(test)]
mod integration;
mod laws;
pub(crate) mod lex;
mod module;
mod par;
#[cfg(test)]
mod pass10;
#[cfg(test)]
mod pass11;
#[cfg(test)]
mod pass15;
mod paths;
mod position;
mod replay;
pub mod rx;
mod scan;
mod term;

use std::cell::Cell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
use std::time::Instant;

use crate::slicer::SourceFile;
use crate::symbolic::facts::Facts;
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

    /// A violation fails at the site, so a handler around it can still turn it into a result.
    pub fn raises(self) -> bool {
        matches!(self.category(), "panic" | "utf8_slice")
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

/// How much of the program the sources show.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Coverage {
    Repository,
    /// One file. Code that is not shown may call any of its functions.
    SingleFile,
}

pub struct Program<'a> {
    source_bytes: usize,
    pub modules: Vec<Module<'a>>,
    coverage: Coverage,
    /// Innermost function of every token.
    inner: Vec<Vec<Option<u32>>>,
    /// Name -> call sites as `(module, token)`.
    calls: HashMap<&'a str, Vec<(usize, usize)>>,
    /// Name -> number of functions with that name.
    names: HashMap<&'a str, usize>,
    /// Functions that are also used as values, so that calls may happen anywhere.
    values: HashSet<&'a str>,
}

/// Call sites of one function.
#[derive(Default)]
pub struct Callers {
    /// Calls from other functions or from module scope.
    pub sites: Vec<(usize, usize)>,
    /// Calls from the function's own body.
    recursive: Vec<(usize, usize)>,
    /// Nobody else can call it: it is private, never used as a value, and no call is ambiguous.
    closed: bool,
}

enum Caller {
    Hit(String),
    /// The call cannot pass a violating value. `universal` means any value, not just the witness.
    Safe {
        universal: bool,
    },
    Open,
}

/// What a witness stands for.
#[derive(Clone, Copy)]
pub struct Claim {
    pub law: Law,
    /// The witness is the only value that violates the precondition, so excluding it excludes every
    /// violation. A mere probe can find a defect but says nothing about the values it skips.
    pub exact: bool,
}

impl Claim {
    pub fn probe(law: Law) -> Self {
        Self { law, exact: false }
    }

    pub fn exact(law: Law) -> Self {
        Self { law, exact: true }
    }
}

const PROBE_ONLY: &str = "no probe violates the precondition, but probes do not cover every value";

/// Combine the outcomes of all values that violate one precondition. The claim is discharged only
/// when every single one is.
pub fn every(outcomes: impl IntoIterator<Item = Option<Outcome>>) -> Option<Outcome> {
    let outcomes: Vec<_> = outcomes.into_iter().collect();
    let undecided = outcomes.iter().any(Option::is_none);
    let worst = outcomes.into_iter().fold(None, stronger)?;
    Some(match worst {
        (Status::Discharged, _) if undecided => (
            Status::Open,
            "one violating value was not followed to the site".into(),
        ),
        decided => decided,
    })
}

const MAX_CALLERS: usize = 24;
const MAX_DEPTH: usize = 3;
/// Replays spent on the callers of one site. Chains multiply, so without a cap the cost is
/// exponential in the depth; running out leaves the obligation open, never decided.
const MAX_REPLAYS: u32 = 256;
/// Assignments of the remaining inputs tried for one witness.
const MAX_COMPLETIONS: usize = 64;

/// Replays of sampled completions for one site, shared by all its witnesses.
const MAX_SAMPLES: u32 = 256;
/// Completions in a row that leave the path undecided. What blocks them is then not an input.
const MAX_STALLED: usize = 16;

/// What is left of [`MAX_SAMPLES`]. An exhausted budget leaves the obligation open.
pub struct Samples(Cell<u32>);

impl Default for Samples {
    fn default() -> Self {
        Self(Cell::new(MAX_SAMPLES))
    }
}

impl Samples {
    fn spend(&self) -> bool {
        // deepbug-invariant: 0 < left -> left - 1 < left
        let left = self.0.get();
        self.0.set(left.saturating_sub(1));
        left > 0
    }
}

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

/// How an argument list binds one parameter.
#[derive(Clone, Copy)]
pub enum Arg {
    Given((usize, usize)),
    Missing,
    /// A spread argument or a variadic parameter hides the binding.
    Unknown,
}

/// Whether a call by name refers to a given function.
#[derive(PartialEq)]
enum Attribution {
    Direct,
    Ambiguous,
    Unrelated,
}

/// The name at `i` is used as a value: neither called, nor defined, nor imported here.
fn escapes_as_value(m: &Module<'_>, i: usize) -> bool {
    let name = m.text(i);
    if matches!(m.text(i + 1), "(" | "::" | "!")
        || matches!(
            m.text(i.wrapping_sub(1)),
            "fn" | "def" | "func" | "function" | "class" | "struct" | "'"
        )
        || m.funcs.iter().any(|f| f.sig == i)
    {
        return false;
    }
    // A struct field shares no namespace with functions.
    let field = match m.lang {
        Lang::Rust => m.text(i.wrapping_sub(1)) == "." || m.text(i + 1) == ":",
        Lang::Go => m.text(i + 1) == ":",
        _ => false,
    };
    if field {
        return false;
    }
    let start = i.saturating_sub(400);
    let head = (start..i)
        .rev()
        .find(|&k| m.text(k) == ";" || (m.text(k) == "}" && m.text(k + 1) != "from"))
        .map_or(start, |k| k + 1);
    let import = (head..i)
        .take_while(|&k| matches!(m.text(k), "pub" | "use" | "import" | "from"))
        .any(|k| m.text(k) != "pub");
    !import && !name.is_empty()
}

impl<'a> Program<'a> {
    pub fn build(files: &'a [SourceFile], texts: &'a [String]) -> Self {
        let source_bytes = texts.iter().map(String::len).sum();
        let mut modules: Vec<Module<'a>> =
            crate::symbolic::par::map(files.len().min(texts.len()), source_bytes, |i| {
                Module::build(&files[i], &texts[i])
            })
            .into_iter()
            .flatten()
            .collect();
        for lang in [Lang::Rust, Lang::Python, Lang::Web, Lang::Go] {
            let table = Arc::new(scan::halting(&modules, lang));
            for m in modules.iter_mut().filter(|m| m.lang == lang) {
                m.halts = Arc::clone(&table);
            }
        }
        let mut calls: HashMap<&'a str, Vec<(usize, usize)>> = HashMap::new();
        let mut names: HashMap<&'a str, usize> = HashMap::new();
        let mut values: HashSet<&'a str> = HashSet::new();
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
                if !t.is_ident() || !names.contains_key(t.text) {
                    continue;
                }
                if call_open(m, i).is_some() {
                    calls.entry(t.text).or_default().push((mi, i));
                } else if !values.contains(t.text) && escapes_as_value(m, i) {
                    values.insert(t.text);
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
            coverage: Coverage::Repository,
            inner,
            calls,
            names,
            values,
        }
    }

    pub fn func_at(&self, module: usize, tok: usize) -> Option<usize> {
        self.inner[module]
            .get(tok)
            .copied()
            .flatten()
            .map(|f| f as usize)
    }

    /// The failure at `site` may be handled before it leaves the function around it.
    pub fn handled(&self, mi: usize, site: usize) -> bool {
        let m = &self.modules[mi];
        let scope = self
            .func_at(mi, site)
            .map_or((0, m.toks.len()), |f| m.funcs[f].body);
        scan::handled(m, scope, site, &|name| {
            let mut bodies = self
                .modules
                .iter()
                .flat_map(|m| m.funcs.iter().map(move |f| (m, f)))
                .filter(|(_, f)| f.name == name)
                .peekable();
            if bodies.peek().is_none() {
                return !releases(name);
            }
            bodies.any(|(m, f)| (f.body.0..f.body.1).any(|i| m.ident(i) == Some("recover")))
        })
    }

    pub fn defines(&self, name: &str) -> bool {
        self.names.contains_key(name)
    }

    pub fn call_count(&self, name: &str) -> usize {
        self.calls.get(name).map_or(0, Vec::len)
    }

    /// A method is reached through a receiver, a free function is not. A dotted call of a free
    /// function is real only when the receiver is the module that defines it.
    fn attribution(&self, callee: (usize, usize), call: (usize, usize)) -> Attribution {
        let home = &self.modules[callee.0];
        let f = &home.funcs[callee.1];
        let cm = &self.modules[call.0];
        let prev = cm.text(call.1.wrapping_sub(1));
        let receiver = cm.ident(call.1.wrapping_sub(2)).unwrap_or("");
        let dotted = matches!(prev, "." | "?.");
        // Web methods and functions share one representation, and both can be called either way.
        let method = f.has_receiver || (cm.lang == Lang::Web && f.owner.is_some());
        match (dotted, method) {
            (true, true) => Attribution::Direct,
            (true, false) => {
                let stem = home.rel.rsplit('/').next().unwrap_or(home.rel);
                let stem = stem.split('.').next().unwrap_or(stem);
                if cm.lang == Lang::Rust || matches!(receiver, "self" | "this") {
                    Attribution::Unrelated
                } else if receiver == stem && call.0 != callee.0 {
                    Attribution::Direct
                } else {
                    Attribution::Ambiguous
                }
            }
            (false, true) if prev == "::" => Attribution::Direct,
            (false, true) => Attribution::Unrelated,
            (false, false) => Attribution::Direct,
        }
    }

    /// Call sites, or `None` when the name is shared and calls cannot be attributed.
    pub fn callers(&self, module: usize, func: usize) -> Option<Callers> {
        let f = &self.modules[module].funcs[func];
        if self.names.get(f.name).copied().unwrap_or(0) > 1 {
            return None;
        }
        let lang = self.modules[module].lang;
        let mut out = Callers {
            closed: self.coverage == Coverage::Repository
                && !f.public
                && !self.values.contains(f.name),
            ..Callers::default()
        };
        for &(m, i) in self.calls.get(f.name).into_iter().flatten() {
            if self.modules[m].lang != lang {
                continue;
            }
            match self.attribution((module, func), (m, i)) {
                Attribution::Unrelated => {}
                Attribution::Ambiguous => out.closed = false,
                Attribution::Direct if m == module && f.contains(i) => out.recursive.push((m, i)),
                Attribution::Direct => out.sites.push((m, i)),
            }
            if out.sites.len() > MAX_CALLERS {
                break;
            }
        }
        Some(out)
    }

    /// `proved` holds for the arguments of every call there can be.
    pub fn every_call(
        &self,
        at: (usize, usize),
        proved: impl Fn(&Module<'a>, &Func<'a>, usize, &[Arg]) -> bool,
    ) -> bool {
        self.callers(at.0, at.1).is_some_and(|callers| {
            callers.closed
                && callers.sites.len() <= MAX_CALLERS
                && !callers.sites.is_empty()
                && callers.sites.iter().chain(&callers.recursive).all(|&call| {
                    let m = &self.modules[call.0];
                    self.func_at(call.0, call.1)
                        .is_some_and(|g| proved(m, &m.funcs[g], call.1, &self.arguments(at, call)))
                })
        })
    }

    /// Decide a witness for `func`, first locally and then through its callers.
    ///
    /// Calls inside the repository outrank the signature: a public function counts as an entry
    /// point only when nothing here calls it. Strict laws also need the calls to be attributable,
    /// because a shared name hides callers that may exclude the witness.
    pub fn settle(
        &self,
        at: (usize, usize),
        env: &Env<'a>,
        claim: Claim,
        run: &dyn Fn(&Env<'a>) -> Local,
    ) -> Option<Outcome> {
        self.settle_sampling(at, env, claim, run, &Samples::default())
    }

    /// Like [`Self::settle`] for one of many witnesses of a site.
    pub fn settle_sampling(
        &self,
        at: (usize, usize),
        env: &Env<'a>,
        claim: Claim,
        run: &dyn Fn(&Env<'a>) -> Local,
        samples: &Samples,
    ) -> Option<Outcome> {
        self.settle_path(at, env, claim, run, &Search::default(), samples)
    }

    /// An undecided branch leaves the path open, unless values of the remaining inputs decide it.
    /// Every value of every boolean flag is tried, so these cases are exhaustive. The other inputs
    /// are sampled and can only complete a counterexample, which then names all of them.
    fn settle_path(
        &self,
        at: (usize, usize),
        env: &Env<'a>,
        claim: Claim,
        run: &dyn Fn(&Env<'a>) -> Local,
        search: &Search,
        samples: &Samples,
    ) -> Option<Outcome> {
        let local = run(env);
        if local != Local::Open {
            return self.conclude(at, env, claim, local, run, search);
        }
        let m = &self.modules[at.0];
        let f = &m.funcs[at.1];
        let flags: Vec<_> = f
            .params
            .iter()
            .filter(|p| p.class == Ty::Bool && !p.optional && !env.contains_key(p.name))
            .map(|p| p.name)
            .collect();
        let choices = truth_table(&flags);
        let mut blocked = Vec::new();
        for choice in &choices {
            let mut assignment = env.clone();
            assignment.extend(choice.iter().cloned());
            let local = run(&assignment);
            if local == Local::Hit {
                match self.conclude(at, &assignment, claim, local, run, search) {
                    Some((Status::Proved, reason)) => {
                        return Some((Status::Proved, reason + &describe(choice)));
                    }
                    Some((Status::Discharged, reason)) => blocked.push(reason),
                    _ => {}
                }
            } else if let Local::Safe(reason) = local
                && claim.exact
            {
                blocked.push(reason);
            }
        }
        // One excluded case says nothing about the others.
        if !choices.is_empty() && blocked.len() == choices.len() {
            return blocked
                .into_iter()
                .next()
                .map(|reason| (Status::Discharged, reason));
        }
        let mut stalled = 0;
        for choice in completions(m, f, env) {
            if stalled >= MAX_STALLED || !samples.spend() {
                break;
            }
            if search.depth > 0 && !search.spend() {
                break;
            }
            let mut assignment = env.clone();
            assignment.extend(choice.iter().cloned());
            let local = run(&assignment);
            if local != Local::Hit {
                stalled = if local == Local::Open { stalled + 1 } else { 0 };
                continue;
            }
            return match self.conclude(at, &assignment, claim, Local::Hit, run, search) {
                Some((Status::Proved, reason)) => {
                    Some((Status::Proved, reason + &describe(&choice)))
                }
                // Other values of these inputs may still get through.
                _ => Some((Status::Open, "no caller provably passes the witness".into())),
            };
        }
        Some((
            Status::Open,
            "a condition on the witness goes through code outside the model".into(),
        ))
    }

    /// The path inside the function is decided. Ask who can call it with the witness.
    fn conclude(
        &self,
        at: (usize, usize),
        env: &Env<'a>,
        claim: Claim,
        local: Local,
        run: &dyn Fn(&Env<'a>) -> Local,
        search: &Search,
    ) -> Option<Outcome> {
        let open = |reason: &str| Some((Status::Open, reason.to_string()));
        match local {
            Local::Unrelated => return None,
            Local::Safe(reason) if claim.exact => return Some((Status::Discharged, reason)),
            Local::Safe(_) => return open(PROBE_ONLY),
            Local::Open => {
                return open("a condition on the witness goes through code outside the model");
            }
            Local::Hit => {}
        }
        let strict = claim.law != Law::PrototypeKey;
        let m = &self.modules[at.0];
        let f = &m.funcs[at.1];
        if strict && documents_precondition(claim.law, &m.doc_of(f)) {
            return Some((
                Status::Discharged,
                "the function documents this precondition".into(),
            ));
        }
        let attributed = self.callers(at.0, at.1);
        let entry = f.public
            && match &attributed {
                Some(callers) => callers.sites.is_empty(),
                None => !strict,
            };
        let callers = attributed.unwrap_or_default();
        let mut excluded = callers.closed && callers.sites.len() <= MAX_CALLERS;
        for &call in callers.sites.iter().take(MAX_CALLERS) {
            match self.caller(at, call, env, claim, run, search) {
                Caller::Hit(chain) => return Some((Status::Proved, chain)),
                Caller::Safe { universal } => excluded &= universal || claim.exact,
                Caller::Open => excluded = false,
            }
        }
        if excluded && !callers.sites.is_empty() {
            // A recursive call is one more caller. It starts no chain of its own.
            let safe = callers.recursive.iter().all(|&call| {
                match self.caller(at, call, env, claim, run, search) {
                    Caller::Safe { universal } => universal || claim.exact,
                    _ => false,
                }
            });
            if safe {
                return Some((
                    Status::Discharged,
                    format!(
                        "all {} in-repository callers exclude the witness",
                        callers.sites.len()
                    ),
                ));
            }
        }
        if entry {
            return Some((
                Status::Proved,
                format!("entry point `{}` accepts the witness", f.name),
            ));
        }
        open("no caller in the repository provably passes the witness")
    }

    /// Some values of the inputs outside `env` certainly lead to `site` and certainly to none
    /// of `avoid`. Returns them.
    pub fn reaches(
        &self,
        at: (usize, usize),
        site: usize,
        env: &Env<'a>,
        avoid: &[usize],
    ) -> Option<String> {
        let m = &self.modules[at.0];
        let f = &m.funcs[at.1];
        let arrives = |env: &Env<'a>| {
            let reach = |site: usize| replay(m, f.body, site, env.clone()).reach;
            reach(site) == Reach::Yes && avoid.iter().all(|&a| matches!(reach(a), Reach::No(_)))
        };
        if arrives(env) {
            return Some(String::new());
        }
        completions(m, f, env).into_iter().find_map(|choice| {
            let mut assignment = env.clone();
            assignment.extend(choice.iter().cloned());
            arrives(&assignment).then(|| describe(&choice))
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
        let reach = |env: &Env<'a>| {
            let arrival = replay(m, f.body, site, env.clone());
            let intact = values.iter().all(|(k, v)| arrival.env.get(k) == Some(v));
            (arrival.reach, intact)
        };
        match reach(values) {
            (Reach::No(line), _) => {
                return (
                    Status::Open,
                    format!("this tuple is blocked at {}:L{}", m.rel, line + 1),
                );
            }
            (Reach::Yes, true) => {}
            (Reach::Yes, false) | (Reach::Unknown, _) => return open(),
        }
        let Some(calls) = self.callers(at.0, at.1).map(|c| c.sites) else {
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
            let Some(fi) = self.func_at(mi, tok) else {
                continue;
            };
            let mut forwarded = Env::new();
            for (p, arg) in f.params.iter().zip(self.arguments(at, (mi, tok))) {
                if let Some(v) = values.get(p.name)
                    && let Arg::Given((a, b)) = arg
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

    /// Arguments passed for the receiver in `Type::method(receiver, ..)`.
    fn explicit_receiver(&self, callee: (usize, usize), call: (usize, usize)) -> usize {
        let f = &self.modules[callee.0].funcs[callee.1];
        let prev = self.modules[call.0].text(call.1.wrapping_sub(1));
        usize::from(f.has_receiver && !matches!(prev, "." | "?."))
    }

    /// One argument-to-parameter map for both evaluation and identity checks.
    pub fn arguments(&self, callee: (usize, usize), call: (usize, usize)) -> Vec<Arg> {
        let cm = &self.modules[call.0];
        let f = &self.modules[callee.0].funcs[callee.1];
        let Some((open, close)) = call_open(cm, call.1) else {
            return vec![Arg::Unknown; f.params.len()];
        };
        let python = cm.lang == Lang::Python;
        // `Class.method(obj, x)` and `obj.method(x)` look alike.
        let through_class = python
            && f.has_receiver
            && cm.text(call.1.wrapping_sub(1)) == "."
            && cm
                .ident(call.1.wrapping_sub(2))
                .is_some_and(|c| c.starts_with(char::is_uppercase));
        if through_class {
            return vec![Arg::Unknown; f.params.len()];
        }
        let args = split_commas(&cm.toks, open + 1, close - 1, false);
        let skip_self = self.explicit_receiver(callee, call);
        let spread = args.iter().position(|&(a, b)| {
            matches!(cm.text(a), "..." | "*" | "**") && cm.lang != Lang::Rust
                || (cm.lang == Lang::Go && cm.text(b - 1) == "...")
        });
        let variadic = f.params.iter().position(|p| p.variadic);
        f.params
            .iter()
            .enumerate()
            .map(|(j, p)| {
                if python
                    && let Some(&(a, b)) = args
                        .iter()
                        .find(|(a, _)| cm.text(*a) == p.name && cm.text(a + 1) == "=")
                {
                    return Arg::Given((a + 2, b));
                }
                let slot = j + skip_self;
                let positional = variadic.is_none_or(|v| j < v);
                if p.variadic || spread.is_some_and(|s| s <= slot || slot >= args.len()) {
                    return Arg::Unknown;
                }
                args.get(slot)
                    .copied()
                    .filter(|(a, _)| positional && (!python || cm.text(a + 1) != "="))
                    .map_or(Arg::Missing, Arg::Given)
            })
            .collect()
    }

    /// Arguments execute before the callee. A Rust `?` in any argument, the explicit receiver
    /// included, can prevent the call, even when that argument is unused.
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
        let Some((open, close)) = call_open(cm, call.1) else {
            return Local::Open;
        };
        for (a, b) in split_commas(&cm.toks, open + 1, close - 1, false) {
            let mut eval = Eval::new(cm, env, params);
            eval.range(a, b);
            match eval.try_flow {
                replay::TryFlow::Return => return Local::Safe("argument returned early".into()),
                replay::TryFlow::Unknown => return Local::Open,
                replay::TryFlow::Continue => {}
            }
        }
        let mut out = Env::new();
        for (p, arg) in f.params.iter().zip(self.arguments(callee, call)) {
            let value = match (arg, p.default) {
                (Arg::Given((a, b)), _) => match Eval::new(cm, env, params).range(a, b) {
                    // The callee sees some value. It is not an input anybody may still choose.
                    Val::Free => Val::Tainted,
                    value => value,
                },
                (Arg::Unknown, _) => Val::Tainted,
                // Python defaults run in module scope. A Web default can read earlier arguments
                // already bound in this call.
                (Arg::Missing, Some((a, b))) if cm.lang == Lang::Python => {
                    Eval::new(&self.modules[callee.0], &Env::new(), &[]).range(a, b)
                }
                (Arg::Missing, Some((a, b))) => {
                    Eval::new(&self.modules[callee.0], &out, &f.params).range(a, b)
                }
                (Arg::Missing, None) if p.optional => Val::Nil,
                (Arg::Missing, None) => Val::Tainted,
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
        claim: Claim,
        run: &dyn Fn(&Env<'a>) -> Local,
        search: &Search,
    ) -> Caller {
        let cm = &self.modules[call.0];
        let at = format!("{}:L{}", cm.rel, cm.toks[call.1].line + 1);
        let Some(gi) = self.func_at(call.0, call.1) else {
            return match self.run_call(callee, call, &Env::new(), run) {
                Local::Hit => Caller::Hit(format!("called with the witness at {at}")),
                Local::Safe(_) => Caller::Safe { universal: true },
                _ => Caller::Open,
            };
        };
        let g = &cm.funcs[gi];
        let resolve = |arrival: &replay::Arrival<'a>| -> Local {
            match arrival.reach {
                Reach::No(line) => Local::Safe(format!("guard at {}:L{}", cm.rel, line + 1)),
                Reach::Unknown => Local::Open,
                Reach::Yes => match self.run_call(callee, call, &arrival.env, run) {
                    Local::Hit if claim.law.raises() && self.handled(call.0, call.1) => Local::Open,
                    local => local,
                },
            }
        };
        let through = |env: &Env<'a>| resolve(&replay(cm, g.body, call.1, env.clone()));
        let probe = Claim::probe(claim.law);
        let unconstrained = replay(cm, g.body, call.1, Env::new());
        // With no input chosen, whatever the replay decides holds for all of them.
        match resolve(&unconstrained) {
            Local::Hit => {
                if search.depth >= MAX_DEPTH || !search.spend() {
                    return Caller::Open;
                }
                let next = search.deeper();
                return match self.settle_path(
                    (call.0, gi),
                    &Env::new(),
                    probe,
                    &through,
                    &next,
                    &Samples::default(),
                ) {
                    Some((Status::Proved, chain)) => {
                        Caller::Hit(format!("{chain}, called with the witness at {at}"))
                    }
                    _ => Caller::Open,
                };
            }
            Local::Safe(_) => return Caller::Safe { universal: true },
            _ => {}
        }
        // Only a bare, unmodified parameter has the same preimage as the callee witness. Excluding
        // it here excludes that one value, which settles the claim only when it is exact.
        let f = &self.modules[callee.0].funcs[callee.1];
        let facts = Facts::at(cm, g, call.1);
        for (p, arg) in f.params.iter().zip(self.arguments(callee, call)) {
            if claim.exact
                && let Arg::Given(range) = arg
                && let Some(w) = seen.get(p.name)
                && let Some(name) = facts.parameter(range)
                && g.params
                    .iter()
                    .any(|q| q.name == name && accepts(q.class, w) && in_range(q, w))
                && search.spend()
                && matches!(
                    replay(cm, g.body, call.1, witness_env(g, name, w)).reach,
                    Reach::No(_)
                )
            {
                return Caller::Safe { universal: false };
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
                if matches!(through(&env), Local::Hit | Local::Open)
                    && search.depth < MAX_DEPTH
                    && let Some((Status::Proved, chain)) = self.settle_path(
                        (call.0, gi),
                        &env,
                        probe,
                        &through,
                        &search.deeper(),
                        &Samples::default(),
                    )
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

/// Library calls that Go code defers to release something. They let a panic pass.
fn releases(name: &str) -> bool {
    matches!(
        name,
        "Cancel"
            | "Close"
            | "Done"
            | "Flush"
            | "RUnlock"
            | "Remove"
            | "RemoveAll"
            | "Rollback"
            | "Stop"
            | "Sync"
            | "Unlock"
            | "cancel"
            | "close"
            | "delete"
            | "stop"
    )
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

/// The documentation states the precondition of this law. A panic for another reason, such as a
/// missing file, does not hand this obligation to the caller.
fn documents_precondition(law: Law, doc: &str) -> bool {
    let words: &[&str] = match law {
        Law::ZeroDivisor => &[
            "zero",
            "empty",
            "positive",
            "nonzero",
            "at least one",
            "= 0",
        ],
        Law::UnsignedUnderflow => &[
            "zero",
            "empty",
            "underflow",
            "less than",
            "greater than",
            "at least",
            "at most",
            "exceed",
            "smaller",
            "larger",
            "positive",
            "nonzero",
            "overflow",
            " < ",
            " > ",
            "<=",
            ">=",
        ],
        Law::NanOrder | Law::FiniteResult => &["nan", "finite", "not a number", "infinit"],
        Law::Utf8Slice => &[
            "boundar",
            "ascii",
            "utf-8",
            "utf8",
            "out of bounds",
            "longer than",
        ],
        Law::NilMapWrite => &["nil", "allocated", "initiali"],
        _ => return false,
    };
    let relevant = |text: &str| words.iter().any(|w| text.contains(w));
    // Everything below a `# Panics` heading belongs to it until the next heading.
    let mut panics = false;
    let mut section = String::new();
    let mut prose = String::new();
    // `doc_of` lists the lines of a comment from the last to the first.
    let mut lines: Vec<&str> = doc.lines().collect();
    if doc.trim_start().starts_with('/') || doc.trim_start().starts_with('*') {
        lines.reverse();
    }
    for line in lines {
        let line = line.trim().trim_start_matches(['/', '*', '!', ' ']);
        if line.starts_with('#') {
            panics = line.trim_start_matches('#').trim() == "panics";
            continue;
        }
        let target = if panics { &mut section } else { &mut prose };
        target.push_str(line);
        target.push(' ');
    }
    relevant(&section)
        || prose.split(". ").any(|sentence| {
            let states = [
                "panics if",
                "panics when",
                "must be",
                "must not be",
                "must have",
                "must contain",
                "caller must",
                "callers must",
                "requires",
            ];
            states.iter().any(|w| sentence.contains(w)) && relevant(sentence)
        })
}

/// Witness for `name` alone (never pin unrelated `Ty::Uint` parameters to arbitrary constants,
/// which would allow guards on unrelated params like `if n == 1` to falsely `DISCHARGE` real bugs).
pub fn witness_env<'a>(_f: &Func<'a>, name: &'a str, w: &Val) -> Env<'a> {
    let mut env = Env::new();
    env.insert(name, w.clone());
    env
}

/// Every assignment of truth values to a few names, and none when there are too many of them.
fn truth_table<'a>(names: &[&'a str]) -> Vec<Vec<(&'a str, Val)>> {
    if !(1..=4).contains(&names.len()) {
        return Vec::new();
    }
    (0..1usize << names.len())
        .map(|bits| {
            let value = |index: usize| Val::Bool(bits & (1 << index) != 0);
            names
                .iter()
                .enumerate()
                .map(|(index, &name)| (name, value(index)))
                .collect()
        })
        .collect()
}

fn describe(choice: &[(&str, Val)]) -> String {
    choice
        .iter()
        .map(|(name, v)| format!(", {name}={}", show(v)))
        .collect()
}

/// Concrete values for the inputs that a witness leaves open, simplest first. Together with the
/// witness they decide every branch by value, so they can complete a counterexample. They are
/// samples and never exclude one. An `Option` is left out: its payload is not one value.
fn completions<'a>(m: &Module<'a>, f: &Func<'a>, env: &Env<'a>) -> Vec<Vec<(&'a str, Val)>> {
    let mut open: Vec<(usize, &module::Param<'a>)> = f
        .params
        .iter()
        .filter(|p| !p.name.is_empty() && !p.variadic && !p.optional)
        .filter(|p| !env.contains_key(p.name))
        .filter_map(|p| Some((*m.occurrences(p.name, f.body).first()?, p)))
        .collect();
    open.sort_unstable_by_key(|(first, _)| *first);
    let choices: Vec<(&'a str, Vec<Val>)> = open
        .into_iter()
        .map(|(_, p)| (p.name, candidates(m, f, p)))
        .filter(|(_, values)| !values.is_empty())
        .take(4)
        .collect();
    let mut out = Vec::new();
    if choices.is_empty() {
        return out;
    }
    let widest: usize = choices.iter().map(|(_, values)| values.len() - 1).sum();
    for total in 0..=widest {
        pick(&choices, total, &mut Vec::new(), &mut out);
        if out.len() >= MAX_COMPLETIONS {
            break;
        }
    }
    out
}

/// Every choice whose positions in the candidate lists add up to `total`.
fn pick<'a>(
    choices: &[(&'a str, Vec<Val>)],
    total: usize,
    chosen: &mut Vec<(&'a str, Val)>,
    out: &mut Vec<Vec<(&'a str, Val)>>,
) {
    let Some(((name, values), rest)) = choices.split_first() else {
        if total == 0 && out.len() < MAX_COMPLETIONS {
            out.push(chosen.clone());
        }
        return;
    };
    for (index, v) in values.iter().enumerate().take(total + 1) {
        chosen.push((name, v.clone()));
        pick(rest, total - index, chosen, out);
        chosen.pop();
    }
}

/// Values of a parameter that the literals of the function tell apart.
fn candidates(m: &Module<'_>, f: &Func<'_>, p: &module::Param<'_>) -> Vec<Val> {
    let literals = |kind: Kind| {
        m.toks[f.body.0..f.body.1]
            .iter()
            .filter(move |t| t.kind == kind)
            .take(12)
    };
    let numbers = || literals(Kind::Num).filter_map(|t| module::parse_num(t.text, m.lang));
    let integers = |signed: bool, tag: Num| -> Vec<Val> {
        let near = numbers()
            .filter(|n| n.fract() == 0.0)
            .flat_map(|n| [n, n + 1.0, n - 1.0]);
        [1.0, 0.0, 2.0, -1.0]
            .into_iter()
            .chain(near)
            .filter(|n| signed || *n >= 0.0)
            .map(|n| Val::Num(n, tag))
            .collect()
    };
    let texts = || {
        ["", "a"]
            .into_iter()
            .map(str::to_string)
            .chain(literals(Kind::Str).map(unescape))
            .map(Val::Str)
    };
    let mut values: Vec<Val> = match p.class {
        Ty::Bool => vec![Val::Bool(false), Val::Bool(true)],
        Ty::Uint => integers(false, Num::Uint),
        Ty::Int => integers(true, Num::Int),
        Ty::Float => [1.0, 0.0, -1.0]
            .into_iter()
            .chain(numbers())
            .map(|n| Val::Num(n, Num::Real))
            .collect(),
        Ty::Str => texts().collect(),
        Ty::Seq | Ty::StrSeq | Ty::FloatSeq => vec![Val::Empty],
        Ty::Map => vec![Val::EmptyMap],
        Ty::Untyped => [0.0, 1.0]
            .into_iter()
            .map(|n| Val::Num(n, Num::Int))
            .chain([Val::Bool(false), Val::Bool(true)])
            .chain(texts())
            .collect(),
        Ty::Other => Vec::new(),
    };
    values.retain(|v| in_range(p, v));
    let mut distinct: Vec<Val> = Vec::new();
    for v in values {
        if !distinct.contains(&v) {
            distinct.push(v);
        }
    }
    distinct.truncate(10);
    distinct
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
    prove(files, Coverage::Repository)
}

pub fn prove(files: &[SourceFile], coverage: Coverage) -> Report {
    let started = Instant::now();
    let texts: Vec<String> = files.iter().map(|f| f.lines.join("\n")).collect();
    let mut program = Program::build(files, &texts);
    program.coverage = coverage;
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
