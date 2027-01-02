//! Witness replay: run a concrete counterexample along the path conditions to one token.
//!
//! Every defect law asks the same question: "does this input reach that expression, and which
//! operands does it see there?". A branch is taken only when its condition is a concrete boolean
//! under the witness. A condition on a free input, a tainted value or an unmodelled construct makes
//! the path unknown, and an unknown path establishes neither a defect nor its absence.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::symbolic::eval::{MAX_REC, both, not, truth};
use crate::symbolic::lex::{Kind, Lang, close_of};
use crate::symbolic::module::{Module, Names, Param, holds_elements, split_commas};
use crate::symbolic::scan::{
    self, Range, assignment_at, block_open, declaration_modifier, statement_end, target_names,
    top_level,
};

pub(super) use crate::symbolic::eval::TryFlow;
pub use crate::symbolic::eval::{Env, Eval, Num, Tri, Val};
pub(super) use crate::symbolic::scan::writes;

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
}

/// `if c {..} else if d {..} else {..}` flattened; the final `else` has no condition.
pub struct Chain {
    pub branches: Vec<(Option<Range>, Range)>,
    pub end: usize,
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

/// A braced block or a single unbraced statement. An `else` that follows belongs to the innermost
/// open `if`, so a nested `if` takes it before this body ends.
fn web_body(m: &Module<'_>, at: usize) -> Option<(Range, usize)> {
    if m.text(at) == "{" {
        let close = close_of(&m.toks, at)?;
        return Some(((at + 1, close - 1), close));
    }
    let end = scan::web_statement_end(m, at, MAX_REC)?;
    let next = end + usize::from(m.text(end) == ";" && m.text(end + 1) == "else");
    Some(((at, end), next))
}

pub(super) struct Arm {
    /// Pattern, or a condition when the switch has no scrutinee. Empty for `default`.
    pub head: Range,
    guard: Option<Range>,
    body: Range,
}

pub(super) fn match_arms(m: &Module<'_>, lo: usize, hi: usize) -> Vec<Arm> {
    let mut arms = Vec::new();
    let mut i = lo;
    while i < hi {
        let start = i;
        let mut guard_at = None;
        while i < hi && m.text(i) != "=>" {
            if m.text(i) == "if" {
                guard_at.get_or_insert(i);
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
            i = top_level(m, (i, hi), |t| t == ",").unwrap_or(hi);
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
        let colon = top_level(m, (s + 1, end), |t| t == ":").unwrap_or(end);
        arms.push(Arm {
            head: (s + 1, colon),
            guard: None,
            body: ((colon + 1).min(end), end),
        });
    }
    arms
}

/// Seed explicitly single-precision bindings and propagate constraints
/// through the local dependency graph until no new name is discovered.
/// Casts constrain their destination only. A bare copy unifies both ends.
fn collect_f32_vars<'a>(m: &Module<'a>, body: Range) -> HashSet<&'a str> {
    let mut out = HashSet::new();
    if !matches!(m.lang, Lang::Go | Lang::Rust) {
        return out;
    }
    let f = m.funcs.iter().find(|f| f.body == body);
    let mut edges: HashMap<&str, Vec<&str>> = HashMap::new();
    let ty32 = |i| matches!(m.text(i), "f32" | "float32");
    if let Some(f) = f {
        for p in &f.params {
            if p.ty
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .any(|s| matches!(s, "f32" | "float32"))
            {
                out.insert(p.name);
            }
        }
        if m.lang == Lang::Go
            && let Some(open) = (f.sig..body.0).find(|&i| m.text(i) == "(")
            && let Some(ret) = close_of(&m.toks, open)
            && m.text(ret) == "("
            && let Some(end) = close_of(&m.toks, ret)
        {
            let mut single = false;
            for (a, b) in split_commas(&m.toks, ret + 1, end - 1, false)
                .into_iter()
                .rev()
            {
                if b > a + 1 {
                    single = (a + 1..b).any(ty32);
                }
                if single && let Some(name) = m.ident(a) {
                    out.insert(name);
                }
            }
        }
    }
    let returning_f32 = m.lang == Lang::Rust && f.is_some_and(|f| f.ret == "f32");
    let returns_single: HashSet<_> = m
        .funcs
        .iter()
        .filter(|f| matches!(f.ret.as_str(), "f32" | "float32"))
        .map(|f| f.name)
        .collect();
    let hi = body.1.min(m.toks.len());
    for i in body.0..hi {
        if returning_f32 && let Some(n) = m.ident(i) {
            let (mut start, mut end) = (i, i + 1);
            while start > body.0
                && end < hi
                && m.text(start - 1) == "("
                && close_of(&m.toks, start - 1) == Some(end + 1)
            {
                start -= 1;
                end += 1;
            }
            let prev = m.text(start.wrapping_sub(1));
            if (prev == "return" && matches!(m.text(end), ";" | "}"))
                || (end == hi && matches!(prev, ";" | "{" | "}"))
            {
                out.insert(n);
            }
        }
        let decl = matches!(
            (m.lang, m.text(i)),
            (Lang::Rust, "let" | "const") | (Lang::Go, "var" | "const")
        );
        // A declaration may be uninitialized. Later assignments constrain
        // the same storage, so they participate in the same fixed point.
        let write = m.ident(i).is_some()
            && matches!(m.text(i + 1), "=" | ":=")
            && (i == body.0 || matches!(m.text(i.wrapping_sub(1)), ";" | "{" | "}"));
        if !decl && !write {
            continue;
        }
        let lo = i + usize::from(decl);
        let mut eq = lo;
        let mut colon = None;
        while eq < hi && !matches!(m.text(eq), "=" | ":=" | ";" | "}") {
            match m.text(eq) {
                "(" | "[" | "{" => eq = close_of(&m.toks, eq).unwrap_or(hi).min(hi),
                ":" => {
                    colon = Some(eq);
                    eq += 1;
                }
                _ => eq += 1,
            }
        }
        let binds = target_names(m, (lo, colon.unwrap_or(eq)));
        if (lo..eq).any(ty32) {
            out.extend(binds.iter().copied());
        }
        if eq >= hi || !matches!(m.text(eq), "=" | ":=") {
            continue;
        }
        let rhs = eq + 1;
        let end = statement_end(m, rhs, hi);
        let single = (rhs..end).any(|k| {
            let t = &m.toks[k];
            (t.kind == Kind::Num
                && !t.text.starts_with("0x")
                && !t.text.starts_with("0X")
                && t.text.ends_with("f32"))
                || (m.text(k) == "as" && m.text(k + 1) == "f32")
                || (m.text(k) == "f32" && m.text(k + 1) == "::")
                || (m.text(k) == "float32" && m.text(k + 1) == "(")
                || (m.text(k + 1) == "(" && returns_single.contains(m.text(k)))
        });
        if single {
            out.extend(binds.iter().copied());
        }
        for j in rhs..end {
            if let Some(source) = m.ident(j)
                && m.text(j.wrapping_sub(1)) != "."
            {
                edges
                    .entry(source)
                    .or_default()
                    .extend(binds.iter().copied());
                if rhs + 1 == end
                    && let [dest] = binds.as_slice()
                {
                    edges.entry(dest).or_default().push(source);
                }
            }
        }
    }
    let mut work: Vec<_> = out.iter().copied().collect();
    while let Some(source) = work.pop() {
        if let Some(targets) = edges.remove(source) {
            for dest in targets {
                if out.insert(dest) {
                    work.push(dest);
                }
            }
        }
    }
    out
}

pub fn collect_names<'a>(m: &Module<'a>, body: Range) -> Names<'a> {
    Names {
        single_precision: collect_f32_vars(m, body),
        unstable: scan::unstable(m, body),
        mutable: scan::mutable_bindings(m, body),
    }
}

/// The names of `body`, from the function that owns it or collected for a part of one.
pub fn names<'a>(m: &Module<'a>, body: Range) -> Arc<Names<'a>> {
    let owner = m.funcs.iter().position(|f| f.body == body);
    match owner.and_then(|f| m.names.get(f)) {
        Some(names) => Arc::clone(names),
        None => Arc::new(collect_names(m, body)),
    }
}

/// How a statement ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step<'a> {
    Arrived,
    Passed,
    /// The function ends on this line.
    Blocked(usize),
    /// Leaves the named construct, or the innermost loop or switch.
    Break(Option<&'a str>, usize),
    Continue(Option<&'a str>, usize),
}

impl Step<'_> {
    /// Line of the jump that keeps control away from the next statement.
    fn jump(self) -> Option<usize> {
        match self {
            Self::Arrived | Self::Passed => None,
            Self::Blocked(line) | Self::Break(_, line) | Self::Continue(_, line) => Some(line),
        }
    }

    fn same_exit(self, other: Self) -> bool {
        match (self, other) {
            (Self::Blocked(_), Self::Blocked(_)) => true,
            (Self::Break(a, _), Self::Break(b, _)) => a == b,
            (Self::Continue(a, _), Self::Continue(b, _)) => a == b,
            _ => false,
        }
    }
}

/// What an operand in front of the site has to be for the site to be evaluated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Want {
    True,
    False,
    Nil,
}

/// Whether a loop source yields an element.
enum Iteration {
    Never,
    /// At least once; the value is the first element.
    Runs(Val),
    Unknown,
}

/// One of several paths of which the witness does not tell which one runs.
struct Outcome<'a> {
    step: Step<'a>,
    env: Env<'a>,
    tainted: bool,
}

type Scopes<'a> = Vec<HashMap<&'a str, Option<Val>>>;

struct Replay<'m, 'a> {
    m: &'m Module<'a>,
    params: &'m [Param<'a>],
    /// A loop element supplied by the prototype law after validating the source.
    element: Option<(usize, &'a str, Val)>,
    site: usize,
    env: Env<'a>,
    tainted: bool,
    /// Something on the way may have ended the run. The site may be out of reach after all, while
    /// a path that is blocked stays blocked.
    stopped: bool,
    /// Start of the last statement that passed in the block walked last.
    last: Option<usize>,
    depth: usize,
    scopes: Scopes<'a>,
    names: Arc<Names<'a>>,
    /// Two names for one container after a plain copy.
    links: Vec<(&'a str, &'a str)>,
    /// First token of a closure that is known to run, with its parameters already bound.
    running: Option<usize>,
}

/// Replay `env` from the start of a function body to `site`.
pub fn replay<'a>(m: &Module<'a>, body: Range, site: usize, env: Env<'a>) -> Arrival<'a> {
    replay_with_element(m, body, site, env, None)
}

pub(super) fn replay_with_element<'a>(
    m: &Module<'a>,
    body: Range,
    site: usize,
    env: Env<'a>,
    element: Option<(usize, &'a str, Val)>,
) -> Arrival<'a> {
    let params = m
        .func_at(site)
        .map_or(&[][..], |i| m.funcs[i].params.as_slice());
    let mut r = Replay {
        m,
        params,
        element,
        site,
        env,
        tainted: false,
        stopped: false,
        last: None,
        depth: 0,
        scopes: Vec::new(),
        names: names(m, body),
        links: Vec::new(),
        running: None,
    };
    for name in &Arc::clone(&r.names).unstable {
        r.env.insert(name, Val::Tainted);
    }
    let step = r.walk(body.0, body.1);
    let reach = match (step, step.jump()) {
        _ if r.tainted => Reach::Unknown,
        (Step::Arrived, _) if r.stopped => Reach::Unknown,
        (Step::Arrived, _) => Reach::Yes,
        (_, Some(line)) => Reach::No(line),
        _ => Reach::Unknown,
    };
    Arrival { reach, env: r.env }
}

fn same_value(a: Option<&Val>, b: Option<&Val>) -> bool {
    match (a, b) {
        (Some(Val::Num(x, _)), Some(Val::Num(y, _))) if x.is_nan() && y.is_nan() => true,
        (a, b) => a == b,
    }
}

/// Values two paths agree on.
fn merge<'a>(mut a: Env<'a>, b: &Env<'a>) -> Env<'a> {
    for (name, v) in &mut a {
        if !same_value(Some(v), b.get(name)) {
            *v = Val::Tainted;
        }
    }
    for name in b.keys() {
        a.entry(name).or_insert(Val::Tainted);
    }
    a
}

/// `else` of `let PAT = expr else { .. }`, past any `if` or `match` inside `expr`.
fn let_else(m: &Module<'_>, from: usize, hi: usize) -> Option<usize> {
    let mut k = from;
    while k < hi {
        k = match m.text(k) {
            "else" => return Some(k),
            "if" => if_chain(m, k)?.end,
            "match" => close_of(&m.toks, block_open(m, k + 1)?)?,
            "(" | "[" | "{" => close_of(&m.toks, k)?,
            _ => k + 1,
        };
    }
    None
}

/// Calls whose success depends on the file system or on another thread rather than on the input.
fn environmental(word: &str) -> bool {
    matches!(
        word,
        "canonicalize"
            | "create"
            | "current_dir"
            | "join"
            | "lock"
            | "metadata"
            | "open"
            | "read"
            | "read_dir"
            | "read_link"
            | "read_to_string"
            | "recv"
            | "write"
    )
}

/// First word of a statement that holds blocks. Those are walked on their own.
fn compound(word: &str) -> bool {
    matches!(
        word,
        "if" | "for"
            | "while"
            | "loop"
            | "match"
            | "switch"
            | "select"
            | "try"
            | "with"
            | "do"
            | "unsafe"
            | "async"
            | "fn"
            | "def"
            | "func"
            | "function"
            | "class"
            | "struct"
            | "impl"
            | "{"
            | "#"
            | "return"
    )
}

struct Assignment<'a> {
    op: &'a str,
    target: Range,
    rhs: usize,
    single_precision: bool,
}

/// The first top-level assignment of a statement, after its declaration keywords.
fn assignment_in<'a>(m: &Module<'a>, lo: usize, hi: usize) -> Option<Assignment<'a>> {
    let start = (lo..hi).find(|&i| !declaration_modifier(m.lang, m.text(i)))?;
    let mut colon = None;
    let mut i = start;
    while i < hi {
        match m.text(i) {
            "(" | "[" | "{" => i = close_of(&m.toks, i).unwrap_or(hi),
            ":" => {
                colon.get_or_insert(i);
                i += 1;
            }
            // A closing generic of the annotation, never a shift assignment.
            ">" if colon.is_some() => i += 1,
            _ => {
                if let Some((op, rhs)) = assignment_at(m, i, hi) {
                    let target = (start, colon.unwrap_or(i));
                    return Some(Assignment {
                        op,
                        target,
                        rhs,
                        single_precision: (target.1..i)
                            .any(|k| matches!(m.text(k), "f32" | "float32")),
                    });
                }
                i += 1;
            }
        }
    }
    None
}

impl<'a> Replay<'_, 'a> {
    fn has(&self, r: Range) -> bool {
        r.0 <= self.site && self.site < r.1
    }

    fn line(&self, i: usize) -> usize {
        self.m.toks.get(i).map_or(0, |t| t.line)
    }

    fn evaluator(&self) -> Eval<'_, 'a> {
        Eval::new(self.m, &self.env, self.params)
    }

    fn eval(&self, r: Range) -> Val {
        self.evaluator().range(r.0, r.1)
    }

    /// Evaluate an executed expression, keeping a possible early return
    /// distinct from a known one even when the result is discarded.
    fn eval_effect(&mut self, r: Range) -> Result<Val, Step<'a>> {
        let mut eval = self.evaluator();
        let v = eval.range(r.0, r.1);
        match eval.try_flow {
            TryFlow::Return => return Err(Step::Blocked(self.line(r.0))),
            TryFlow::Unknown => self.tainted = true,
            TryFlow::Continue => {}
        }
        Ok(v)
    }

    /// The inputs chosen so far make code in `r` fail, or hand themselves to code that may.
    fn may_stop(&self, r: Range, dropped: bool) -> bool {
        let m = self.m;
        let value = |name: &str| self.env.get(name);
        let decided = |name: &str| value(name).is_some_and(|v| *v != Val::Free);
        if scan::may_halt(m, r, dropped, &decided, &|i| self.evaluated(r, i)) {
            return true;
        }
        let empty = |k: usize| {
            m.ident(k).and_then(value) == Some(&Val::Empty)
                && !matches!(m.text(k.wrapping_sub(1)), "." | "?.")
        };
        let fails = |i: usize| {
            if self.fails(r, i) {
                return true;
            }
            let member = m.text(i.wrapping_sub(1)) == ".";
            match m.lang {
                Lang::Web => false,
                // `NonZeroU32::new(d).unwrap()`, unless the evaluator followed it to a value.
                Lang::Rust if member && matches!(m.text(i), "unwrap" | "expect") => {
                    (r.0..i).any(|k| m.ident(k).is_some_and(decided))
                        && !(r.0..i).any(|k| environmental(m.text(k)))
                        && matches!(self.eval(r), Val::Free | Val::Tainted)
                }
                // `max([])` raises.
                Lang::Python
                    if matches!(m.text(i), "max" | "min" | "next" | "mean" | "median")
                        && m.text(i + 1) == "(" =>
                {
                    let source = m.ident(i + 2).and_then(value);
                    let drained = source == Some(&Val::Empty)
                        || (m.text(i) == "next" && source == Some(&Val::Tainted));
                    drained && m.text(i + 3) == ")"
                }
                // An empty sequence has no element. A Python slice of it is fine.
                _ => {
                    empty(i)
                        && m.text(i + 1) == "["
                        && close_of(&m.toks, i + 1).is_some_and(|close| {
                            m.lang != Lang::Python
                                || top_level(m, (i + 2, close - 1), |t| t == ":").is_none()
                        })
                }
            }
        };
        // The scan of the operands in front is the expensive part.
        (r.0..r.1).any(|i| fails(i) && self.evaluated(r, i))
    }

    /// The operator at `i` divides by zero or leaves the unsigned range for the chosen inputs.
    fn fails(&self, r: Range, i: usize) -> bool {
        let m = self.m;
        let division = matches!(m.text(i), "/" | "%" | "//") && m.lang != Lang::Web;
        let difference = m.text(i) == "-" && m.lang == Lang::Rust;
        if !(division || difference) || i == r.0 {
            return false;
        }
        match operands(m, i, r.1, &self.env) {
            Some((Val::Num(a, ka), Val::Num(b, kb))) if difference => {
                ka != Num::Real && kb != Num::Real && (ka == Num::Uint || kb == Num::Uint) && a < b
            }
            Some((Val::Str(_), _)) => false,
            Some((left, Val::Num(0.0, kind))) if division => {
                let real = kind == Num::Real || matches!(left, Val::Num(_, Num::Real));
                m.lang == Lang::Python || !real
            }
            Some((Val::Num(a, Num::Int), Val::Num(b, Num::Int)))
                if division
                    && m.lang == Lang::Rust
                    && b == -1.0
                    && matches!(m.text(i), "/" | "%")
                    && !self.evaluator().fits(-a, i) =>
            {
                true
            }
            _ => false,
        }
    }

    /// Whether the evaluation of `r` gets to token `at`, as far as the operands in front tell.
    fn evaluated(&self, r: Range, at: usize) -> bool {
        let m = self.m;
        // `xs[0] if xs else None`
        if m.lang == Lang::Python
            && let Some(test) = top_level(m, r, |t| t == "if")
            && let Some(other) = top_level(m, (test + 1, r.1), |t| t == "else")
        {
            let skipped = if at < test { Tri::False } else { Tri::True };
            if !(test..other).contains(&at) {
                return self.logic((test + 1, other), 0) != skipped;
            }
        }
        let joins = |t: &str| matches!(t, "&&" | "and" | "||" | "or");
        let Some(op) = top_level(m, (r.0, at), joins) else {
            return true;
        };
        // `a && b || c` evaluates `c` whatever `a` is.
        if top_level(m, (op + 1, at), |t| joins(t) && t != m.text(op)).is_some() {
            return true;
        }
        let skipped = if matches!(m.text(op), "&&" | "and") {
            Tri::False
        } else {
            Tri::True
        };
        self.logic((r.0, op), 0) != skipped && self.evaluated((op + 1, r.1), at)
    }

    /// Control may leave through this expression.
    fn check_exit(&mut self, r: Range) -> Option<Step<'a>> {
        self.stopped |= self.may_stop(r, false);
        if scan::exits(self.m, r) {
            self.eval_effect(r).err()
        } else {
            None
        }
    }

    /// The site is inside this construct. A path that gets past it was not followed exactly.
    fn located(&mut self, step: Step<'a>) -> Step<'a> {
        match (step, step.jump()) {
            (Step::Arrived, _) => step,
            (_, Some(line)) => Step::Blocked(line),
            _ => self.lost(),
        }
    }

    fn lost(&mut self) -> Step<'a> {
        self.tainted = true;
        Step::Arrived
    }

    fn set(&mut self, name: &'a str, v: Val) {
        let single = self.names.single_precision.contains(name)
            && !matches!(v, Val::Num(n, _) if n.is_nan());
        let v = if single || self.names.unstable.contains(name) {
            Val::Tainted
        } else {
            v
        };
        self.env.insert(name, v);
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

    /// The object behind `name` changed, and with it every other name for that object.
    fn taint(&mut self, name: &'a str) {
        let mut seen = HashSet::new();
        let mut work = vec![name];
        while let Some(n) = work.pop() {
            if !seen.insert(n) {
                continue;
            }
            self.env.insert(n, Val::Tainted);
            for &(a, b) in &self.links {
                if a == n {
                    work.push(b);
                } else if b == n {
                    work.push(a);
                }
            }
        }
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

    /// Leave a block. The bindings at the site stay visible to the caller.
    fn close_scope(&mut self, step: Step<'a>) -> Step<'a> {
        if step != Step::Arrived {
            self.pop_scope();
        }
        step
    }

    fn walk_scoped(&mut self, r: Range) -> Step<'a> {
        self.push_scope();
        let step = self.walk(r.0, r.1);
        self.close_scope(step)
    }

    /// Whether code can change the object bound to `name` without assigning to it.
    fn shared(&self, name: &str) -> bool {
        use super::Ty;
        let class = self.params.iter().find(|p| p.name == name).map(|p| p.class);
        match (self.m.lang, self.env.get(name)) {
            (Lang::Rust, _) => self.names.mutable.contains(name),
            (_, Some(Val::Num(..) | Val::Str(_) | Val::Bool(_) | Val::Nil)) => false,
            // A callee gets a copy of the slice header, so the length stays.
            (Lang::Go, Some(Val::Empty)) => false,
            (_, Some(_)) => true,
            (_, None) => !matches!(
                class,
                Some(Ty::Int | Ty::Uint | Ty::Float | Ty::Bool | Ty::Str)
            ),
        }
    }

    /// Names written anywhere in a range lose their concrete value.
    fn taint_writes(&mut self, r: Range) {
        let m = self.m;
        let python = m.lang == Lang::Python;
        let mut depth = 0usize;
        let mut i = r.0;
        while i < r.1 {
            match m.text(i) {
                "(" | "[" => depth += 1,
                ")" | "]" => depth = depth.saturating_sub(1),
                // `let` introduces new names and never writes an existing one.
                "let" if m.lang == Lang::Rust => {
                    let end = (i + 1..r.1).find(|&k| matches!(m.text(k), "=" | ";"));
                    i = end.unwrap_or(r.1);
                    continue;
                }
                _ => {}
            }
            for (name, written) in scan::interpolated_effects(m, i) {
                if written || self.shared(name) {
                    self.taint(name);
                }
            }
            if let Some(name) = m.ident(i) {
                // Inside Python brackets `=` names an argument and `for` binds a local.
                let written = if python && depth > 0 {
                    m.text(i + 1) == ":=" && m.text(i.wrapping_sub(1)) != "."
                } else {
                    writes(m, i, r.1)
                };
                let by_reference = match m.lang {
                    Lang::Rust => self
                        .params
                        .iter()
                        .any(|p| p.name == name && p.ty.starts_with("&mut")),
                    _ => true,
                };
                if written
                    || (self.shared(name)
                        && (scan::calls_mutator(m, i, r.1)
                            || (by_reference && scan::passed_on(m, i))))
                {
                    self.taint(name);
                }
            }
            i += 1;
        }
    }

    fn walk(&mut self, lo: usize, hi: usize) -> Step<'a> {
        if self.depth >= MAX_REC {
            return self.lost();
        }
        self.depth += 1;
        let step = self.walk_inner(lo, hi);
        self.depth -= 1;
        step
    }

    fn walk_inner(&mut self, lo: usize, hi: usize) -> Step<'a> {
        let mut i = lo;
        let mut last = None;
        let mut end = Step::Passed;
        while i < hi {
            if i == self.site {
                end = Step::Arrived;
                break;
            }
            let (step, next) = self.statement(i, hi);
            if step != Step::Passed {
                end = step;
                break;
            }
            if !matches!(self.m.text(i), ";" | "," | "}") {
                last = Some(i);
            }
            i = next.max(i + 1);
        }
        self.last = last;
        end
    }

    /// Run the code under a condition. `if d == 0 { fail(); }`: the last call of such a block is
    /// often its exit.
    fn arm(&mut self, r: Range) -> Step<'a> {
        let m = self.m;
        let step = self.walk(r.0, r.1);
        if step != Step::Arrived
            && let Some(at) = self.last.filter(|&at| !compound(m.text(at)))
        {
            let r = (at, statement_end(m, at, r.1));
            self.stopped |= assignment_in(m, r.0, r.1).is_none() && scan::ends_in_exit(m, r);
        }
        step
    }

    /// Execute the statement at `i` and return where the next one starts.
    fn statement(&mut self, i: usize, hi: usize) -> (Step<'a>, usize) {
        let m = self.m;
        let head = m.text(i);
        if matches!(head, ";" | "," | "}") {
            return (Step::Passed, i + 1);
        }
        if head == "#" && m.lang == Lang::Rust {
            // Conditional compilation decides whether the statement exists.
            let open = i + 1 + usize::from(m.text(i + 1) == "!");
            self.tainted |= m.text(open + 1) == "cfg";
            let end = close_of(&m.toks, open).unwrap_or(hi);
            return (Step::Passed, end);
        }
        if let Some((label, inner)) = scan::label_at(m, i) {
            let (step, end) = self.statement(inner, hi);
            return match step {
                // The jump ends this construct and nothing else.
                Step::Break(Some(l), line) if l == label => {
                    if self.has((inner, end)) {
                        (Step::Blocked(line), end)
                    } else {
                        (Step::Passed, end)
                    }
                }
                _ => (step, end),
            };
        }
        let rust_item = m.lang == Lang::Rust
            && matches!(head, "fn" | "pub" | "const" | "async" | "unsafe" | "extern")
            && (i..i + 5)
                .take_while(|&k| !matches!(m.text(k), "{" | "=" | ";"))
                .any(|k| m.text(k) == "fn" && m.ident(k + 1).is_some());
        let mut required = true;
        let done = match (m.lang, head) {
            _ if rust_item => self.item(i),
            (_, "if") => if_chain(m, i).map(|chain| (self.chain(&chain), chain.end)),
            (Lang::Rust, "match") | (Lang::Web | Lang::Go, "switch") => self.switch(i),
            (_, "for")
            | (Lang::Rust | Lang::Web | Lang::Python, "while")
            | (Lang::Rust, "loop") => self.repeat(i),
            (Lang::Web, "do") => self.do_while(i),
            (Lang::Web | Lang::Python, "try") => self.attempt(i),
            (Lang::Python, "with") => self.with(i),
            (Lang::Python, "async") => return self.statement(i + 1, hi),
            (Lang::Rust, "unsafe") => self.block(i),
            (_, "{") if m.lang != Lang::Python || m.toks[i].kind == Kind::Layout => self.block(i),
            _ => {
                required = false;
                match (m.lang, head) {
                    (Lang::Rust, "impl" | "struct" | "enum" | "mod" | "trait")
                    | (Lang::Python, "def" | "class")
                    | (Lang::Web, "function" | "class") => self.item(i),
                    (Lang::Python, "match") | (Lang::Go, "select") => self.opaque_block(i),
                    _ => None,
                }
            }
        };
        if let Some(done) = done {
            return done;
        }
        self.tainted |= required;
        let end = statement_end(m, i, hi);
        if self.has((i, end)) {
            return (self.enter_statement(i, end), end);
        }
        (self.effect((i, end)), end)
    }

    fn block(&mut self, at: usize) -> Option<(Step<'a>, usize)> {
        let open = block_open(self.m, at)?;
        let close = close_of(&self.m.toks, open)?;
        Some((self.walk_scoped((open + 1, close - 1)), close))
    }

    /// A nested function or type. Its body runs when somebody calls it, if at all.
    fn item(&mut self, at: usize) -> Option<(Step<'a>, usize)> {
        let open = block_open(self.m, at + 1)?;
        let close = close_of(&self.m.toks, open)?;
        if self.has((at, close)) {
            self.tainted = true;
            return Some((self.walk_scoped((open + 1, close - 1)), close));
        }
        if self.m.lang != Lang::Rust
            && let Some(name) = self.m.ident(at + 1)
        {
            self.taint(name);
        }
        Some((Step::Passed, close))
    }

    /// A block whose branches are not modelled: Python `match`, Go `select`.
    fn opaque_block(&mut self, at: usize) -> Option<(Step<'a>, usize)> {
        let m = self.m;
        let open = block_open(m, at + 1)?;
        let close = close_of(&m.toks, open)?;
        if self.has((at, close)) {
            return Some((self.lost(), close));
        }
        self.tainted |= scan::exits(m, (at, close));
        self.taint_writes((at, close));
        // `case name:` captures the subject.
        let mut capturing = false;
        for i in open..close {
            match m.text(i) {
                "case" => capturing = true,
                ":" => capturing = false,
                _ => {
                    if let Some(name) = m.ident(i).filter(|_| capturing) {
                        self.taint(name);
                    }
                }
            }
        }
        Some((Step::Passed, close))
    }

    fn chain(&mut self, chain: &Chain) -> Step<'a> {
        let first = chain
            .branches
            .first()
            .and_then(|b| b.0)
            .map_or(chain.end, |c| c.0);
        match self.branch(chain, 0) {
            // The site is in a branch this input does not take.
            Step::Passed if self.has((first, chain.end)) => Step::Blocked(self.line(first)),
            step => step,
        }
    }

    fn branch(&mut self, chain: &Chain, k: usize) -> Step<'a> {
        if self.depth >= MAX_REC {
            return self.lost();
        }
        self.depth += 1;
        let step = self.branch_inner(chain, k);
        self.depth -= 1;
        step
    }

    fn branch_inner(&mut self, chain: &Chain, k: usize) -> Step<'a> {
        let m = self.m;
        let Some(&(cond, body)) = chain.branches.get(k) else {
            return Step::Passed;
        };
        let Some(mut c) = cond else {
            self.push_scope();
            let step = self.arm(body);
            return self.close_scope(step);
        };
        let go = m.lang == Lang::Go;
        self.push_scope();
        // `if v := f(); v > 0`: the binding is visible in every later branch.
        let semi = statement_end(m, c.0, c.1);
        if go && semi < c.1 {
            let init = (c.0, semi);
            let step = if self.has(init) {
                self.enter_statement(init.0, init.1)
            } else {
                self.effect(init)
            };
            if step != Step::Passed {
                return self.close_scope(step);
            }
            c.0 = semi + 1;
        }
        if self.has(c) {
            let step = self.enter(c.0, c.1);
            return self.close_scope(step);
        }
        if let Some(step) = self.check_exit(c) {
            return self.close_scope(step);
        }
        let step = match self.condition(c) {
            Tri::True => match self.arm(body) {
                Step::Blocked(_) if !self.has(body) => Step::Blocked(self.line(c.0)),
                step => step,
            },
            Tri::False => {
                if !go {
                    self.pop_scope();
                    self.push_scope();
                }
                self.branch(chain, k + 1)
            }
            Tri::Unknown => self.fork(chain, k, body),
        };
        self.close_scope(step)
    }

    /// The condition of branch `k` is not decided by the witness.
    fn fork(&mut self, chain: &Chain, k: usize, body: Range) -> Step<'a> {
        if self.has(body) {
            let step = self.walk(body.0, body.1);
            self.tainted |= step == Step::Arrived;
            return step;
        }
        let go = self.m.lang == Lang::Go;
        let leave_pattern = |s: &mut Self| {
            if !go {
                s.pop_scope();
                s.push_scope();
            }
        };
        if self.has((body.1, chain.end)) {
            leave_pattern(self);
            let step = self.branch(chain, k + 1);
            self.tainted |= step == Step::Arrived;
            return step;
        }
        // Code that can leave the function runs under a condition nobody knows.
        let leaves = scan::exits(self.m, body) || scan::exits(self.m, (body.1, chain.end));
        self.tainted |= leaves;
        let before = (self.env.clone(), self.scopes.clone());
        let tainted = self.tainted;
        let step = self.arm(body);
        self.pop_scope();
        let then = self.outcome(step);
        (self.env, self.scopes) = before;
        self.tainted = tainted;
        leave_pattern(self);
        let step = self.branch(chain, k + 1);
        self.pop_scope();
        let other = self.outcome(step);
        let step = self.combine(vec![then, other]);
        self.push_scope();
        step
    }

    fn outcome(&self, step: Step<'a>) -> Outcome<'a> {
        Outcome {
            step,
            env: self.env.clone(),
            tainted: self.tainted,
        }
    }

    /// Continue with what all possible paths agree on. When some of them leave, arriving at the next
    /// statement is no longer certain.
    fn combine(&mut self, outcomes: Vec<Outcome<'a>>) -> Step<'a> {
        self.tainted |= outcomes.iter().any(|o| o.tainted);
        let (passed, left): (Vec<_>, Vec<_>) = outcomes
            .into_iter()
            .partition(|o| matches!(o.step, Step::Passed));
        let mut passed = passed.into_iter();
        if let Some(first) = passed.next() {
            self.tainted |= !left.is_empty();
            self.env = passed.fold(first.env, |env, o| merge(env, &o.env));
            return Step::Passed;
        }
        let Some(first) = left.first() else {
            self.tainted = true;
            return Step::Passed;
        };
        self.tainted |= left.iter().any(|o| !o.step.same_exit(first.step));
        self.env = first.env.clone();
        first.step
    }

    /// Truth of a condition, binding `if let` patterns on the way.
    fn condition(&mut self, r: Range) -> Tri {
        let m = self.m;
        if m.lang != Lang::Rust || top_level(m, r, |t| t == "let").is_none() {
            let t = self.logic(r, 0);
            self.taint_writes(r);
            return t;
        }
        let mut result = Tri::True;
        let mut from = r.0;
        while from < r.1 {
            let end = top_level(m, (from, r.1), |t| t == "&&").unwrap_or(r.1);
            let t = if m.text(from) == "let" {
                let eq = top_level(m, (from, end), |t| t == "=").unwrap_or(end);
                let v = self.eval((eq + 1, end));
                self.taint_writes((eq + 1, end));
                self.pattern((from + 1, eq), &v)
            } else {
                let t = self.logic((from, end), 0);
                self.taint_writes((from, end));
                t
            };
            result = both(result, t);
            from = end + 1;
        }
        result
    }

    /// Three-valued logic over `||`, `&&` and negation. One deciding operand is enough.
    fn logic(&self, mut r: Range, depth: usize) -> Tri {
        let m = self.m;
        let python = m.lang == Lang::Python;
        while m.text(r.0) == "("
            && close_of(&m.toks, r.0) == Some(r.1)
            && r.1 > r.0 + 2
            && m.text(r.1 - 2) != ","
        {
            r = (r.0 + 1, r.1 - 1);
        }
        let plain = depth >= MAX_REC
            || top_level(m, r, |t| {
                matches!(
                    t,
                    "," | "if" | "else" | "=>" | "lambda" | "=" | ":=" | "??" | ":"
                ) || (t == "?" && m.lang == Lang::Web)
            })
            .is_some();
        if !plain {
            let operators = if python {
                [("or", Tri::True), ("and", Tri::False)]
            } else {
                [("||", Tri::True), ("&&", Tri::False)]
            };
            for (op, stop) in operators {
                let Some(first) = top_level(m, r, |t| t == op) else {
                    continue;
                };
                let mut result = not(stop);
                let (mut from, mut end) = (r.0, first);
                loop {
                    match self.logic((from, end), depth + 1) {
                        t if t == stop => return stop,
                        Tri::Unknown => result = Tri::Unknown,
                        _ => {}
                    }
                    if end >= r.1 {
                        return result;
                    }
                    from = end + 1;
                    end = top_level(m, (from, r.1), |t| t == op).unwrap_or(r.1);
                }
            }
            if python && m.text(r.0) == "not" {
                return not(self.logic((r.0 + 1, r.1), depth + 1));
            }
            if m.text(r.0) == "!"
                && m.text(r.0 + 1) == "("
                && close_of(&m.toks, r.0 + 1) == Some(r.1)
            {
                return not(self.logic((r.0 + 1, r.1), depth + 1));
            }
        }
        truth(&self.eval(r), m.lang)
    }

    fn require(&mut self, r: Range, want: Want) -> Option<Step<'a>> {
        if let Some(step) = self.check_exit(r) {
            return Some(step);
        }
        let met = match want {
            Want::True => self.condition(r),
            Want::False => not(self.condition(r)),
            Want::Nil => match self.eval(r) {
                Val::Nil => Tri::True,
                Val::Free | Val::Tainted => Tri::Unknown,
                _ => Tri::False,
            },
        };
        self.tainted |= met == Tri::Unknown;
        (met == Tri::False).then(|| Step::Blocked(self.line(r.0)))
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
        let m = self.m;
        let (mut lo, hi) = r;
        while lo < hi && matches!(m.text(lo), "&" | "ref" | "mut" | "|") {
            lo += 1;
        }
        if lo >= hi {
            return Tri::True;
        }
        let known = !matches!(v, Val::Free | Val::Tainted);
        let verdict = |b: bool| if b { Tri::True } else { Tri::False };
        if let Some(first) = top_level(m, (lo, hi), |t| t == "|") {
            let mut best = Tri::False;
            let (mut from, mut end) = (lo, first);
            loop {
                match self.pattern((from, end), v) {
                    Tri::True => return Tri::True,
                    Tri::False => {}
                    Tri::Unknown => best = Tri::Unknown,
                }
                if end >= hi {
                    return best;
                }
                from = end + 1;
                end = top_level(m, (from, hi), |t| t == "|").unwrap_or(hi);
            }
        }
        if m.text(lo + 1) == "@"
            && let Some(name) = m.ident(lo)
        {
            self.declare(name, v.clone());
            return self.pattern((lo + 2, hi), v);
        }
        match m.text(lo) {
            "_" if hi - lo == 1 => return Tri::True,
            "None" | "nil" => {
                return if known {
                    verdict(*v == Val::Nil)
                } else {
                    Tri::Unknown
                };
            }
            "Some" | "Ok"
                if m.text(lo + 1) == "("
                    && close_of(&m.toks, lo + 1) == Some(hi)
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
                    Tri::Unknown
                };
            }
            _ => {}
        }
        if let Some(range) = top_level(m, (lo, hi), |t| matches!(t, ".." | "..=")) {
            let Val::Num(n, _) = v else {
                return Tri::Unknown;
            };
            let bound = |r: Range| match self.eval(r) {
                Val::Num(b, _) => Some(b),
                _ => None,
            };
            let above = match lo < range {
                true => bound((lo, range)).map(|a| *n >= a),
                false => Some(true),
            };
            let below = match range + 1 < hi {
                true => bound((range + 1, hi)).map(|b| {
                    if m.text(range) == "..=" {
                        *n <= b
                    } else {
                        *n < b
                    }
                }),
                false => Some(true),
            };
            return match (above, below) {
                _ if n.is_nan() => Tri::False,
                (Some(false), _) | (_, Some(false)) => Tri::False,
                (Some(true), Some(true)) => Tri::True,
                _ => Tri::Unknown,
            };
        }
        if hi - lo == 1
            && let Some(name) = m.ident(lo)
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
            if let Some(name) = m.ident(i)
                && name.starts_with(|c: char| c.is_lowercase())
            {
                self.declare(name, Val::Tainted);
            }
        }
        Tri::Unknown
    }

    fn switch(&mut self, at: usize) -> Option<(Step<'a>, usize)> {
        let m = self.m;
        let open = block_open(m, at + 1)?;
        let close = close_of(&m.toks, open)?;
        if self.depth >= MAX_REC {
            return Some((self.lost(), close));
        }
        let mut subject = (at + 1, open);
        self.push_scope();
        let semi = statement_end(m, subject.0, subject.1);
        if m.lang == Lang::Go && semi < subject.1 {
            let init = (subject.0, semi);
            let step = if self.has(init) {
                self.enter_statement(init.0, init.1)
            } else {
                self.effect(init)
            };
            if step != Step::Passed {
                return Some((self.close_scope(step), close));
            }
            subject.0 = semi + 1;
        }
        if self.has(subject) {
            let step = self.enter(subject.0, subject.1);
            return Some((self.close_scope(step), close));
        }
        if let Some(step) = self.check_exit(subject) {
            return Some((self.close_scope(step), close));
        }
        let value = (subject.0 < subject.1).then(|| self.eval(subject));
        self.taint_writes(subject);
        let inside = self.has((open, close));
        let step = if m.lang == Lang::Rust {
            let arms = match_arms(m, open + 1, close - 1);
            self.match_body(&arms, &value.unwrap_or(Val::Tainted), inside)
        } else {
            let arms = switch_arms(m, open + 1, close - 1);
            self.switch_body(&arms, value.as_ref(), inside)
        };
        let step = match step {
            Step::Passed if inside => Step::Blocked(self.line(at)),
            step => step,
        };
        Some((self.close_scope(step), close))
    }

    fn match_body(&mut self, arms: &[Arm], value: &Val, inside: bool) -> Step<'a> {
        let before = (self.env.clone(), self.scopes.clone());
        let tainted = self.tainted;
        let mut outcomes = Vec::new();
        let mut uncertain = false;
        for arm in arms {
            if self.has(arm.head) || arm.guard.is_some_and(|g| self.has(g)) {
                return self.lost();
            }
            self.push_scope();
            let mut hit = self.pattern(arm.head, value);
            if let Some(g) = arm.guard.filter(|_| hit != Tri::False) {
                if self.check_exit(g).is_some() {
                    self.tainted = true;
                }
                hit = both(hit, self.condition(g));
            }
            if self.has(arm.body) {
                let step = match hit {
                    Tri::False => Step::Blocked(self.line(arm.head.0)),
                    _ => self.walk(arm.body.0, arm.body.1),
                };
                self.tainted |= step == Step::Arrived && (uncertain || hit == Tri::Unknown);
                return self.close_scope(step);
            }
            if inside && hit == Tri::True {
                self.pop_scope();
                return Step::Blocked(self.line(arm.head.0));
            }
            if !inside && hit != Tri::False {
                let step = self.arm(arm.body);
                self.pop_scope();
                outcomes.push(self.outcome(step));
            }
            (self.env, self.scopes) = before.clone();
            self.tainted = tainted;
            if hit == Tri::True {
                break;
            }
            uncertain |= hit == Tri::Unknown;
        }
        if inside {
            return self.lost();
        }
        self.combine(outcomes)
    }

    fn switch_body(&mut self, arms: &[Arm], value: Option<&Val>, inside: bool) -> Step<'a> {
        if arms.iter().any(|arm| self.has(arm.head)) {
            return self.lost();
        }
        // `default` runs last wherever it is written.
        let mut hits = vec![Tri::False; arms.len()];
        let mut decided = false;
        let mut uncertain = false;
        for (n, arm) in arms.iter().enumerate() {
            if arm.head.0 >= arm.head.1 || decided {
                continue;
            }
            hits[n] = self.case_matches(arm, value);
            decided |= hits[n] == Tri::True;
            uncertain |= hits[n] == Tri::Unknown;
        }
        let default = arms.iter().position(|arm| arm.head.0 >= arm.head.1);
        if let Some(n) = default.filter(|_| !decided) {
            hits[n] = if uncertain { Tri::Unknown } else { Tri::True };
        }
        let before = (self.env.clone(), self.scopes.clone());
        let tainted = self.tainted;
        let entries = (0..arms.len()).filter(|&n| hits[n] != Tri::False);
        let mut outcomes = Vec::new();
        for entry in entries {
            (self.env, self.scopes) = before.clone();
            self.tainted = tainted;
            let step = self.run_cases(&arms[entry..]);
            outcomes.push(self.outcome(step));
            if step == Step::Arrived {
                // Two ways in, or an undecided one, see different states.
                self.tainted |= uncertain;
                return step;
            }
        }
        if inside {
            self.tainted = tainted || outcomes.iter().any(|o| o.tainted);
            let line = arms.iter().find(|arm| self.has(arm.body)).map(|a| a.head.0);
            return Step::Blocked(line.map_or(0, |i| self.line(i)));
        }
        if !decided && default.is_none() {
            (self.env, self.scopes) = before;
            self.tainted = tainted;
            outcomes.push(self.outcome(Step::Passed));
        }
        self.combine(outcomes)
    }

    /// Run the first clause and every clause it falls into.
    fn run_cases(&mut self, arms: &[Arm]) -> Step<'a> {
        self.push_scope();
        for arm in arms {
            let step = match self.arm(arm.body) {
                Step::Break(None, line) if self.has(arm.body) => Step::Blocked(line),
                Step::Break(None, _) => {
                    self.pop_scope();
                    return Step::Passed;
                }
                step => step,
            };
            if step != Step::Passed {
                return self.close_scope(step);
            }
            let falls = self.m.lang == Lang::Web
                || (arm.body.0..arm.body.1)
                    .rev()
                    .find(|&i| !matches!(self.m.text(i), ";"))
                    .is_some_and(|i| self.m.text(i) == "fallthrough");
            if !falls {
                break;
            }
        }
        self.pop_scope();
        Step::Passed
    }

    fn case_matches(&mut self, arm: &Arm, value: Option<&Val>) -> Tri {
        let m = self.m;
        let mut best = Tri::False;
        for (a, b) in split_commas(&m.toks, arm.head.0, arm.head.1, false) {
            let t = match value {
                None => self.condition((a, b)),
                Some(v) => {
                    let op = if m.lang == Lang::Web { "===" } else { "==" };
                    let label = self.eval((a, b));
                    truth(&self.evaluator().equal(op, &label, v), Lang::Rust)
                }
            };
            match t {
                Tri::True => return Tri::True,
                Tri::False => {}
                Tri::Unknown => best = Tri::Unknown,
            }
        }
        best
    }

    /// Run a loop body that holds the site. Reaching it in the first iteration is enough; being kept
    /// away from it counts only when that does not depend on anything the loop changes.
    fn looped(&mut self, span: Range, run: impl Fn(&mut Self, bool) -> Step<'a>) -> Step<'a> {
        let before = (self.env.clone(), self.scopes.clone());
        let tainted = self.tainted;
        let first = run(self, true);
        let Some(line) = first.jump() else {
            return self.located(first);
        };
        (self.env, self.scopes) = before;
        self.tainted = tainted;
        self.taint_writes(span);
        match run(self, false).jump() {
            Some(_) => Step::Blocked(line),
            None => self.lost(),
        }
    }

    fn repeat(&mut self, at: usize) -> Option<(Step<'a>, usize)> {
        let m = self.m;
        let (header, body, mut end) = if m.lang == Lang::Web {
            let open = at + 1 + usize::from(m.text(at + 1) == "await");
            let close = close_of(&m.toks, open).filter(|_| m.text(open) == "(")?;
            let (body, end) = web_body(m, close)?;
            ((open + 1, close - 1), body, end)
        } else {
            let open = block_open(m, at + 1)?;
            let close = close_of(&m.toks, open)?;
            let header_end = if m.lang == Lang::Python {
                open - 1
            } else {
                open
            };
            ((at + 1, header_end), (open + 1, close - 1), close)
        };
        // Python runs `else` when no `break` ended the loop.
        let orelse = (m.lang == Lang::Python && m.text(end) == "else")
            .then(|| block_open(m, end + 1))
            .flatten()
            .and_then(|open| Some((open + 1, close_of(&m.toks, open)? - 1)));
        if let Some(e) = orelse {
            end = e.1 + 1;
        }
        let counted = top_level(m, header, |t| t == ";").is_some();
        let each = top_level(m, header, |t| match m.lang {
            Lang::Go => t == "range",
            Lang::Web => matches!(t, "of" | "in"),
            _ => t == "in",
        })
        .filter(|_| m.text(at) == "for" && !counted);
        let (step, skipped) = match each {
            Some(k) => self.each(at, header, k, body),
            None => self.while_loop(header, body),
        };
        let Some(e) = orelse.filter(|_| step == Step::Passed) else {
            return Some((step, end));
        };
        let certain = skipped || !scan::breaks_loop(m, body);
        if certain || self.has(e) {
            self.tainted |= !certain;
            return Some((self.walk_scoped(e), end));
        }
        let broken = self.outcome(Step::Passed);
        let step = self.walk_scoped(e);
        let finished = self.outcome(step);
        Some((self.combine(vec![broken, finished]), end))
    }

    /// `for x in xs`. The second result tells that the body never runs.
    fn each(&mut self, at: usize, header: Range, k: usize, body: Range) -> (Step<'a>, bool) {
        let m = self.m;
        let source = (k + 1, header.1);
        if self.has(source) {
            let step = self.enter(source.0, source.1);
            return (self.located(step), false);
        }
        if self.has(header) {
            return (self.lost(), false);
        }
        if let Some(step) = self.check_exit(source) {
            return (step, false);
        }
        let iteration = self.iteration(source);
        self.taint_writes(source);
        let names: Vec<_> = (header.0..k)
            .filter_map(|i| m.ident(i))
            .filter(|n| !declaration_modifier(m.lang, n))
            .collect();
        if !self.has(body) {
            if matches!(iteration, Iteration::Never) {
                return (Step::Passed, true);
            }
            self.tainted |= scan::escapes(m, body);
            let fresh = m.lang == Lang::Rust
                || (header.0..k).any(|i| matches!(m.text(i), "let" | "const" | ":="));
            if !fresh {
                for name in names {
                    self.taint(name);
                }
            }
            self.taint_writes(body);
            return (Step::Passed, false);
        }
        let element = self
            .element
            .clone()
            .filter(|(loop_at, ..)| *loop_at == at)
            .map(|(_, name, v)| (name, v));
        let first = match iteration {
            Iteration::Never => return (Step::Blocked(self.line(at)), true),
            Iteration::Runs(v) if names.len() == 1 => v,
            Iteration::Runs(Val::Free) => Val::Free,
            Iteration::Runs(_) => Val::Tainted,
            Iteration::Unknown => {
                self.tainted |= element.is_none();
                Val::Tainted
            }
        };
        let step = self.looped((header.0, body.1), |s, initial| {
            s.push_scope();
            for name in &names {
                let v = if initial { first.clone() } else { Val::Tainted };
                s.declare(name, v);
            }
            if let Some((name, v)) = &element {
                s.declare(name, v.clone());
            }
            let step = s.walk(body.0, body.1);
            s.close_scope(step)
        });
        (step, false)
    }

    /// Whether a loop over `r` runs at all.
    fn iteration(&self, r: Range) -> Iteration {
        let m = self.m;
        let number = |r: Range| match self.eval(r) {
            Val::Num(n, _) => Some(n),
            _ => None,
        };
        let between = |from: Val, last: Option<f64>, inclusive: bool| match (&from, last) {
            (Val::Num(a, _), Some(b)) if *a > b || (*a == b && !inclusive) => Iteration::Never,
            (Val::Num(..), Some(_)) => Iteration::Runs(from),
            _ => Iteration::Unknown,
        };
        let dots = top_level(m, r, |t| matches!(t, ".." | "..="));
        if let Some(d) = dots.filter(|_| m.lang == Lang::Rust) {
            // `a..b`: the first iteration binds `a`, and `a >= b` never iterates.
            return between(
                self.eval((r.0, d)),
                number((d + 1, r.1)),
                m.text(d) == "..=",
            );
        }
        if m.lang == Lang::Python
            && m.text(r.0) == "range"
            && close_of(&m.toks, r.0 + 1) == Some(r.1)
            && !scan::rebound(m, "range")
        {
            return match split_commas(&m.toks, r.0 + 2, r.1 - 1, false)[..] {
                [stop] => between(Val::Num(0.0, Num::Int), number(stop), false),
                [start, stop] => between(self.eval(start), number(stop), false),
                _ => Iteration::Unknown,
            };
        }
        match self.eval(r) {
            Val::Empty | Val::EmptyMap | Val::Nil => Iteration::Never,
            Val::Str(s) if s.is_empty() => Iteration::Never,
            Val::Str(_) => Iteration::Runs(Val::Tainted),
            v if self.nonempty(r) => Iteration::Runs(if v == Val::Free { v } else { Val::Tainted }),
            _ => Iteration::Unknown,
        }
    }

    /// The range walks an untouched input. Its witness then holds elements: no condition on the
    /// path can contradict that choice, because every condition on a free input is unknown.
    fn nonempty(&self, r: Range) -> bool {
        let m = self.m;
        let mut lo = r.0;
        while matches!(m.text(lo), "&" | "mut" | "range") && lo + 1 < r.1 {
            lo += 1;
        }
        if m.text(lo) == "Object" && m.text(lo + 1) == "." && m.lang == Lang::Web {
            lo += 2;
        }
        let Some(name) = m.ident(lo) else {
            return false;
        };
        if m.text(lo + 1) == "(" && close_of(&m.toks, lo + 1) == Some(r.1) {
            let keeps = match m.lang {
                Lang::Python => matches!(
                    name,
                    "enumerate" | "reversed" | "sorted" | "list" | "tuple" | "iter" | "set"
                ),
                Lang::Web => matches!(name, "keys" | "values" | "entries"),
                _ => false,
            };
            return keeps
                && !scan::rebound(m, name)
                && split_commas(&m.toks, lo + 2, r.1 - 1, false)
                    .first()
                    .is_some_and(|&arg| self.nonempty(arg));
        }
        let holds = |p: &Param<'_>| p.name == name && holds_elements(&p.ty, m.lang);
        if self.env.contains_key(name) || !self.params.iter().any(holds) {
            return false;
        }
        let mut i = lo + 1;
        while i < r.1 {
            let adaptor = m.text(i) == "."
                && matches!(
                    m.text(i + 1),
                    "iter"
                        | "iter_mut"
                        | "into_iter"
                        | "enumerate"
                        | "rev"
                        | "copied"
                        | "cloned"
                        | "chars"
                        | "bytes"
                        | "char_indices"
                        | "items"
                        | "keys"
                        | "values"
                        | "values_mut"
                        | "entries"
                        | "as_slice"
                        | "to_vec"
                        | "clone"
                        | "peekable"
                )
                && close_of(&m.toks, i + 2) == Some(i + 4);
            if !adaptor {
                return false;
            }
            i += 4;
        }
        i == r.1
    }

    /// `while`, `loop` and three-part `for`. The second result tells that the body never runs.
    fn while_loop(&mut self, header: Range, body: Range) -> (Step<'a>, bool) {
        let m = self.m;
        let first = top_level(m, header, |t| t == ";");
        let (init, cond, post) = match first {
            None => ((header.0, header.0), header, (header.1, header.1)),
            Some(semi) => {
                let end = top_level(m, (semi + 1, header.1), |t| t == ";").unwrap_or(header.1);
                let post = ((end + 1).min(header.1), header.1);
                ((header.0, semi), (semi + 1, end), post)
            }
        };
        let span = (header.0, body.1);
        self.push_scope();
        let step = if self.has(init) {
            self.enter_statement(init.0, init.1)
        } else {
            self.effect(init)
        };
        if step != Step::Passed {
            return (self.close_scope(step), false);
        }
        if self.has(post) {
            return (self.lost(), false);
        }
        if self.has(cond) {
            let step = self.looped(span, |s, _| s.enter(cond.0, cond.1));
            return (self.close_scope(step), false);
        }
        let unconditional = cond.0 >= cond.1;
        if self.has(body) {
            if !unconditional && let Some(step) = self.require(cond, Want::True) {
                return (self.close_scope(step), true);
            }
            let step = self.looped(span, |s, initial| {
                if !initial {
                    // `while let Some(x) = ..` binds another value each time.
                    let bound: Vec<_> = s
                        .scopes
                        .last()
                        .map_or(Vec::new(), |frame| frame.keys().copied().collect());
                    for name in bound {
                        s.taint(name);
                    }
                }
                s.walk_scoped(body)
            });
            return (self.close_scope(step), false);
        }
        if !unconditional {
            if let Some(step) = self.check_exit(cond) {
                return (self.close_scope(step), false);
            }
            if self.condition(cond) == Tri::False {
                self.pop_scope();
                return (Step::Passed, true);
            }
        }
        self.tainted |= scan::escapes(m, body);
        self.taint_writes(span);
        // A condition that survives every write holds forever, so only a `break` gets past it.
        self.tainted |= unconditional || self.condition(cond) == Tri::True;
        self.pop_scope();
        (Step::Passed, false)
    }

    /// `do { .. } while (c)` runs its body once before the first test.
    fn do_while(&mut self, at: usize) -> Option<(Step<'a>, usize)> {
        let m = self.m;
        let (body, next) = if m.text(at + 1) == "{" {
            let close = close_of(&m.toks, at + 1)?;
            ((at + 2, close - 1), close)
        } else {
            let end = scan::web_statement_end(m, at + 1, MAX_REC)?;
            ((at + 1, end), end)
        };
        let word = next + usize::from(m.text(next) == ";");
        let end = close_of(&m.toks, word + 1).filter(|_| m.text(word) == "while")?;
        let cond = (word + 2, end - 1);
        let span = (at, end);
        if self.has(body) {
            return Some((self.looped(span, |s, _| s.walk_scoped(body)), end));
        }
        match self.walk_scoped(body) {
            Step::Passed => {}
            Step::Break(None, _) if !self.has(cond) => return Some((Step::Passed, end)),
            Step::Continue(..) => self.tainted = true,
            step => return Some((step, end)),
        }
        if self.has(cond) {
            return Some((self.looped(span, |s, _| s.enter(cond.0, cond.1)), end));
        }
        if let Some(step) = self.check_exit(cond) {
            return Some((step, end));
        }
        if self.condition(cond) != Tri::False {
            self.tainted |= scan::escapes(m, body);
            self.taint_writes(span);
            self.tainted |= self.condition(cond) == Tri::True;
        }
        Some((Step::Passed, end))
    }

    /// `try`, its handlers, `else` and `finally`.
    fn attempt(&mut self, at: usize) -> Option<(Step<'a>, usize)> {
        let m = self.m;
        let block = |from: usize| {
            let open = block_open(m, from)?;
            Some((open, (open + 1, close_of(&m.toks, open)? - 1)))
        };
        let (_, body) = block(at + 1)?;
        let mut end = body.1 + 1;
        let mut handlers: Vec<(Range, Range)> = Vec::new();
        let (mut orelse, mut finally) = (None, None);
        while finally.is_none() {
            let word = m.text(end);
            if !matches!(word, "except" | "catch" | "else" | "finally") {
                break;
            }
            let (open, inner) = block(end + 1)?;
            match word {
                "else" => orelse = Some(inner),
                "finally" => finally = Some(inner),
                _ => handlers.push(((end + 1, open), inner)),
            }
            end = inner.1 + 1;
        }
        if self.has(body) {
            return Some((self.walk_scoped(body), end));
        }
        if let Some((head, inner)) = handlers.iter().find(|h| self.has(h.1)) {
            // Only an exception gets here, from an unknown point of the body.
            self.tainted = true;
            self.taint_writes(body);
            for name in (head.0..head.1).filter_map(|i| m.ident(i)) {
                self.taint(name);
            }
            return Some((self.walk_scoped(*inner), end));
        }
        let before = self.env.clone();
        let mut step = self.walk_scoped(body);
        if let Some(e) = orelse.filter(|_| step == Step::Passed) {
            step = self.walk_scoped(e);
            if self.has(e) {
                return Some((step, end));
            }
        }
        let leaves = |r: Range| scan::exits(m, r);
        let throws = raises(m, body) || leaves(body) || step != Step::Passed;
        let final_site = finally.is_some_and(|f| self.has(f));
        if throws && (!handlers.is_empty() || final_site) {
            self.env = before;
            self.taint_writes((at, end));
            if !final_site {
                self.tainted |= step != Step::Passed
                    || leaves(body)
                    || orelse.is_some_and(leaves)
                    || handlers.iter().any(|h| leaves(h.1));
            }
            step = Step::Passed;
        }
        if let Some(f) = finally {
            let last = self.walk_scoped(f);
            if last != Step::Passed {
                step = last;
            }
        }
        Some((step, end))
    }

    /// Python `with a as x, b as y:`.
    fn with(&mut self, at: usize) -> Option<(Step<'a>, usize)> {
        let m = self.m;
        let open = block_open(m, at + 1)?;
        let close = close_of(&m.toks, open)?;
        let (header, body) = ((at + 1, open - 1), (open + 1, close - 1));
        if self.has(header) {
            return Some((self.enter(header.0, header.1), close));
        }
        if let Some(step) = self.check_exit(header) {
            return Some((step, close));
        }
        self.taint_writes(header);
        for i in (header.0..header.1).filter(|&i| m.text(i) == "as") {
            let stop = (i + 1..header.1)
                .find(|&k| matches!(m.text(k), "," | ")") && !matches!(m.text(i + 1), "(" | "["))
                .unwrap_or(header.1);
            for name in target_names(m, (i + 1, stop)) {
                self.taint(name);
            }
        }
        // `with suppress(E):` continues after a failure inside the block.
        let swallows = (header.0..header.1)
            .filter_map(|i| m.ident(i))
            .any(|n| matches!(n, "suppress" | "raises" | "assertRaises"));
        if !swallows || self.has(body) {
            self.tainted |= swallows;
            return Some((self.walk_scoped(body), close));
        }
        self.tainted |= scan::exits(m, body);
        self.taint_writes(body);
        Some((Step::Passed, close))
    }

    /// Run a statement that does not contain the site.
    fn effect(&mut self, r: Range) -> Step<'a> {
        let m = self.m;
        let (lo, hi) = r;
        if lo >= hi {
            return Step::Passed;
        }
        let line = self.line(lo);
        match (m.lang, m.text(lo)) {
            (_, "break") => return Step::Break(scan::jump_label(m, lo, hi), line),
            (_, "continue") => return Step::Continue(scan::jump_label(m, lo, hi), line),
            (_, "return") | (Lang::Web, "throw") | (Lang::Python, "raise") => {
                return Step::Blocked(line);
            }
            (Lang::Go, "goto") => {
                // The label may be on either side of the site.
                self.tainted = true;
                return Step::Blocked(line);
            }
            (Lang::Python, "del" | "import" | "from" | "global" | "nonlocal") => {
                for name in target_names(m, (lo + 1, hi)) {
                    self.taint(name);
                }
                return Step::Passed;
            }
            _ => {}
        }
        // `go f(d)` and `defer f(d)` run elsewhere.
        if !matches!((m.lang, m.text(lo)), (Lang::Go, "go" | "defer")) {
            let dropped = assignment_in(m, lo, hi)
                .is_none_or(|a| a.target.1 == a.target.0 + 1 && m.text(a.target.0) == "_");
            self.stopped |= self.may_stop(r, dropped);
        }
        if scan::terminates_at(m, lo) {
            return Step::Blocked(line);
        }
        if scan::assertion_at(m, lo) && !m.funcs.iter().any(|f| f.name == m.text(lo)) {
            return self.assertion(r);
        }
        self.assign(r)
    }

    fn assertion(&mut self, (lo, hi): Range) -> Step<'a> {
        let m = self.m;
        let head = m.text(lo);
        let open = lo + 1 + usize::from(m.text(lo + 1) == "!");
        let range = if m.lang == Lang::Python {
            (lo + 1, hi)
        } else {
            match close_of(&m.toks, open) {
                Some(close) => (open + 1, close - 1),
                None => return self.lost(),
            }
        };
        let parts = split_commas(&m.toks, range.0, range.1, false);
        let step = match (head.trim_start_matches("debug_"), &parts[..]) {
            (relation @ ("assert_eq" | "assert_ne"), [a, b, ..]) => {
                let exit = self.check_exit(*a).or_else(|| self.check_exit(*b));
                if exit.is_some() {
                    exit
                } else {
                    let (x, y) = (self.eval(*a), self.eval(*b));
                    let same = truth(&self.evaluator().equal("==", &x, &y), Lang::Rust);
                    let holds = if relation == "assert_eq" {
                        same
                    } else {
                        not(same)
                    };
                    self.tainted |= holds == Tri::Unknown;
                    (holds == Tri::False).then(|| Step::Blocked(self.line(lo)))
                }
            }
            (_, [cond, ..]) => self.require(*cond, Want::True),
            _ => return self.lost(),
        };
        self.taint_writes(range);
        match step {
            // Release builds drop the check, so it excludes nothing.
            Some(_) if head.starts_with("debug_") => {
                self.tainted = true;
                Step::Passed
            }
            Some(step) => step,
            None => Step::Passed,
        }
    }

    fn assign(&mut self, (lo, hi): Range) -> Step<'a> {
        let m = self.m;
        let declares = (lo..hi)
            .take_while(|&i| declaration_modifier(m.lang, m.text(i)))
            .any(|i| {
                matches!(m.text(i), "let" | "const") || (m.lang == Lang::Go && m.text(i) == "var")
            });
        let Some(a) = assignment_in(m, lo, hi) else {
            if let Some(step) = self.check_exit((lo, hi)) {
                return step;
            }
            self.taint_writes((lo, hi));
            if declares {
                let names = (lo..hi).find(|&i| m.text(i) == ":").unwrap_or(hi);
                // Go: `var m map[K]V` declares a nil map.
                let nil_map = m.lang == Lang::Go && m.text(lo + 2) == "map";
                for name in target_names(m, (lo, if nil_map { lo + 2 } else { names })) {
                    self.declare(name, if nil_map { Val::Nil } else { Val::Tainted });
                }
            }
            return Step::Passed;
        };
        let declares = declares || (a.op == ":=" && m.lang == Lang::Go);
        let mut rhs = (a.rhs, hi);
        let diverges = (m.text(lo) == "let" && m.lang == Lang::Rust)
            .then(|| let_else(m, a.rhs, hi))
            .flatten();
        if let Some(at) = diverges {
            rhs.1 = at;
        }
        let value = match self.assigned_value(rhs) {
            Err(step) => return step,
            Ok(_) if a.single_precision => Val::Tainted,
            Ok(v) => v,
        };
        self.taint_writes(rhs);
        if let Some(at) = diverges {
            return match self.pattern(a.target, &value) {
                Tri::True => Step::Passed,
                Tri::False => match self.block(at + 1) {
                    Some((step, _)) if step != Step::Passed => step,
                    _ => {
                        self.tainted = true;
                        Step::Passed
                    }
                },
                Tri::Unknown => {
                    self.tainted = true;
                    Step::Passed
                }
            };
        }
        let mut unwrapped = rhs;
        while unwrapped.0 + 2 <= unwrapped.1
            && m.text(unwrapped.0) == "("
            && close_of(&m.toks, unwrapped.0) == Some(unwrapped.1)
        {
            unwrapped = (unwrapped.0 + 1, unwrapped.1 - 1);
        }
        let shared_sources = |r: Range| -> Vec<&'a str> {
            if m.lang == Lang::Rust {
                return Vec::new();
            }
            let mut out = Vec::new();
            for k in r.0..r.1 {
                let Some(s) = m.ident(k) else { continue };
                if !self.shared(s) || m.text(k.wrapping_sub(1)) == "." {
                    continue;
                }
                // Explicit shallow copy (`xs.copy()`, `xs.slice()`, `xs.clone()`) breaks aliasing.
                if m.text(k + 1) == "."
                    && matches!(m.text(k + 2), "copy" | "slice" | "clone")
                    && m.text(k + 3) == "("
                {
                    continue;
                }
                if !out.contains(&s) {
                    out.push(s);
                }
            }
            out
        };
        let sources = shared_sources(unwrapped);
        if a.target.1 - a.target.0 == 1
            && let Some(name) = m.ident(a.target.0)
        {
            let v = if matches!(a.op, "=" | ":=") {
                for source in sources {
                    if source != name {
                        self.links.push((name, source));
                    }
                }
                value
            } else {
                let eval = self.evaluator();
                let old = eval.binding(name).unwrap_or(Val::Tainted);
                let v = eval.binary(a.op.trim_end_matches('='), old, value, a.target, rhs);
                if self.shared(name) {
                    // `xs += ys` extends the list in place.
                    self.taint(name);
                }
                v
            };
            if declares {
                self.declare(name, v);
            } else {
                self.set(name, v);
            }
            return Step::Passed;
        }
        // Multi-target and place assignments invalidate every written root,
        // including fresh names with no previous entry. What is stored in a
        // place can be changed through that place.
        for source in sources {
            self.taint(source);
        }
        for name in target_names(m, a.target) {
            if declares {
                self.declare(name, Val::Tainted);
            } else {
                self.taint(name);
            }
        }
        Step::Passed
    }

    /// Value of a right-hand side. An `if` or `match` with an exit inside runs as a statement, so
    /// that a known branch decides whether the exit is taken.
    fn assigned_value(&mut self, rhs: Range) -> Result<Val, Step<'a>> {
        let m = self.m;
        if m.lang == Lang::Rust && scan::exits(m, rhs) {
            let value = self.eval(rhs);
            let chain = (m.text(rhs.0) == "if")
                .then(|| if_chain(m, rhs.0))
                .flatten()
                .filter(|chain| chain.end == rhs.1);
            let step = match chain {
                Some(chain) => Some(self.chain(&chain)),
                None if m.text(rhs.0) == "match"
                    && block_open(m, rhs.0 + 1).and_then(|o| close_of(&m.toks, o))
                        == Some(rhs.1) =>
                {
                    self.switch(rhs.0).map(|(step, _)| step)
                }
                None => None,
            };
            match step {
                Some(Step::Passed) => return Ok(value),
                Some(step) => return Err(step),
                None => {}
            }
        }
        self.eval_effect(rhs)
    }

    /// Descend into a simple statement that contains the site.
    fn enter_statement(&mut self, lo: usize, hi: usize) -> Step<'a> {
        let m = self.m;
        let a = assignment_in(m, lo, hi).filter(|a| a.rhs <= self.site);
        let from = a.as_ref().map_or(lo, |a| a.rhs);
        if let Some(a) = a
            && m.lang == Lang::Rust
            && m.text(lo) == "let"
            && let Some(at) = let_else(m, a.rhs, hi)
            && at < self.site
        {
            // `let PAT = expr else { <site> }` needs a failed match.
            let value = match self.eval_effect((a.rhs, at)) {
                Err(step) => return step,
                Ok(v) => v,
            };
            self.taint_writes((a.rhs, at));
            match self.pattern(a.target, &value) {
                Tri::True => return Step::Blocked(self.line(lo)),
                Tri::False => {}
                Tri::Unknown => self.tainted = true,
            }
            let step = self.block(at + 1).map(|(step, _)| step);
            return step.unwrap_or_else(|| self.lost());
        }
        // Whatever runs first inside this statement may write.
        self.taint_writes((from, self.site));
        self.enter(from, hi)
    }

    /// Descend into the expression `[lo, hi)` that contains the site, applying short-circuits.
    fn enter(&mut self, lo: usize, hi: usize) -> Step<'a> {
        if self.depth >= MAX_REC {
            return self.lost();
        }
        self.depth += 1;
        let step = self.enter_inner(lo, hi);
        self.depth -= 1;
        self.located(step)
    }

    /// Everything evaluated in front of the site: the operands that decide whether it runs, and the
    /// rest of its own operand.
    fn meet(&mut self, needs: &[(Range, Want)], rest: Range) -> Option<Step<'a>> {
        for &(r, want) in needs {
            if let Some(step) = self.require(r, want) {
                return Some(step);
            }
        }
        self.check_exit(rest)
    }

    fn enter_inner(&mut self, lo: usize, hi: usize) -> Step<'a> {
        let m = self.m;
        let python = m.lang == Lang::Python;
        let mut needs: Vec<(Range, Want)> = Vec::new();
        // Start of the current ternary operand, disjunct and conjunct.
        let (mut segment, mut or_start, mut and_start) = (lo, lo, lo);
        let mut ternary: Vec<Range> = Vec::new();
        let mut in_clauses = false;
        let mut i = lo;
        while i < hi {
            if let Some(c) = scan::closure_at(m, i, hi) {
                if self.has(c.body) {
                    if let Some(step) = self.meet(&needs, (and_start, i)) {
                        return step;
                    }
                    return self.enter_closure(i, &c);
                }
                if self.has((i, c.body.1)) {
                    return self.lost();
                }
                i = c.body.1.max(i + 1);
                continue;
            }
            let head = m.text(i);
            let group = matches!(head, "(" | "[" | "{");
            let mut stop = i + 1;
            if group {
                stop = close_of(&m.toks, i).unwrap_or(hi).min(hi);
            }
            if self.site == i || (group && self.site < stop) {
                if let Some(step) = self.meet(&needs, (and_start, i)) {
                    return step;
                }
                if python && let Some(step) = self.clauses_after(stop, hi) {
                    return step;
                }
                if self.site == i || self.site + 1 == stop {
                    return Step::Arrived;
                }
                if m.lang == Lang::Web {
                    // `a?.f(<site>)` skips the arguments when `a` is missing.
                    self.tainted |= (receiver_start(m, i)..i).any(|k| m.text(k) == "?.");
                }
                if let Some(step) = self.callback(i, stop) {
                    return step;
                }
                return if head == "{" && m.lang == Lang::Rust {
                    self.walk(i + 1, stop - 1)
                } else {
                    self.enter_parts(i + 1, stop - 1)
                };
            }
            let nested = match (m.lang, head) {
                (Lang::Rust, "if") => if_chain(m, i).map(|chain| chain.end),
                (Lang::Rust, "match" | "loop" | "while" | "for") => {
                    block_open(m, i + 1).and_then(|open| close_of(&m.toks, open))
                }
                _ => None,
            };
            if let Some(end) = nested {
                if self.site < end {
                    if let Some(step) = self.meet(&needs, (and_start, i)) {
                        return step;
                    }
                    return self.statement(i, end).0;
                }
                i = end;
                continue;
            }
            match head {
                "for" if python => {
                    // `<element> for x in <source> if <condition>`
                    needs.clear();
                    in_clauses = true;
                    let source = top_level(m, (i, hi), |t| t == "in").map_or(hi, |k| k + 1);
                    let end = clause_end(m, source, hi);
                    if self.has((source, end)) {
                        (segment, or_start, and_start) = (source, source, source);
                        i = source;
                        continue;
                    }
                    match self.clause(i, hi) {
                        Err(step) => return step,
                        Ok(next) => stop = next,
                    }
                    (segment, or_start, and_start) = (stop, stop, stop);
                }
                "if" if python => {
                    let end = if in_clauses {
                        clause_end(m, i + 1, hi)
                    } else {
                        top_level(m, (i, hi), |t| t == "else").unwrap_or(hi)
                    };
                    needs.retain(|(r, _)| r.0 < segment);
                    if end < self.site {
                        if in_clauses {
                            if let Some(step) = self.require((i + 1, end), Want::True) {
                                return step;
                            }
                            stop = end;
                        } else {
                            // `x if c else <site>`
                            needs.push(((i + 1, end), Want::False));
                            stop = end + 1;
                        }
                    }
                    (segment, or_start, and_start) = (stop, stop, stop);
                }
                "&&" | "and" if python == (head == "and") => {
                    needs.push(((and_start, i), Want::True));
                    and_start = i + 1;
                }
                "||" | "or" if python == (head == "or") => {
                    needs.retain(|(r, _)| r.0 < or_start);
                    needs.push(((or_start, i), Want::False));
                    (or_start, and_start) = (i + 1, i + 1);
                }
                "??" => {
                    needs.retain(|(r, _)| r.0 < or_start);
                    needs.push(((or_start, i), Want::Nil));
                    (or_start, and_start) = (i + 1, i + 1);
                }
                "?" if m.lang == Lang::Web => {
                    needs.retain(|(r, _)| r.0 < segment);
                    ternary.push((segment, i));
                    needs.push(((segment, i), Want::True));
                    (segment, or_start, and_start) = (i + 1, i + 1, i + 1);
                }
                ":" if !ternary.is_empty() => {
                    if let Some(c) = ternary.pop() {
                        needs.retain(|(r, _)| r.0 < c.0);
                        needs.push((c, Want::False));
                    }
                    (segment, or_start, and_start) = (i + 1, i + 1, i + 1);
                }
                "," | "return" | ";" | ":" => {
                    needs.clear();
                    ternary.clear();
                    (segment, or_start, and_start) = (i + 1, i + 1, i + 1);
                }
                _ => {
                    if let Some((_, rhs)) = assignment_at(m, i, hi) {
                        needs.clear();
                        ternary.clear();
                        stop = rhs;
                        (segment, or_start, and_start) = (rhs, rhs, rhs);
                    }
                }
            }
            i = stop.max(i + 1);
        }
        Step::Passed
    }

    /// The body of a nested function. Unless `callback` knows that it runs, nobody may call it.
    fn enter_closure(&mut self, at: usize, c: &scan::Closure) -> Step<'a> {
        if self.running.take() != Some(at) {
            self.tainted = true;
            for name in (c.head.0..c.head.1).filter_map(|i| self.m.ident(i)) {
                self.env.insert(name, Val::Tainted);
            }
        }
        if self.m.text(c.body.0 - 1) == "{" {
            self.walk(c.body.0, c.body.1)
        } else {
            self.enter(c.body.0, c.body.1)
        }
    }

    /// Within a group only the comma-separated part holding the site matters.
    fn enter_parts(&mut self, lo: usize, hi: usize) -> Step<'a> {
        let m = self.m;
        if m.lang == Lang::Python && top_level(m, (lo, hi), |t| t == "for").is_some() {
            return self.enter(lo, hi);
        }
        // Rust closures carry commas inside `|a, b|`; keep their parameters in view.
        let mut closure = None;
        let mut i = lo;
        while i < hi && closure.is_none() {
            let nested = scan::closure_at(m, i, hi).filter(|_| m.lang == Lang::Rust);
            i = match (nested, m.text(i)) {
                (Some(c), _) if self.has(c.body) => {
                    closure = Some(i);
                    i
                }
                (Some(c), _) => c.body.1.max(i + 1),
                (None, "(" | "[" | "{") => close_of(&m.toks, i).unwrap_or(hi),
                _ => i + 1,
            };
        }
        let part = match closure {
            Some(at) => (at, hi),
            None => split_commas(&m.toks, lo, hi, false)
                .into_iter()
                .find(|r| self.has(*r))
                .unwrap_or((lo, hi)),
        };
        if lo < part.0 {
            for r in split_commas(&m.toks, lo, part.0 - 1, false) {
                if let Some(step) = self.check_exit(r) {
                    return step;
                }
            }
        }
        self.enter(part.0, part.1)
    }

    /// `receiver.map(|x| ... site ...)`: bind the payload, or block when nothing is iterated.
    fn callback(&mut self, open: usize, close: usize) -> Option<Step<'a>> {
        let m = self.m;
        if open < 2 || m.text(open) != "(" || !matches!(m.text(open - 2), "." | "?.") {
            return None;
        }
        let (runs_now, adapts) = match m.lang {
            Lang::Rust => (
                matches!(
                    m.text(open - 1),
                    "and_then"
                        | "map_or"
                        | "is_some_and"
                        | "for_each"
                        | "any"
                        | "all"
                        | "position"
                        | "find"
                        | "fold"
                        | "max_by_key"
                        | "min_by_key"
                        | "sort_by_key"
                        | "partition"
                        | "retain"
                ),
                matches!(
                    m.text(open - 1),
                    "map"
                        | "filter"
                        | "filter_map"
                        | "flat_map"
                        | "inspect"
                        | "take_while"
                        | "skip_while"
                ),
            ),
            Lang::Web => (
                matches!(
                    m.text(open - 1),
                    "map"
                        | "forEach"
                        | "filter"
                        | "some"
                        | "every"
                        | "find"
                        | "findIndex"
                        | "flatMap"
                ),
                false,
            ),
            _ => return None,
        };
        if !runs_now && !adapts {
            return None;
        }
        let at = (open + 1..self.site).find(|&i| {
            scan::closure_at(m, i, close - 1).is_some_and(|c| self.has(c.body) && self.site >= i)
        })?;
        let c = scan::closure_at(m, at, close - 1)?;
        let receiver = (receiver_start(m, open - 2), open - 2);
        let v = self.eval(receiver);
        if matches!(v, Val::Empty | Val::EmptyMap | Val::Nil) {
            return Some(Step::Blocked(self.line(open)));
        }
        // A concrete scalar is the payload of an `Option`.
        let payload = !matches!(v, Val::Free | Val::Tainted);
        let end = statement_end(m, close, m.toks.len());
        let consumed = (close..end).any(|k| {
            m.text(k) == "."
                && matches!(
                    m.text(k + 1),
                    "collect"
                        | "sum"
                        | "product"
                        | "count"
                        | "fold"
                        | "max"
                        | "min"
                        | "last"
                        | "for_each"
                        | "any"
                        | "all"
                        | "next"
                )
        });
        if !payload && !((runs_now || consumed) && self.nonempty(receiver)) {
            return None;
        }
        let names: Vec<_> = split_commas(&m.toks, c.head.0, c.head.1, false)
            .into_iter()
            .flat_map(|(a, b)| {
                let end = top_level(m, (a, b), |t| t == ":").unwrap_or(b);
                target_names(m, (a, end))
            })
            .collect();
        let bound = if payload || v == Val::Free {
            v
        } else {
            Val::Tainted
        };
        for name in &names {
            let single = names.len() == 1;
            self.set(name, if single { bound.clone() } else { Val::Tainted });
        }
        self.running = Some(at);
        None
    }

    /// Conditions written after the expression: `x if c else y`, `[x for v in xs if c if d]`.
    fn clauses_after(&mut self, from: usize, hi: usize) -> Option<Step<'a>> {
        let m = self.m;
        let mut in_clauses = false;
        let mut after_colon = false;
        let mut i = from;
        while i < hi {
            i = match m.text(i) {
                "," => return None,
                ":" if !in_clauses => {
                    after_colon = true;
                    i + 1
                }
                "(" | "[" | "{" => close_of(&m.toks, i).unwrap_or(hi),
                "for" => {
                    in_clauses = true;
                    match self.clause(i, hi) {
                        Err(step) => return Some(step),
                        Ok(next) => next,
                    }
                }
                "if" if in_clauses => {
                    let end = clause_end(m, i + 1, hi);
                    if let Some(step) = self.require((i + 1, end), Want::True) {
                        return Some(step);
                    }
                    end
                }
                "if" if after_colon => {
                    // Value-side ternary in `{key: val if c else alt}` never guards `key`.
                    top_level(m, (i, hi), |t| matches!(t, "for" | ",")).unwrap_or(hi)
                }
                "if" => {
                    let end = top_level(m, (i, hi), |t| t == "else").unwrap_or(hi);
                    if let Some(step) = self.require((i + 1, end), Want::True) {
                        return Some(step);
                    }
                    end
                }
                // The other value of the conditional does not run.
                "else" => top_level(m, (i, hi), |t| matches!(t, "for" | ",")).unwrap_or(hi),
                _ => i + 1,
            };
        }
        None
    }

    /// `for x in xs` of a comprehension. Returns where the next clause starts.
    fn clause(&mut self, at: usize, hi: usize) -> Result<usize, Step<'a>> {
        let m = self.m;
        let Some(word) = top_level(m, (at, hi), |t| t == "in") else {
            self.tainted = true;
            return Ok(hi);
        };
        let end = clause_end(m, word + 1, hi);
        let source = (word + 1, end);
        if let Some(step) = self.check_exit(source) {
            return Err(step);
        }
        let first = match self.iteration(source) {
            Iteration::Never => return Err(Step::Blocked(self.line(at))),
            Iteration::Runs(v) => v,
            Iteration::Unknown => {
                self.tainted = true;
                Val::Tainted
            }
        };
        let names: Vec<_> = (at + 1..word).filter_map(|i| m.ident(i)).collect();
        for name in &names {
            let v = if names.len() == 1 {
                first.clone()
            } else {
                Val::Tainted
            };
            self.set(name, v);
        }
        Ok(end)
    }
}

/// End of a comprehension clause: the next `for` or `if`.
fn clause_end(m: &Module<'_>, from: usize, hi: usize) -> usize {
    top_level(m, (from, hi), |t| matches!(t, "for" | "if" | "async")).unwrap_or(hi)
}

/// Anything but plain copies of names and literals can raise.
fn raises(m: &Module<'_>, r: Range) -> bool {
    (r.0..r.1).any(|i| {
        let t = &m.toks[i];
        match t.kind {
            Kind::Num | Kind::Str | Kind::Char | Kind::Layout => false,
            Kind::Ident => matches!(
                t.text,
                "await" | "new" | "throw" | "raise" | "yield" | "import" | "del" | "in" | "assert"
            ),
            Kind::Punct => !matches!(t.text, "=" | ";" | ":" | "," | "{" | "}" | "+" | "-"),
            Kind::Template | Kind::Regex => true,
        }
    })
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
            matches!(p.kind, Kind::Ident | Kind::Num | Kind::Str) && !is_keyword(m.lang, p.text)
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

fn is_keyword(lang: Lang, t: &str) -> bool {
    matches!(t, "return" | "if" | "else")
        || declaration_modifier(lang, t)
        || match lang {
            Lang::Rust => matches!(t, "in" | "match" | "await" | "yield" | "as" | "move"),
            Lang::Go => t == "case",
            Lang::Web => matches!(
                t,
                "in" | "of" | "await" | "yield" | "case" | "as" | "typeof"
            ),
            Lang::Python => matches!(
                t,
                "in" | "and" | "or" | "not" | "await" | "yield" | "as" | "is"
            ),
        }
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
        // `d as usize - 1`
        if t == "as" && m.lang == Lang::Rust {
            lo -= 1;
            continue;
        }
        let boundary = m.toks[lo - 1].kind == Kind::Layout
            || is_keyword(m.lang, t)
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
            )
            // `a << b - c` shifts by the difference.
            || m.lang == Lang::Rust && matches!(t, "<<" | "&" | "^");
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

    #[test]
    fn neon_pass8_subranges_and_try_effects() {
        for (tag, source) in [
            ("typescript", "function f(x: number) { x >>> 1; }"),
            ("rust", "fn f(x: u32) { x >> 1; }"),
        ] {
            let file = SourceFile {
                rel_path: "test".into(),
                lang: tag,
                lines: vec![source.into()],
            };
            let m = Module::build(&file, source).unwrap();
            let f = &m.funcs[0];
            let env = Env::new();
            let mut eval = Eval::new(&m, &env, &f.params);
            for end in f.body.0 + 1..f.body.1 {
                let mut pos = f.body.0;
                eval.expr(&mut pos, end, 0);
                assert_eq!(pos, end, "expression crossed its end in {source}");
            }
        }
        for (prefix, expected) in [
            ("let _ = xs.first()?;", Reach::No(0)),
            ("let _ = Some(xs.first()?);", Reach::No(0)),
            ("let _ = [xs.first()?];", Reach::No(0)),
            ("let _ = (xs.first()?, 1);", Reach::No(0)),
            ("let _ = { xs.first()? };", Reach::No(0)),
            ("let _ = opaque!(xs.first()?);", Reach::Unknown),
            ("let _ = false && xs.first()?.is_empty();", Reach::Yes),
            ("let _ = true || xs.first()?.is_empty();", Reach::Yes),
            ("let _ = flag && xs.first()?.is_empty();", Reach::Unknown),
            ("let _ = opt?;", Reach::Unknown),
            ("let _ = opaque()?;", Reach::Unknown),
        ] {
            let src = format!(
                "fn f(xs: &[String], d: u32, opt: Option<u32>, flag: bool) -> Option<u32> {{ {prefix} Some(1 / d) }}"
            );
            let (reach, _) = probe("rust", &src, "/", &[("xs", Val::Empty), ("d", ZERO)]);
            assert_eq!(reach, expected, "{prefix}");
        }
    }

    #[test]
    fn neon_pass8_expression_whitelist() {
        for (lang, expr, expected) in [
            ("python", "-3.0 % 0.0", Val::Tainted),
            ("go", "map[string]int{\"k\": 1}", Val::Tainted),
            ("go", "int8(255)", Val::Num(-1.0, Num::Int)),
            ("go", "uint16(-1)", Val::Num(65535.0, Num::Uint)),
            ("go", "0644", Val::Num(420.0, Num::Int)),
            ("python", "-1 % 2", Val::Num(1.0, Num::Int)),
            ("python", "1 % -2", Val::Num(-1.0, Num::Int)),
            ("python", "set('aa')", Val::Tainted),
            ("rust", "Some(None)", Val::Tainted),
            ("rust", "vec![1]", Val::Tainted),
            ("rust", "matches!(1, 1)", Val::Tainted),
            ("rust", "4503599627370496u64 * 2u64", Val::Tainted),
            (
                "rust",
                "9007199254740990u64 + 1u64",
                Val::Num(9007199254740991.0, Num::Uint),
            ),
            ("rust", "0.to_string()", Val::Str("0".into())),
            ("typescript", "0.toString()", Val::Str("0".into())),
            (
                "typescript",
                "1 as Foo | Bar<string, number>[] & { a: (number) }",
                Val::Num(1.0, Num::Int),
            ),
            (
                "typescript",
                "1 satisfies (Foo | Bar<string, number>)[]",
                Val::Num(1.0, Num::Int),
            ),
            ("typescript", "/abc/", Val::Tainted),
            ("typescript", "`lit`", Val::Tainted),
            ("typescript", "null ?? 1", Val::Tainted),
            ("typescript", "false || true", Val::Tainted),
            ("rust", "true && false", Val::Bool(false)),
            ("typescript", "missing", Val::Tainted),
        ] {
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
            assert_eq!(
                Eval::new(&m, &Env::new(), &[]).range(0, hi),
                expected,
                "{expr}"
            );
        }
    }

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
    fn only_declared_parameters_can_supply_free_guards() {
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
            Reach::Unknown
        );
        // A parameter decides the branch only through a value, never by being free.
        let src = "fn f(t: u32, n: u32, verbose: bool) -> u32 { if verbose { return 0; } t / n }";
        let with = |verbose: Val| {
            let env = [("n", ZERO), ("verbose", verbose)];
            probe("rust", src, "/", &env).0
        };
        assert_eq!(zero_reaches("rust", src), Reach::Unknown);
        assert_eq!(with(Val::Free), Reach::Unknown);
        assert_eq!(with(Val::Bool(false)), Reach::Yes);
        assert!(matches!(with(Val::Bool(true)), Reach::No(_)));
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
        let src = "fn f(t: u32, n: u32) -> bool { t == 0 && t / n > 1 }";
        let with = |t: f64| {
            let env = [("n", ZERO), ("t", Val::Num(t, Num::Uint))];
            probe("rust", src, "/", &env).0
        };
        assert_eq!(zero_reaches("rust", src), Reach::Unknown);
        assert_eq!(with(0.0), Reach::Yes);
        assert!(matches!(with(1.0), Reach::No(_)));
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
        let clamped = Eval::new(&m, &env, &m.funcs[0].params).range(body.0, semi);
        assert!(matches!(clamped, Val::Num(n, _) if n.is_nan()));
        let maxed = Eval::new(&m, &env, &m.funcs[0].params).range(semi + 1, body.1 - 1);
        assert_eq!(maxed, Val::Num(0.0, Num::Real));
    }
}
