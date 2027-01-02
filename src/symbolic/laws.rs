//! Site finders and violation predicates for each defect law.
//!
//! A law only says where to look and what counts as a violation there. Guards, callers and value
//! flow are decided by [`crate::symbolic::replay`] and [`Program::settle`], so no law carries its own list of
//! accepted guard spellings.

use std::collections::{BTreeMap, HashSet};
use std::path::Path;

use crate::symbolic::comparator;
use crate::symbolic::concat::{
    Built, Components, Form, Part, all_numbers, built_at, chain_end, is_escape, words,
};
use crate::symbolic::defaults::{Container, Holds, Shared, Use};
use crate::symbolic::facts::Facts;
use crate::symbolic::lex::{Kind, Lang, close_of, interpolations, lex_expression, unescape};
use crate::symbolic::module::{Func, Module, Param, Ty, join, split_commas};
use crate::symbolic::paths::{self, ends_with_separator, is_separator};
use crate::symbolic::replay::{
    Env, Eval, Num, Reach, TryFlow, Val, expression_start, if_chain, operands, receiver_start,
    replay, replay_with_element, writes,
};
use crate::symbolic::rx::{Implicit, Precedence, anchor_precedence};
use crate::symbolic::scan::{self, statement_end, top_level};
use crate::symbolic::term::Term;
use crate::symbolic::{
    Arg, Claim, Law, Local, Obligation, Outcome, Program, Status, call_open, every, show, stronger,
    witness_env, witnesses,
};

type Range = (usize, usize);

pub fn run(p: &Program<'_>) -> Vec<Obligation> {
    let per_module = crate::symbolic::par::map(p.modules.len(), p.source_bytes, |mi| {
        let mut laws = Laws { p, out: Vec::new() };
        laws.module(mi);
        laws.out
    });
    let mut laws = Laws {
        p,
        out: per_module.into_iter().flatten().collect(),
    };
    laws.siblings();
    laws.out
}

struct Laws<'p, 'a> {
    p: &'p Program<'a>,
    out: Vec<Obligation>,
}

/// Tokens of `range` plus, transitively, the right-hand sides of locals it uses.
pub fn flow(m: &Module<'_>, body: Range, range: Range) -> Vec<usize> {
    let mut out = Vec::new();
    let mut seen: HashSet<&str> = HashSet::new();
    let mut work = vec![range];
    while let Some((lo, hi)) = work.pop() {
        for i in lo..hi.min(m.toks.len()) {
            out.push(i);
            let Some(name) = m.ident(i) else {
                continue;
            };
            if matches!(m.text(i.wrapping_sub(1)), "." | "?.") || !seen.insert(name) {
                continue;
            }
            for &k in m.occurrences(name, body) {
                if matches!(m.text(k.wrapping_sub(1)), "." | "?.") {
                    continue;
                }
                let mut eq = k + 1;
                if m.text(eq) == ":" {
                    while eq < body.1 && !matches!(m.text(eq), "=" | ";" | "," | ")" | "{") {
                        eq += 1;
                    }
                }
                if matches!(m.text(eq), "=" | ":=" | "+=") {
                    let end = (eq + 1..body.1)
                        .scan(0i32, |depth, j| {
                            match m.text(j) {
                                "(" | "[" | "{" => *depth += 1,
                                ")" | "]" | "}" => *depth -= 1,
                                _ => {}
                            }
                            Some((j, *depth))
                        })
                        .find(|&(j, depth)| depth < 0 || (depth == 0 && m.text(j) == ";"))
                        .map_or(body.1, |(j, _)| j);
                    work.push((eq + 1, end));
                } else if let Some(source) = binding_source(m, body, k) {
                    work.push(source);
                }
            }
        }
    }
    out
}

/// Where a pattern-bound name gets its value: `if let Some(n) = src`, `match src { Some(n) => .. }`,
/// `src.map(|n| ..)` and `for n in src`.
fn binding_source(m: &Module<'_>, body: Range, k: usize) -> Option<Range> {
    let near = body.0.max(k.saturating_sub(12));
    let head = (near..k)
        .rev()
        .take_while(|&j| !matches!(m.text(j), ";" | "{" | "}" | "=" | "=>"))
        .find(|&j| matches!(m.text(j), "let" | "for" | "|"))
        .map(|j| (j, m.text(j)));
    let until = |from: usize, stops: &[&str]| {
        let mut j = from;
        while j < body.1 && !stops.contains(&m.text(j)) {
            j = match m.text(j) {
                "(" | "[" => close_of(&m.toks, j).unwrap_or(body.1),
                _ => j + 1,
            };
        }
        j
    };
    match head {
        Some((_, "let")) => {
            let eq = until(k + 1, &["=", ";", "{"]);
            (m.text(eq) == "=").then(|| (eq + 1, until(eq + 1, &["{", ";", "else", "&&"])))
        }
        Some((_, "for")) => {
            let word = until(k + 1, &["in", "of", "range", ";", "{"]);
            matches!(m.text(word), "in" | "of" | "range")
                .then(|| (word + 1, until(word + 1, &["{", ";", ":"])))
        }
        Some((bar, _)) if matches!(m.text(k + 1), "|" | "," | ")" | ":") => {
            let open = bar.checked_sub(1 + usize::from(m.text(bar.wrapping_sub(1)) == "move"))?;
            (m.text(open) == "(" && m.text(open.checked_sub(2)?) == ".")
                .then(|| (receiver_start(m, open - 2), open - 2))
        }
        _ => {
            let arrow = until(k + 1, &["=>", ";", "{", "}", "=", ","]);
            if m.text(arrow) != "=>" {
                return None;
            }
            let mut depth = 0i32;
            let open = (body.0..k).rev().find(|&j| {
                match m.text(j) {
                    ")" | "]" | "}" => depth += 1,
                    "(" | "[" | "{" => depth -= 1,
                    _ => {}
                }
                depth < 0 && m.text(j) == "{"
            })?;
            let keyword = (body.0..open)
                .rev()
                .take(40)
                .find(|&j| m.text(j) == "match")?;
            Some((keyword + 1, open))
        }
    }
}

fn uses(m: &Module<'_>, toks: &[usize], name: &str) -> bool {
    toks.iter()
        .any(|&i| m.ident(i) == Some(name) && !matches!(m.text(i.wrapping_sub(1)), "." | "?."))
}

fn uses_any(m: &Module<'_>, toks: &[usize], names: &[&str]) -> bool {
    toks.iter()
        .any(|&i| m.ident(i).is_some_and(|t| names.contains(&t)))
}

/// Every operation of the expression hands a NaN element on as NaN.
fn keeps_nan(m: &Module<'_>, source: &[usize]) -> bool {
    const COPIES: &[&str] = &[
        "iter",
        "iter_mut",
        "into_iter",
        "as_slice",
        "as_mut_slice",
        "to_vec",
        "to_owned",
        "clone",
        "cloned",
        "copied",
        "collect",
        "rev",
    ];
    let mapped: Vec<Range> = source
        .iter()
        .filter_map(|&k| comparator::mapped(m, k))
        .map(|(range, _)| range)
        .collect();
    source.iter().all(|&k| {
        if mapped.iter().any(|&(a, b)| (a..b).contains(&k)) {
            return true;
        }
        let Some(name) = m.ident(k) else {
            return true;
        };
        let called = m.text(k + 1) == "(" || (m.text(k + 1) == "::" && m.text(k + 2) == "<");
        !matches!(name, "if" | "match")
            && m.text(k + 1) != "!"
            && (!called || COPIES.contains(&name))
    })
}

fn guard(m: &Module<'_>, line: usize) -> Local {
    Local::Safe(format!(
        "excluded by the condition at {}:L{}",
        m.rel,
        line + 1
    ))
}

const NAN_FILTERS: &[&str] = &[
    "is_nan",
    "is_finite",
    "is_normal",
    "total_cmp",
    "NotNan",
    "OrderedFloat",
];

const PATH_APIS: &[&str] = &[
    "realpath",
    "realpathSync",
    "abspath",
    "normpath",
    "resolve",
    "normalize",
    "canonicalize",
    "to_string_lossy",
    "expanduser",
    "EvalSymlinks",
    "Abs",
    "Clean",
    "Join",
];

const CONTAINERS: &[&str] = &[
    "Map",
    "Set",
    "WeakMap",
    "Record",
    "HashMap",
    "HashSet",
    "BTreeMap",
    "BTreeSet",
    "IndexMap",
    "dict",
    "set",
    "defaultdict",
    "OrderedDict",
    "Counter",
    "Dict",
    "map",
    "DashMap",
    "LRUCache",
];

/// The names tried as counterexamples.
const PROTOTYPE_KEYS: &[&str] = &[
    "constructor",
    "toString",
    "valueOf",
    "hasOwnProperty",
    "__proto__",
];

/// Everything an object literal inherits. Excluding these names excludes every violation.
const OBJECT_MEMBERS: &[&str] = &[
    "constructor",
    "toString",
    "valueOf",
    "hasOwnProperty",
    "__proto__",
    "isPrototypeOf",
    "propertyIsEnumerable",
    "toLocaleString",
    "__defineGetter__",
    "__defineSetter__",
    "__lookupGetter__",
    "__lookupSetter__",
];

impl<'a> Laws<'_, 'a> {
    fn emit(&mut self, law: Law, mi: usize, tok: usize, witness: String, outcome: Option<Outcome>) {
        let Some((status, reason)) = outcome else {
            return;
        };
        let (status, reason) = match status {
            Status::Proved if law.raises() && self.p.handled(mi, tok) => (
                Status::Open,
                "a handler around the site may take the failure".into(),
            ),
            _ => (status, reason),
        };
        let m = &self.p.modules[mi];
        let symbol = self
            .p
            .func_at(mi, tok)
            .map_or("<module>", |f| m.funcs[f].name)
            .to_string();
        self.out.push(Obligation {
            law,
            status,
            file: m.rel.to_string(),
            line: m.toks.get(tok).map_or(1, |t| t.line + 1),
            symbol,
            witness,
            reason,
        });
    }

    fn module(&mut self, mi: usize) {
        let m = &self.p.modules[mi];
        for i in 0..m.toks.len() {
            match m.toks[i].kind {
                Kind::Regex => self.regex(mi, i),
                Kind::Str | Kind::Template => {
                    self.regex(mi, i);
                    self.composite_key(mi, i);
                }
                Kind::Punct => match (m.lang, m.text(i)) {
                    (Lang::Rust | Lang::Go | Lang::Python, "/" | "%" | "//") => {
                        self.division(mi, i)
                    }
                    (Lang::Rust, "-") => self.subtraction(mi, i),
                    (Lang::Rust, "[") => self.slice(mi, i),
                    (Lang::Go, "[") => self.nil_map(mi, i),
                    (Lang::Web, "=") => self.prototype(mi, i),
                    _ => {}
                },
                Kind::Ident => match m.text(i) {
                    "startswith" | "startsWith" | "starts_with" | "HasPrefix" => {
                        self.path_prefix(mi, i);
                    }
                    "partial_cmp" if m.lang == Lang::Rust => self.nan_order(mi, i),
                    "assert" if m.lang == Lang::Rust => self.finite_assertion(mi, i),
                    "truncate" | "split_at" | "split_off" if m.lang == Lang::Rust => {
                        self.slice(mi, i + 1);
                    }
                    _ => {}
                },
                _ => {}
            }
        }
        if m.lang == Lang::Python {
            for fi in 0..m.funcs.len() {
                self.mutable_default(mi, fi);
            }
        }
    }

    // ---- L1: anchors and alternation -------------------------------------------------------

    fn regex(&mut self, mi: usize, i: usize) {
        let m = &self.p.modules[mi];
        let t = &m.toks[i];
        if !(t.text.contains('^') || t.text.contains('$')) {
            return;
        }
        let has_literal_pipe = t.text.contains('|');
        let is_dynamic_template = t.kind == Kind::Template
            || (m.lang == Lang::Python
                && t.kind == Kind::Str
                && m.text(i + 1) == "."
                && m.text(i + 2) == "format");
        if !has_literal_pipe
            && !(is_dynamic_template
                && (t.text.contains("${") || (m.lang == Lang::Python && t.text.contains('{'))))
        {
            return;
        }
        let Some(usage) = regex_usage(m, i) else {
            return;
        };
        let raw_pattern = if t.kind == Kind::Regex {
            t.text.to_string()
        } else {
            unescape(t)
        };
        let mut guarded = false;
        let pattern = if has_literal_pipe {
            raw_pattern
        } else {
            match materialize_joined_alt(m, self.p.func_at(mi, i), i, &raw_pattern) {
                Some(mat) => {
                    guarded = mat.1;
                    mat.0
                }
                None => return,
            }
        };
        let implicit = match usage {
            Usage::Decides(implicit) => implicit,
            _ => Implicit::None,
        };
        let Some(result) = anchor_precedence(&pattern, implicit) else {
            return;
        };
        let (outcome, witness) = match (result, usage) {
            (Precedence::Consistent, _) => (
                (
                    Status::Discharged,
                    "anchors apply to every alternative".into(),
                ),
                String::new(),
            ),
            (Precedence::Symmetric, _) => (
                (
                    Status::Discharged,
                    "both alternatives test the same class at opposite edges".into(),
                ),
                String::new(),
            ),
            (
                Precedence::Divergent { witness, .. } | Precedence::Ambiguous { witness, .. },
                Usage::Scans,
            ) => (
                (
                    Status::Discharged,
                    "scanning use: every alternative is matched independently".into(),
                ),
                format!("{witness:?}"),
            ),
            (Precedence::Divergent { witness, .. }, Usage::Decides(_)) if guarded => (
                (
                    Status::Open,
                    "a condition on the joined alternatives dominates the match".into(),
                ),
                format!("{witness:?}"),
            ),
            (Precedence::Divergent { witness, grouped }, Usage::Decides(_)) => (
                (
                    Status::Proved,
                    format!(
                        "the pattern accepts the witness, `{grouped}` rejects it (both matched)"
                    ),
                ),
                format!("{witness:?}"),
            ),
            (
                Precedence::Divergent { witness, grouped }
                | Precedence::Ambiguous { witness, grouped },
                _,
            ) => (
                (
                    Status::Open,
                    format!(
                        "differs from `{grouped}` on the witness; intent is not decidable here"
                    ),
                ),
                format!("{witness:?}"),
            ),
        };
        self.emit(Law::RegexAnchor, mi, i, witness, Some(outcome));
    }

    // ---- L2: composite keys ----------------------------------------------------------------

    fn composite_key(&mut self, mi: usize, i: usize) {
        let m = &self.p.modules[mi];
        let Some(built) = built_at(m, i) else {
            return;
        };
        let args: Vec<usize> = (0..built.parts.len())
            .filter(|&k| matches!(built.parts[k], Part::Arg { .. }))
            .collect();
        if args.len() < 2 || !is_key_use(self.p, mi, &built) {
            return;
        }
        let func = self.p.func_at(mi, i).map(|f| &m.funcs[f]);
        let between = |a: usize, b: usize| -> String {
            built.parts[a + 1..b]
                .iter()
                .map(|p| match p {
                    Part::Lit(s) => s.as_str(),
                    Part::Arg { .. } => "1",
                })
                .collect()
        };
        let gaps: Vec<String> = args.windows(2).map(|w| between(w[0], w[1])).collect();
        let delimiters = gaps.concat();
        let prose = delimiters.chars().any(|c| c.is_alphabetic());
        if prose {
            return;
        }
        // Text rarely contains a control character, but nothing here keeps it out.
        let control = delimiters.contains(|c: char| c.is_control());
        let facts = func.map(|f| Facts::at(m, f, i));
        let components = Components {
            m,
            func,
            facts: facts.as_ref(),
        };
        let classes: Vec<(usize, &str, Form)> = args
            .iter()
            .filter_map(|&k| match &built.parts[k] {
                Part::Arg { text, verb } => Some((k, text.as_str(), components.form(text, *verb))),
                Part::Lit(_) => None,
            })
            .collect();
        let forms: Vec<Form> = classes.iter().map(|c| c.2).collect();
        let numbers = all_numbers(&forms);
        let closed = forms.iter().filter(|f| f.excludes(&gaps, numbers)).count();
        if closed + 1 >= classes.len() {
            let reason =
                "at most one component can contain the delimiter, so the join decodes uniquely";
            self.emit(
                Law::KeyInjectivity,
                mi,
                i,
                String::new(),
                Some((Status::Discharged, reason.into())),
            );
            return;
        }
        let open: Vec<_> = classes.iter().filter(|c| c.2 == Form::Any).collect();
        let pair = match open[..] {
            [a, b, ..] => Some((a, b)),
            _ => None,
        };
        let (x, y) = match (pair, &classes[..]) {
            (Some((a, b)), _) => (a, b),
            (None, [a, .., b]) => (a, b),
            _ => return,
        };
        // enc("x·y","z") = enc("x","y·z") for any text `·` between the two components.
        let mid = between(x.0, y.0);
        let (left, right) = (
            (format!("x{mid}y"), "z".to_string()),
            ("x".to_string(), format!("y{mid}z")),
        );
        let encode = |p: &(String, String)| format!("{}{mid}{}", p.0, p.1);
        if encode(&left) != encode(&right) || left == right {
            return;
        }
        let witness = format!(
            "({a}={:?}, {b}={:?}) and ({a}={:?}, {b}={:?}) both encode to {:?}",
            left.0,
            left.1,
            right.0,
            right.1,
            encode(&left),
            a = x.1,
            b = y.1,
        );
        let outcome = match (pair, self.p.func_at(mi, i)) {
            _ if control => Some((
                Status::Open,
                "a control character separates the components; whether one can contain it is not \
                 decided here"
                    .into(),
            )),
            (Some((a, b)), Some(fi)) => {
                let f = &m.funcs[fi];
                let find = |t: &str| {
                    f.params
                        .iter()
                        .find(|p| p.name == t.trim_start_matches(['&', '*']))
                        .map(|p| p.name)
                };
                let (Some(x), Some(y)) = (find(a.1), find(b.1)) else {
                    return;
                };
                // Check the whole serialization. A repeated argument or a length
                // field can invalidate an algebraic collision on a substring.
                if x == y || args.len() != 2 {
                    return;
                }
                let run = |v: &(String, String)| {
                    let env = Env::from([(x, Val::Str(v.0.clone())), (y, Val::Str(v.1.clone()))]);
                    self.p
                        .tuple_reaches((mi, fi), i, &env, &super::Search::default())
                };
                let (l, r) = (run(&left), run(&right));
                Some(if l.0 == Status::Proved && r.0 == Status::Proved {
                    (
                        Status::Proved,
                        format!("both tuples replayed: {} and {}", l.1, r.1),
                    )
                } else {
                    (Status::Open, format!("{} / {}", l.1, r.1))
                })
            }
            _ => Some((
                Status::Open,
                "component types are unknown; the encoding itself is not injective".into(),
            )),
        };
        self.emit(Law::KeyInjectivity, mi, i, witness, outcome);
    }

    // ---- L3: path containment --------------------------------------------------------------

    fn path_prefix(&mut self, mi: usize, i: usize) {
        let m = &self.p.modules[mi];
        let Some((open, close)) = call_open(m, i) else {
            return;
        };
        let args = split_commas(&m.toks, open + 1, close - 1, false);
        let (target, base) = if m.text(i) == "HasPrefix" {
            let [a, b] = args[..] else {
                return;
            };
            (a, b)
        } else {
            if m.text(i.wrapping_sub(1)) != "." || args.len() != 1 {
                return;
            }
            ((receiver_start(m, i - 1), i - 1), args[0])
        };
        let literal = base.1 - base.0 == 1 && matches!(m.toks[base.0].kind, Kind::Str | Kind::Char);
        if literal {
            return;
        }
        // A closure usually compares against a prefix computed by the function around it.
        let enclosing: Vec<&Func<'a>> = m.funcs.iter().filter(|f| f.contains(i)).collect();
        let body = enclosing
            .iter()
            .map(|f| f.body)
            .max_by_key(|b| b.1 - b.0)
            .unwrap_or((0, m.toks.len()));
        let from_param = |toks: &[usize]| {
            let mut params = enclosing.iter().flat_map(|f| &f.params);
            params.any(|p| uses(m, toks, p.name))
        };
        let traced = |toks: &[usize]| toks.len() > base.1 - base.0 || from_param(toks);
        let t_flow = flow(m, body, target);
        let mut b_flow = flow(m, body, base);
        if !traced(&b_flow) {
            b_flow = flow(m, (0, m.toks.len()), base);
        }
        // `const PREFIX = "snapshot."` names a file, not a directory.
        let sources = b_flow.get(base.1 - base.0..).unwrap_or(&[]);
        if !sources.is_empty() && sources.iter().all(|&k| m.toks[k].kind == Kind::Str) {
            return;
        }
        let path_typed = |toks: &[usize]| {
            let mut params = enclosing.iter().flat_map(|f| &f.params);
            params.any(|p| p.ty.contains("Path") && uses(m, toks, p.name))
        };
        let stringified =
            |r: Range| m.lang == Lang::Python && m.text(r.0) == "str" && m.text(r.0 + 1) == "(";
        let evidence = uses_any(m, &t_flow, PATH_APIS)
            || (path_typed(&t_flow) && path_typed(&b_flow))
            || (stringified(target) && stringified(base));
        if !evidence {
            return;
        }
        if m.lang == Lang::Rust {
            let reason = match paths::value(self.p, mi, i, target) {
                paths::Value::Path => Some((
                    Status::Discharged,
                    "`Path::starts_with` compares whole components",
                )),
                paths::Value::Text => None,
                paths::Value::Unknown => Some((
                    Status::Open,
                    "nothing here tells whether the receiver is a path or its text",
                )),
            };
            if let Some((status, reason)) = reason {
                let outcome = Some((status, reason.to_string()));
                self.emit(Law::PathPrefix, mi, i, String::new(), outcome);
                return;
            }
        }
        // A separator somewhere in the expression is not enough: `rstrip("/")` mentions one and
        // `abspath(join(root, "sub/"))` drops it again.
        let owner = self.p.func_at(mi, i).map(|fi| &m.funcs[fi]);
        let facts = owner.map(|f| Facts::at(m, f, i));
        let separated = ends_with_separator(facts.as_ref(), m, base);
        let mentions_separator = b_flow.iter().any(|&k| {
            let t = &m.toks[k];
            match t.kind {
                Kind::Str | Kind::Template | Kind::Char => {
                    // `os.path.join(root, "")` appends one.
                    let appended = t.text.is_empty() && m.text(k + 1) == ")";
                    appended
                        || t.text.contains(['/', '\\'])
                        || interpolations(t, m.lang).iter().any(|code| {
                            let inner = lex_expression(code, m.lang);
                            inner.iter().any(|t| t.is_ident() && is_separator(t.text))
                        })
                }
                Kind::Ident => is_separator(t.text),
                _ => false,
            }
        });
        let component_check = (body.0..body.1).any(|k| {
            m.text(k + 1) == "("
                && matches!(
                    m.text(k),
                    "is_relative_to"
                        | "relative_to"
                        | "commonpath"
                        | "relpath"
                        | "ancestors"
                        | "Rel"
                        | "relative"
                        | "strip_prefix"
                )
        });
        // Check boundary follow-up after `startsWith(base)` (e.g. `res[base.length] === '/'`, `charAt`, `endswith('/')`).
        let base_ident = (base.0..base.1)
            .rev()
            .find_map(|k| m.ident(k).filter(|_| m.text(k.wrapping_sub(1)) != "."));
        let target_ident = (target.0..target.1)
            .rev()
            .find_map(|k| m.ident(k).filter(|_| m.text(k.wrapping_sub(1)) != "."));
        let expr_end = (close..body.1)
            .find(|&k| matches!(m.text(k), ";" | "}"))
            .unwrap_or(body.1);
        let has_sep_lit = |lo: usize, hi: usize| {
            (lo..hi).any(|k| {
                let t = &m.toks[k];
                match t.kind {
                    Kind::Str | Kind::Char | Kind::Template => {
                        t.text.contains('/') || t.text.contains('\\')
                    }
                    Kind::Ident => matches!(
                        t.text,
                        "sep"
                            | "Separator"
                            | "PathSeparator"
                            | "MAIN_SEPARATOR"
                            | "MAIN_SEPARATOR_STR"
                    ),
                    _ => false,
                }
            })
        };
        let inspects_boundary = |lo: usize, hi: usize| {
            has_sep_lit(lo, hi)
                && (lo..hi).any(|k| {
                    matches!(
                        m.text(k),
                        "[" | "charAt" | "at" | "slice" | "as_bytes" | "bytes"
                    ) || (target_ident.is_some()
                        && m.ident(k) == target_ident
                        && matches!(m.text(k + 1), "[" | "."))
                })
        };
        // `if not full.startswith(base): return False` may be followed by the boundary check.
        let mut later = expr_end;
        let mut checked_later = false;
        while later < body.1 && !checked_later {
            let end = statement_end(m, later + 1, body.1);
            checked_later = target_ident.is_some_and(|t| m.mentions((later + 1, end), &[t]))
                && inspects_boundary(later + 1, end);
            later = end.max(later + 1);
        }
        let boundary_followup = checked_later
            || (matches!(m.text(close), "&&" | "and") && inspects_boundary(close + 1, expr_end));
        let base_end_guard = base_ident.is_some_and(|bn| {
            (body.0..i).any(|k| {
                m.ident(k) == Some(bn)
                    && m.text(k + 1) == "."
                    && matches!(m.text(k + 2), "endswith" | "endsWith" | "ends_with")
                    && has_sep_lit(k + 2, (k + 10).min(body.1))
            }) || (body.0..i).any(|k| {
                m.text(k) == "HasSuffix"
                    && (k + 1..(k + 10).min(body.1)).any(|j| m.ident(j) == Some(bn))
                    && has_sep_lit(k + 1, (k + 10).min(body.1))
            })
        });
        let (base_w, target_w) = ("/srv/app", "/srv/app_secret");
        let escapes = target_w.starts_with(base_w) && !Path::new(target_w).starts_with(base_w);
        let guard_replay = self.p.func_at(mi, i).and_then(|fi| {
            let f = &m.funcs[fi];
            let mut env = Env::new();
            for p in &f.params {
                if uses(m, &b_flow, p.name) {
                    env.insert(p.name, Val::Str(base_w.into()));
                } else if uses(m, &t_flow, p.name) {
                    env.insert(p.name, Val::Str(target_w.into()));
                }
            }
            if env.is_empty() {
                return None;
            }
            Some(replay(m, f.body, i, env).reach)
        });
        let non_public = self.p.func_at(mi, i).is_some_and(|fi| !m.funcs[fi].public);
        let outcome = if separated {
            (
                Status::Discharged,
                "the prefix ends with a separator".into(),
            )
        } else if component_check {
            (
                Status::Open,
                "a component-wise check occurs in this function; what it guards is not decided"
                    .into(),
            )
        } else if mentions_separator {
            (
                Status::Open,
                "the prefix involves a separator, but not provably at its end".into(),
            )
        } else if boundary_followup {
            (
                Status::Open,
                "a follow-up path/separator expression is applied after the prefix check".into(),
            )
        } else if matches!(guard_replay, Some(Reach::No(_) | Reach::Unknown)) {
            (
                Status::Open,
                "an enclosing path guard blocks or obscures the default witness; full containment not decided"
                    .into(),
            )
        } else if base_end_guard {
            (
                Status::Open,
                "the prefix is checked for a trailing separator before comparison".into(),
            )
        } else if !traced(&b_flow) {
            (
                Status::Open,
                "the prefix comes from outside this module and may end with a separator".into(),
            )
        } else if non_public {
            (
                Status::Open,
                "private helper; caller-side normalization is not modelled".into(),
            )
        } else if escapes {
            (
                Status::Proved,
                "string prefix holds, component prefix does not (both evaluated)".to_string(),
            )
        } else {
            return;
        };
        let witness = format!("base={base_w:?}, target={target_w:?}");
        self.emit(Law::PathPrefix, mi, i, witness, Some(outcome));
    }

    // ---- L4: NaN and partial orders ----------------------------------------------------------

    /// NaN propagation alone is valid IEEE behaviour. Check the asserted
    /// predicate on the *actual* clamped value after all guards and callers.
    fn finite_assertion(&mut self, mi: usize, i: usize) {
        let m = &self.p.modules[mi];
        if m.text(i + 1) != "!" || m.text(i + 2) != "(" {
            return;
        }
        let (Some(fi), Some(end)) = (self.p.func_at(mi, i), close_of(&m.toks, i + 2)) else {
            return;
        };
        let Some(&(lo, hi)) = split_commas(&m.toks, i + 3, end - 1, false).first() else {
            return;
        };
        let f = &m.funcs[fi];
        let deps = flow(m, f.body, (lo, hi));
        if !uses_any(m, &deps, &["is_finite", "is_nan"]) {
            return;
        }
        let facts = Facts::at(m, f, i);
        // Fail-fast entry precondition assertions directly on unchanged parameters
        // (e.g., `assert!(x.is_finite())`, `assert!(t_end.is_finite() && t_end >= 0.0)`)
        // intentionally reject invalid inputs rather than failing a post-transform contract.
        let mut saw_finite_call = false;
        let mut all_bare_param_preconds = true;
        for k in lo..hi {
            if matches!(m.text(k), "is_finite" | "is_nan")
                && m.text(k.wrapping_sub(1)) == "."
                && m.text(k + 1) == "("
            {
                saw_finite_call = true;
                let recv_end = k - 1;
                let recv_start = receiver_start(m, recv_end);
                let bare_param = recv_end == recv_start + 1
                    && m.ident(recv_start).is_some_and(|name| {
                        f.params.iter().any(|p| p.name == name) && facts.untouched(name)
                    });
                if !bare_param {
                    all_bare_param_preconds = false;
                    break;
                }
            }
        }
        if saw_finite_call && all_bare_param_preconds {
            return;
        }
        // `x.is_finite()` fails for three values of `x`, `!x.is_nan()` for one.
        let method = m.text(hi.wrapping_sub(3));
        let (operand, infinite) = match (m.text(lo), method) {
            (first, "is_finite") if first != "!" => (Some((lo, hi - 4)), true),
            ("!", "is_nan") => (Some((lo + 1, hi - 4)), false),
            _ => (None, false),
        };
        let source = operand
            .filter(|r| r.0 < r.1)
            .and_then(|r| float_source(&facts, r, infinite));
        for p in f
            .params
            .iter()
            .filter(|p| p.class == Ty::Float && uses(m, &deps, p.name))
        {
            let run = |values: &Env<'a>| {
                let arrival = replay(m, f.body, i, values.clone());
                match arrival.reach {
                    Reach::No(line) => guard(m, line),
                    Reach::Unknown => Local::Open,
                    Reach::Yes => match Eval::new(m, &arrival.env, &f.params).range(lo, hi) {
                        Val::Bool(false) if values.contains_key(p.name) => Local::Hit,
                        Val::Bool(true) => Local::Safe("the assertion holds on replay".into()),
                        _ => Local::Open,
                    },
                }
            };
            let exact = source == Some(FloatSource::Parameter(p.name));
            let settle = |n: f64| {
                let env = Env::from([(p.name, Val::Num(n, Num::Real))]);
                let claim = if exact {
                    Claim::exact(Law::FiniteResult)
                } else {
                    Claim::probe(Law::FiniteResult)
                };
                self.p.settle((mi, fi), &env, claim, &run)
            };
            let mut outcomes = vec![settle(f64::NAN)];
            if exact && infinite {
                outcomes.extend(
                    [f64::INFINITY, f64::NEG_INFINITY].map(|n| {
                        unproved(settle(n), "an infinite input still reaches the assertion")
                    }),
                );
            }
            self.emit(
                Law::FiniteResult,
                mi,
                i,
                format!("{}=NaN: {} = false", p.name, join(&m.toks, lo, hi)),
                every(outcomes),
            );
        }
    }

    fn nan_order(&mut self, mi: usize, i: usize) {
        let m = &self.p.modules[mi];
        let Some((open, close)) = call_open(m, i).filter(|_| m.text(i.wrapping_sub(1)) == ".")
        else {
            return;
        };
        if m.text(close) != "." || !matches!(m.text(close + 1), "unwrap" | "expect") {
            return;
        }
        let Some(fi) = self.p.func_at(mi, i) else {
            return;
        };
        let f = &m.funcs[fi];
        let receiver = (receiver_start(m, i - 1), i - 1);
        let argument = (open + 1, close - 1);
        let direct = flow(m, f.body, (receiver.0, close));
        let facts = Facts::at(m, f, i);
        let sources = [receiver, argument].map(|r| float_source(&facts, r, false));
        // Every operand is either never NaN or NaN exactly when one parameter is.
        let exact = sources.iter().all(Option::is_some);
        let mut best = None;
        let mut witness = String::new();
        let mut excluded = Vec::new();
        for p in &f.params {
            let outcome = if p.class == Ty::Float && uses(m, &direct, p.name) {
                let env = Env::from([(p.name, Val::Num(f64::NAN, Num::Real))]);
                let run = |e: &Env<'a>| {
                    let arrival = replay(m, f.body, i, e.clone());
                    match arrival.reach {
                        Reach::No(line) => guard(m, line),
                        Reach::Unknown => Local::Open,
                        Reach::Yes => {
                            let seen = [receiver, argument]
                                .map(|r| Eval::new(m, &arrival.env, &f.params).range(r.0, r.1));
                            let nan = |v: &Val| matches!(v, Val::Num(n, _) if n.is_nan());
                            if seen.iter().any(nan) {
                                Local::Hit
                            } else if seen.iter().all(|v| *v == Val::Free) {
                                Local::Unrelated
                            } else if seen.iter().any(|v| matches!(v, Val::Tainted | Val::Free)) {
                                Local::Open
                            } else {
                                Local::Safe("NaN is replaced before the comparison".into())
                            }
                        }
                    }
                };
                let related = sources.contains(&Some(FloatSource::Parameter(p.name)));
                let claim = if exact && related {
                    Claim::exact(Law::NanOrder)
                } else {
                    Claim::probe(Law::NanOrder)
                };
                let outcome = self.p.settle((mi, fi), &env, claim, &run);
                if exact && related {
                    excluded.push(outcome.clone());
                }
                outcome
            } else {
                self.nan_elements(mi, fi, p, i)
            };
            let improved = stronger(best.clone(), outcome);
            if improved != best {
                witness = if p.class == Ty::Float {
                    format!("{}=NaN: partial_cmp returns None", p.name)
                } else {
                    format!("{}=[NaN, 1.0]: partial_cmp returns None", p.name)
                };
                best = improved;
            }
        }
        if exact && best.as_ref().is_some_and(|b| b.0 != Status::Proved) {
            let clean = excluded.is_empty().then(|| {
                let reason = "NaN is replaced before the comparison";
                (Status::Discharged, reason.to_string())
            });
            best = clean.or_else(|| every(excluded)).or(best);
        }
        self.emit(Law::NanOrder, mi, i, witness, best);
    }

    /// Comparator closures over a float collection: the operands are elements, not parameters.
    fn nan_elements(&self, mi: usize, fi: usize, p: &Param<'a>, site: usize) -> Option<Outcome> {
        let m = &self.p.modules[mi];
        let f = &m.funcs[fi];
        // The comparison with both of its operands.
        let (_, end) = call_open(m, site)?;
        let receiver_of = (receiver_start(m, site - 1), site - 1);
        let floats = matches!(p.class, Ty::FloatSeq | Ty::Seq)
            && (["f64", "f32"].iter().any(|t| p.ty.contains(t))
                || self.float_field(&p.ty, m, (receiver_of.0, end)));
        if !floats {
            return None;
        }
        // The call whose closure holds the comparison: `<receiver>.sort_by(|a, b| ..)`.
        let mut depth = 0i32;
        let open = (f.body.0..site).rev().find(|&k| {
            match m.text(k) {
                ")" | "]" | "}" => depth += 1,
                "(" | "[" | "{" => depth -= 1,
                _ => {}
            }
            depth < 0 && m.text(k) == "(" && matches!(m.text(k + 1), "|" | "move")
        })?;
        let receiver = (receiver_start(m, open.checked_sub(2)?), open - 2);
        let source = flow(m, f.body, receiver);
        if !uses(m, &source, p.name) {
            return None;
        }
        let open_as = |reason: &str| Some((Status::Open, reason.to_string()));
        // Only the complete element type carries the wrapper contract.
        // A tuple, a field or a similarly named type may still expose a raw float.
        let element = comparator::element(&p.ty);
        let closure = scan::closure_at(
            m,
            open + 1 + usize::from(m.text(open + 1) == "move"),
            f.body.1,
        )
        .filter(|c| c.body.0 <= site && site < c.body.1)?;
        let parts = [receiver_of, (site + 2, end - 1)].map(|r| comparator::part(m, &closure, r));
        let wrapper = element.and_then(|t| {
            let (path, inner) = t.split_once('<')?;
            matches!(inner, "f32>" | "f64>").then_some(path.rsplit("::").next()?)
        });
        if let Some(wrapper @ ("NotNan" | "OrderedFloat")) = wrapper {
            // `a.partial_cmp(b)` compares the wrappers. `*a`, `a.0` and `a.into_inner()` compare the
            // floats inside, and an `OrderedFloat` may hold NaN. So may the result of a `map`.
            let whole = parts
                .iter()
                .all(|part| part.as_ref().is_some_and(|p| p.exact && p.path.is_empty()));
            if whole && !uses_any(m, &source, &["map"]) && keeps_nan(m, &source) {
                return Some((
                    Status::Discharged,
                    "the collection element type provides a total ordering".into(),
                ));
            }
            return open_as(if wrapper == "NotNan" {
                "the comparison unwraps elements that are never NaN"
            } else {
                "the comparison unwraps the ordered type and sees the raw float"
            });
        }
        if uses_any(m, &source, &["NotNan", "total_cmp", "OrderedFloat"])
            || uses_any(m, &source, NAN_FILTERS)
        {
            return open_as(
                "collection expression filters or compares floats; NaN-freeness not modelled",
            );
        }
        // Check comparator closure body itself (`open..site`) for explicit NaN guards or
        // IEEE self-inequality checks (`a != a || b != b`).
        let closure_slice: Vec<usize> = (open..site).collect();
        let conditional = (open..site).any(|k| {
            matches!(m.text(k), "if" | "match" | "return" | "&&" | "!=" | "==")
                || (m.text(k) == "||" && k > open + 1)
        });
        if uses_any(m, &closure_slice, NAN_FILTERS) || conditional {
            return open_as("comparator closure checks its elements before partial_cmp");
        }
        // The collection, and every local that stands for it, must reach the sort unchanged. A
        // method or function that may write to it can just as well remove the NaN values.
        let other_params: Vec<&str> = f
            .params
            .iter()
            .filter(|q| q.name != p.name)
            .map(|q| q.name)
            .collect();
        let mut alias_names: Vec<&str> = vec![p.name];
        for &k in &source {
            if let Some(id) = m.ident(k)
                && !other_params.contains(&id)
                && !alias_names.contains(&id)
                && m.text(k.wrapping_sub(1)) != "."
                && id.starts_with(|c: char| c.is_lowercase() || c == '_')
            {
                alias_names.push(id);
            }
        }
        let before = receiver.0.clamp(f.body.0, open);
        let changed = alias_names.iter().any(|name| {
            m.occurrences(name, (f.body.0, before)).iter().any(|&k| {
                let declared = matches!(m.text(k.wrapping_sub(1)), "let" | "mut" | ":");
                !declared
                    && (writes(m, k, before)
                        || scan::calls_mutator(m, k, before)
                        || scan::passed_on(m, k))
            })
        });
        // `for x in xs.iter_mut()` may replace elements, and `for x in xs` may check them. A test
        // such as `xs.iter().any(..)` matters only through a branch, which the replay decides.
        let inspected = m.mentions(
            (f.body.0, before),
            &["for", "for_each", "retain", "iter_mut"],
        );
        if changed || inspected {
            return open_as(
                "code in front of the sort may check or replace elements; its effect is not modelled",
            );
        }
        if !keeps_nan(m, &source) {
            return open_as("elements pass through code outside the model");
        }
        // Both sides must still be NaN when the element is, and the witness needs two elements.
        let maps: Vec<_> = source
            .iter()
            .filter_map(|&k| comparator::mapped(m, k))
            .map(|(_, part)| part)
            .collect();
        let float = |part: &comparator::Part<'a>| match (&maps[..], element) {
            ([], Some(ty)) => comparator::is_float(self.p, ty, &part.path),
            // `.map(|r| r.score.abs())` leaves a float. A plain field keeps its own fields.
            ([map], Some(ty)) if map.exact => {
                let path = [&map.path[..], &part.path[..]].concat();
                comparator::is_float(self.p, ty, &path)
            }
            ([map], Some(ty)) => {
                part.path.is_empty() && comparator::is_float(self.p, ty, &map.path)
            }
            _ => false,
        };
        let single = split_commas(&m.toks, closure.head.0, closure.head.1, true).len() == 1;
        let quiet = |r: Range| (r.0..r.1).all(|k| m.text(k) != "(");
        let compared = match &parts {
            [Some(a), Some(b)] => float(a) && float(b) && (single || a.param != b.param),
            [Some(a), None] => single && float(a) && quiet((site + 2, end - 1)),
            [None, Some(b)] => single && float(b) && quiet(receiver_of),
            [None, None] => false,
        };
        if !compared || !comparator::visits_elements(m.text(open - 1)) {
            return open_as(
                "the comparison sees values computed from the elements; whether NaN reaches it is \
                 not decided here",
            );
        }
        if super::documents_precondition(Law::NanOrder, &m.doc_of(f)) {
            return Some((
                Status::Discharged,
                "the function documents this precondition".into(),
            ));
        }
        // The elements are not represented, so a condition on the collection stays undecided.
        let env = Env::from([(p.name, Val::Tainted)]);
        let Some(chosen) = self.p.reaches((mi, fi), open, &env, &[]) else {
            return open_as("a condition in front of the sort is not decided by the model");
        };
        if f.public {
            Some((
                Status::Proved,
                format!(
                    "`{}` compares unchecked elements of `{}`{chosen}",
                    f.name, p.name
                ),
            ))
        } else {
            open_as("private function: element values are not known")
        }
    }

    /// `a.score.partial_cmp(..)` where the element type declares `score: f64`.
    fn float_field(&self, ty: &str, home: &Module<'a>, compared: Range) -> bool {
        let fields: Vec<&str> = (compared.0..compared.1)
            .filter(|&k| home.text(k.wrapping_sub(1)) == ".")
            .filter_map(|k| home.ident(k))
            .collect();
        words(ty).any(|name| {
            self.p
                .modules
                .iter()
                .filter(|m| m.lang == Lang::Rust)
                .any(|m| {
                    (0..m.toks.len()).any(|k| {
                        m.text(k) == "struct"
                            && m.text(k + 1) == name
                            && m.text(k + 2) == "{"
                            && close_of(&m.toks, k + 2).is_some_and(|end| {
                                (k + 3..end).any(|j| {
                                    fields.contains(&m.text(j))
                                        && m.text(j + 1) == ":"
                                        && matches!(m.text(j + 2), "f64" | "f32")
                                })
                            })
                    })
                })
        })
    }

    // ---- L5: numeric domains ---------------------------------------------------------------

    fn is_binary(m: &Module<'_>, i: usize) -> bool {
        i > 0
            && match m.toks[i - 1].kind {
                Kind::Ident => !matches!(
                    m.text(i - 1),
                    "return" | "in" | "if" | "else" | "match" | "and" | "or" | "not" | "yield"
                ),
                Kind::Num | Kind::Str | Kind::Template => true,
                Kind::Punct => matches!(m.text(i - 1), ")" | "]"),
                _ => false,
            }
    }

    fn division(&mut self, mi: usize, i: usize) {
        let m = &self.p.modules[mi];
        let formatting = matches!(m.toks[i.saturating_sub(1)].kind, Kind::Str | Kind::Template);
        if !Self::is_binary(m, i)
            || formatting
            || m.toks.get(i + 1).is_none_or(|t| t.kind == Kind::Num)
        {
            return;
        }
        let Some(fi) = self.p.func_at(mi, i) else {
            return;
        };
        let f = &m.funcs[fi];
        if m.lang == Lang::Python && m.text(i) == "%" {
            let left = (expression_start(m, i), i);
            let left_flow = flow(m, f.body, left);
            let lhs_is_str = f
                .params
                .iter()
                .any(|q| q.class == Ty::Str && uses(m, &left_flow, q.name));
            if lhs_is_str {
                return;
            }
        }
        let right = (i + 1, operand_end(m, i + 1, &["as"]));
        let used = flow(m, f.body, right);
        let check = |ops: Option<(Val, Val)>| match ops {
            Some((Val::Num(_, Num::Real), _)) if m.lang != Lang::Python => Local::Unrelated,
            Some((Val::Str(_) | Val::Empty | Val::EmptyMap, _)) => Local::Unrelated,
            Some((_, Val::Num(_, Num::Real))) if m.lang != Lang::Python => Local::Unrelated,
            Some((_, Val::Num(0.0, _))) => Local::Hit,
            Some((_, Val::Num(..))) => Local::Safe("the divisor is bounded away from zero".into()),
            Some((_, Val::Tainted)) => Local::Open,
            _ => Local::Unrelated,
        };
        let facts = Facts::at(m, f, i);
        let scalar = facts.parameter(right);
        let measure = facts.length_of(right);
        let mut best = None;
        let mut witness = String::new();
        for p in f.params.iter().filter(|p| uses(m, &used, p.name)) {
            let measured = used.iter().any(|&k| {
                matches!(m.text(k), "len" | "sum")
                    && m.text(k + 1) == "("
                    && m.text(k + 2) == p.name
            });
            // Float division by zero yields an infinity outside Python; it is not a failure.
            let total = p.class == Ty::Float && m.lang != Lang::Python;
            if total || (p.class == Ty::Untyped && !measured) {
                continue;
            }
            let run = |e: &Env<'a>| arithmetic(m, f, i, e, &check);
            let settle = |w: &Val, claim: Claim| {
                let env = witness_env(f, p.name, w);
                let mut outcome = self.p.settle((mi, fi), &env, claim, &run);
                // `ZeroDivisionError` for an explicit scalar divisor is ordinary Python contract.
                if m.lang == Lang::Python
                    && matches!(p.class, Ty::Int | Ty::Float)
                    && let Some((s @ Status::Proved, _)) = &mut outcome
                {
                    *s = Status::Open;
                }
                outcome
            };
            // The divisor is zero for these values of `p` and for no others.
            let zeros = if scalar == Some(p.name) {
                match p.class {
                    Ty::Uint => vec![Val::Num(0.0, Num::Uint)],
                    Ty::Int => vec![Val::Num(0.0, Num::Int)],
                    Ty::Float => vec![Val::Num(0.0, Num::Real)],
                    _ => Vec::new(),
                }
            } else if measure == Some(p.name) {
                empties(m.lang, p.class)
            } else {
                Vec::new()
            };
            let probes = if zeros.is_empty() {
                super::parameter_witnesses(m, f, p)
            } else {
                Vec::new()
            };
            let exact = zeros.split_first().map(|(first, rest)| {
                let rest = rest.iter().map(|w| {
                    let reason = format!("{}={} is not excluded", p.name, show(w));
                    unproved(settle(w, Claim::exact(Law::ZeroDivisor)), &reason)
                });
                let main = settle(first, Claim::exact(Law::ZeroDivisor));
                (first.clone(), every(std::iter::once(main).chain(rest)))
            });
            let sampled = probes.into_iter().take(3).map(|w| {
                let outcome = settle(&w, Claim::probe(Law::ZeroDivisor));
                (w, outcome)
            });
            for (w, outcome) in exact.into_iter().chain(sampled) {
                let improved = stronger(best.clone(), outcome);
                if improved != best {
                    witness = format!("{}={}", p.name, show(&w));
                    best = improved;
                }
            }
        }
        if matches!(best, Some((Status::Open, _))) && facts.nonzero(right) {
            let reason = "the divisor is not zero for any input";
            best = Some((Status::Discharged, reason.into()));
        }
        self.emit(Law::ZeroDivisor, mi, i, witness, best);
    }

    fn subtraction(&mut self, mi: usize, i: usize) {
        let m = &self.p.modules[mi];
        if !Self::is_binary(m, i) {
            return;
        }
        let Some(fi) = self.p.func_at(mi, i) else {
            return;
        };
        let f = &m.funcs[fi];
        let left = (expression_start(m, i), i);
        let right = (i + 1, operand_end(m, i + 1, &["as", "*", "/", "%"]));
        let used = flow(m, f.body, (left.0, right.1));
        let check = |ops: Option<(Val, Val)>| match ops {
            Some((Val::Num(a, ka), Val::Num(b, kb))) => {
                let unsigned = ka == Num::Uint || kb == Num::Uint;
                if ka == Num::Real || kb == Num::Real || !unsigned {
                    Local::Unrelated
                } else if a < b {
                    Local::Hit
                } else {
                    Local::Safe("the minuend is bounded from below".into())
                }
            }
            Some((Val::Tainted, _) | (_, Val::Tainted)) => Local::Open,
            _ => Local::Unrelated,
        };
        let run = |e: &Env<'a>| arithmetic(m, f, i, e, &check);
        let facts = Facts::at(m, f, i);
        let subtrahend = facts
            .constant(right)
            .filter(|k| (1.0..=64.0).contains(k) && k.fract() == 0.0);
        let scalar = facts.parameter(left);
        let measure = facts.length_of(left);
        let mut best = None;
        let mut witness = String::new();
        for p in f.params.iter().filter(|p| uses(m, &used, p.name)) {
            if !matches!(
                p.class,
                Ty::Uint | Ty::Seq | Ty::StrSeq | Ty::FloatSeq | Ty::Str
            ) {
                continue;
            }
            let settle = |w: &Val, claim: Claim| {
                self.p
                    .settle((mi, fi), &witness_env(f, p.name, w), claim, &run)
            };
            // `p - k` underflows exactly for `0..k`, `p.len() - 1` exactly for an empty `p`.
            let small: Vec<Val> = match subtrahend {
                Some(k) if scalar == Some(p.name) && p.class == Ty::Uint => (0..k as u32)
                    .map(|n| Val::Num(f64::from(n), Num::Uint))
                    .collect(),
                Some(1.0) if measure == Some(p.name) => empties(m.lang, p.class),
                _ => Vec::new(),
            };
            let outcomes: Vec<(Val, Option<Outcome>)> = match small.split_first() {
                Some((first, rest)) => {
                    let main = settle(first, Claim::exact(Law::UnsignedUnderflow));
                    let rest = rest.iter().map(|w| {
                        let reason = format!("{}={} is not excluded", p.name, show(w));
                        unproved(settle(w, Claim::exact(Law::UnsignedUnderflow)), &reason)
                    });
                    vec![(first.clone(), every(std::iter::once(main).chain(rest)))]
                }
                None => super::parameter_witnesses(m, f, p)
                    .into_iter()
                    .take(3)
                    .map(|w| {
                        let outcome = settle(&w, Claim::probe(Law::UnsignedUnderflow));
                        (w, outcome)
                    })
                    .collect(),
            };
            for (w, outcome) in outcomes {
                let improved = stronger(best.clone(), outcome);
                if improved != best {
                    witness = format!("{}={}", p.name, show(&w));
                    best = improved;
                }
            }
        }
        // `a - b` over two unsigned parameters is a relation, not a single bad value.
        let pair = [left, right].map(|r| {
            facts.parameter(r).filter(|name| {
                f.params
                    .iter()
                    .any(|p| p.name == *name && p.class == Ty::Uint)
            })
        });
        if let [Some(a), Some(b)] = pair
            && a != b
        {
            let env = Env::from([(a, Val::Num(0.0, Num::Uint)), (b, Val::Num(1.0, Num::Uint))]);
            let outcome = self
                .p
                .settle((mi, fi), &env, Claim::probe(Law::UnsignedUnderflow), &run)
                .map(|(s, r)| match s {
                    Status::Proved => (
                        Status::Open,
                        format!("relation {a} >= {b} is not enforced here"),
                    ),
                    _ => (s, r),
                });
            if outcome.is_some() {
                witness = format!("{a}=0, {b}=1");
                best = outcome;
            }
            let slot = |name: &str| f.params.iter().position(|p| p.name == name);
            if matches!(best, Some((Status::Open, _)))
                && let (Some(x), Some(y)) = (slot(a), slot(b))
                && self.p.every_call((mi, fi), |cm, g, tok, args| {
                    let given = [x, y].map(|k| match args.get(k) {
                        Some(Arg::Given(r)) => Some(*r),
                        _ => None,
                    });
                    matches!(given, [Some(x), Some(y)] if Facts::at(cm, g, tok).at_least(x, y))
                })
            {
                let reason = format!("every caller establishes {a} >= {b}");
                best = Some((Status::Discharged, reason));
            }
        }
        // Signed and floating-point operands do not wrap at zero.
        let signed =
            (left.0..right.1).any(|k| m.text(k) == "as" && m.text(k + 1).starts_with(['i', 'f']));
        if !signed && matches!(best, Some((Status::Open, _))) && facts.at_least(left, right) {
            let reason = "a dominating condition keeps the minuend at least as large";
            best = Some((Status::Discharged, reason.into()));
        }
        self.emit(Law::UnsignedUnderflow, mi, i, witness, best);
    }

    // ---- L5: UTF-8 boundaries ----------------------------------------------------------------

    /// `open` is the `[` of a range index or the `(` of a byte-offset method on `str`.
    fn slice(&mut self, mi: usize, open: usize) {
        let m = &self.p.modules[mi];
        let index = m.text(open) == "[";
        if open < 2 || !(index || m.text(open) == "(") {
            return;
        }
        let Some(close) = close_of(&m.toks, open) else {
            return;
        };
        let receiver_end = if index { open } else { open - 2 };
        if !index && m.text(receiver_end) != "." {
            return;
        }
        let bounds: Vec<(Range, bool)> = if index {
            let mut depth = 0i32;
            let mut dots = None;
            for k in open + 1..close - 1 {
                match m.text(k) {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    ".." | "..=" if depth == 0 => {
                        dots = Some(k);
                        break;
                    }
                    _ => {}
                }
            }
            let Some(dots) = dots else {
                return;
            };
            let inclusive = m.text(dots) == "..=";
            vec![
                ((open + 1, dots), false),
                ((dots + 1, close - 1), inclusive),
            ]
        } else {
            vec![((open + 1, close - 1), false)]
        };
        let bounds: Vec<(Range, bool)> = bounds.into_iter().filter(|(r, _)| r.0 < r.1).collect();
        let Some(fi) = self.p.func_at(mi, open).filter(|_| !bounds.is_empty()) else {
            return;
        };
        let f = &m.funcs[fi];
        let receiver = (receiver_start(m, receiver_end), receiver_end);
        let used = flow(m, f.body, receiver);
        let mut index_flow: Vec<usize> = Vec::new();
        for &(r, _) in &bounds {
            index_flow.extend(flow(m, f.body, r));
        }
        let run = |e: &Env<'a>| {
            let arrival = replay(m, f.body, open, e.clone());
            match arrival.reach {
                Reach::No(line) => return guard(m, line),
                Reach::Unknown => return Local::Open,
                Reach::Yes => {}
            }
            let text = match Eval::new(m, &arrival.env, &f.params).range(receiver.0, receiver.1) {
                Val::Str(s) => s,
                _ => return Local::Unrelated,
            };
            let mut verdict = Local::Safe("every offset falls on a character boundary".into());
            // A return from either bound occurs before indexing, even when
            // the value itself has been consumed by an arithmetic operation.
            let mut evaluated = Vec::new();
            for &(r, inclusive) in &bounds {
                let mut eval = Eval::new(m, &arrival.env, &f.params);
                let value = eval.range(r.0, r.1);
                match eval.try_flow {
                    TryFlow::Return => return guard(m, m.toks[r.0].line),
                    TryFlow::Unknown => return Local::Open,
                    TryFlow::Continue => evaluated.push((value, inclusive)),
                }
            }
            let mut resolved_bounds: Vec<usize> = Vec::new();
            for (val, inclusive) in evaluated {
                match val {
                    Val::Num(n, _) if n >= 0.0 => {
                        let n = n as usize;
                        let end = if inclusive {
                            match n.checked_add(1) {
                                Some(e) => e,
                                None => return Local::Hit,
                            }
                        } else {
                            n
                        };
                        resolved_bounds.push(end);
                        // `truncate` ignores offsets past the end; slicing panics on them.
                        let past = end > text.len() && m.text(open - 1) != "truncate";
                        if past || (end <= text.len() && !text.is_char_boundary(end)) {
                            return Local::Hit;
                        }
                    }
                    _ => verdict = Local::Open,
                }
            }
            // Two-sided range `&s[start..end]` panics whenever `start > end`!
            if index
                && bounds.len() == 2
                && resolved_bounds.len() == 2
                && resolved_bounds[0] > resolved_bounds[1]
            {
                return Local::Hit;
            }
            verdict
        };
        let samples = super::Samples::default();
        let mut best = None;
        let mut witness = String::new();
        for p in f
            .params
            .iter()
            .filter(|p| p.class == Ty::Str && uses(m, &used, p.name))
        {
            for w in witnesses(m, f, Ty::Str) {
                // Strings are never exhausted by examples.
                let env = witness_env(f, p.name, &w);
                let claim = Claim::probe(Law::Utf8Slice);
                let outcome = self
                    .p
                    .settle_sampling((mi, fi), &env, claim, &run, &samples);
                let improved = stronger(best.clone(), outcome);
                if improved != best {
                    witness = format!("{}={}", p.name, show(&w));
                    best = improved;
                }
                if matches!(best, Some((Status::Proved, _))) {
                    break;
                }
            }
            if !matches!(best, Some((Status::Proved, _))) {
                let num_params: Vec<(&str, Num)> = f
                    .params
                    .iter()
                    .filter(|q| {
                        matches!(q.class, Ty::Uint | Ty::Int) && uses(m, &index_flow, q.name)
                    })
                    .map(|q| {
                        (
                            q.name,
                            if q.class == Ty::Uint {
                                Num::Uint
                            } else {
                                Num::Int
                            },
                        )
                    })
                    .collect();
                'pair: for (q_name, q_num) in num_params {
                    for w in witnesses(m, f, Ty::Str) {
                        for k in [1.0f64, 2.0f64] {
                            let mut env = witness_env(f, p.name, &w);
                            env.insert(q_name, Val::Num(k, q_num));
                            let claim = Claim::probe(Law::Utf8Slice);
                            let outcome =
                                self.p
                                    .settle_sampling((mi, fi), &env, claim, &run, &samples);
                            let improved = stronger(best.clone(), outcome);
                            if improved != best {
                                witness =
                                    format!("{}={}, {}={}", p.name, show(&w), q_name, k as i64);
                                best = improved;
                            }
                            if matches!(best, Some((Status::Proved, _))) {
                                break 'pair;
                            }
                        }
                    }
                }
            }
        }
        // Only a boundary that holds for every string closes the obligation.
        if matches!(best, Some((Status::Open, _))) {
            let facts = Facts::at(m, f, open);
            let safe = bounds
                .iter()
                .all(|&(r, inclusive)| !inclusive && facts.boundary(receiver, r));
            let ordered = match bounds[..] {
                [(start, _), (end, _)] => {
                    facts.is_zero(start)
                        || facts.is_length(receiver, end)
                        || facts.at_least(end, start)
                }
                _ => true,
            };
            if safe && ordered {
                let reason = "every offset is a proven character boundary";
                best = Some((Status::Discharged, reason.into()));
            }
        }
        // A subtraction defining the slice offset and its invalid byte use
        // share a data dependency. Retain both witnesses in one site trace.
        if let Some((Status::Proved, reason)) = &mut best {
            self.out.retain(|o| {
                if o.law == Law::UnsignedUnderflow
                    && o.status == Status::Proved
                    && o.symbol == f.name
                    && index_flow
                        .iter()
                        .any(|&k| m.text(k) == "-" && m.toks[k].line + 1 == o.line)
                {
                    reason.push_str(&format!(
                        ", offset underflow at L{} for {} ({})",
                        o.line, o.witness, o.reason
                    ));
                    false
                } else {
                    true
                }
            });
        }
        self.emit(Law::Utf8Slice, mi, open, witness, best);
    }

    // ---- L5: Python defaults -------------------------------------------------------------------

    /// A default object is shared by all calls. It is harmless only while every use is a read.
    fn mutable_default(&mut self, mi: usize, fi: usize) {
        let m = &self.p.modules[mi];
        let f = &m.funcs[fi];
        for p in &f.params {
            let Some((a, b)) = p.default else {
                continue;
            };
            let Some(shared) = Shared::of(m, f, (a, b)) else {
                continue;
            };
            // Code inside an f-string is part of its token.
            let interpolated = (f.body.0..f.body.1).filter(|&i| {
                scan::interpolated_effects(m, i)
                    .iter()
                    .any(|(name, _)| *name == p.name)
            });
            let mut uses: Vec<usize> = m
                .occurrences(p.name, f.body)
                .iter()
                .copied()
                .filter(|&i| m.text(i.wrapping_sub(1)) != ".")
                // `helper(items=..)` names a parameter of the callee.
                .filter(|&i| {
                    m.text(i + 1) != "=" || !matches!(m.text(i.wrapping_sub(1)), "(" | ",")
                })
                .chain(interpolated)
                .collect();
            uses.sort_unstable();
            // Sharing is only wrong if a later call can observe an earlier one by accident.
            let keyed = uses.iter().all(|&i| {
                m.text(i + 1) == "["
                    || m.text(i.wrapping_sub(1)) == "in"
                    || (m.text(i + 1) == "." && matches!(m.text(i + 2), "get" | "setdefault"))
            });
            let doubt = if self.p.func_at(mi, f.sig).is_some() {
                Some("a nested function gets a new default whenever the outer one runs")
            } else if decorated(m, f) {
                Some("the decorator may always pass this argument")
            } else if keyed {
                Some("only read and written by key, which is also how a memo table looks")
            } else {
                None
            };
            let empty = match (shared.holds, shared.container) {
                (Holds::Nothing, Container::Dict) => Val::EmptyMap,
                (Holds::Nothing, _) => Val::Empty,
                _ => Val::Tainted,
            };
            let mut outcome = (
                Status::Discharged,
                "the default is never mutated and never escapes".to_string(),
            );
            let mut site = f.sig;
            let mut reassigned: Vec<usize> = Vec::new();
            for i in uses {
                let end = statement_end(m, i, f.body.1);
                let assigned = m.text(i + 1) == "=" && at_statement(m, i);
                if assigned {
                    if shared.fresh((i + 2, end), p.name) {
                        if at_top_level_stmt(m, f.body.0, i) {
                            if outcome.0 == Status::Discharged {
                                outcome.1 = "rebound to a fresh object before use".into();
                            }
                            break;
                        }
                    } else if outcome.0 == Status::Discharged {
                        outcome = (
                            Status::Open,
                            "reassigned to a value that may still be the default".into(),
                        );
                        site = i;
                    }
                    reassigned.push(i);
                    continue;
                }
                let kept = m.text(i.wrapping_sub(1)) == "="
                    && m.text(i + 1) == ";"
                    && m.text(i.wrapping_sub(3)) == ".";
                let attribute_changes = || {
                    let attribute = m.text(i - 2);
                    (0..m.toks.len()).any(|k| {
                        m.ident(k) == Some(attribute)
                            && m.text(k.wrapping_sub(1)) == "."
                            && shared.at(k) == Use::Changes
                    })
                };
                let used = if m.toks[i].kind == Kind::Template {
                    Use::Escapes
                } else {
                    shared.at(i)
                };
                let how = if kept && attribute_changes() {
                    "mutated through the instance that keeps it"
                } else if used == Use::Changes {
                    "mutated in place"
                } else {
                    ""
                };
                if how.is_empty() {
                    if outcome.0 == Status::Discharged && used == Use::Escapes {
                        let reason = if kept {
                            "stored on the instance, but nothing in this module mutates it"
                        } else {
                            "the shared default escapes to code that may mutate it"
                        };
                        outcome = (Status::Open, reason.into());
                        site = i;
                    }
                    continue;
                }
                let env = Env::from([(p.name, empty.clone())]);
                site = i;
                if let Some(reason) = doubt {
                    outcome = (Status::Open, reason.into());
                    continue;
                }
                // A path that replaces the default first says nothing about the default.
                let Some(chosen) = self.p.reaches((mi, fi), i, &env, &reassigned) else {
                    let reason =
                        "whether the default reaches the mutation is not decided by the model";
                    outcome = (Status::Open, reason.into());
                    continue;
                };
                outcome = (
                    Status::Proved,
                    format!("one object is created at definition time and {how}{chosen}"),
                );
                break;
            }
            let default = join(&m.toks, a, b);
            let witness = format!("{0}(); {0}() share one `{1}={default}`", f.name, p.name);
            self.emit(Law::MutableDefault, mi, site, witness, Some(outcome));
        }
    }

    // ---- L5: object prototypes -----------------------------------------------------------------

    /// `const name[: T] = {}` followed by reads through an arbitrary key.
    fn prototype(&mut self, mi: usize, eq: usize) {
        let m = &self.p.modules[mi];
        if m.text(eq + 1) != "{" || m.text(eq + 2) != "}" || eq < 2 {
            return;
        }
        // The name is the word before `=` or before the `:` of its annotation.
        let mut k = eq - 1;
        while k > 0
            && !matches!(
                m.text(k),
                ";" | "{" | "}" | "const" | "let" | "var" | "=" | "("
            )
        {
            k -= 1;
        }
        let mut at = k + 1;
        let mut field = false;
        while matches!(
            m.text(at),
            "private" | "public" | "readonly" | "static" | "protected" | "this" | "."
        ) {
            field = true;
            at += 1;
        }
        let Some(name) = m.ident(at) else {
            return;
        };
        let string_keyed = (at..eq).any(|i| matches!(m.text(i), "Record" | "key"))
            && (at..eq).any(|i| m.text(i) == "string");
        // Determine exact lexical scope of `= {}`:
        // 1) If `eq` sits inside a named function's parameter list (`f.sig < eq < f.body.0`):
        //    - If at parameter depth == 1, scope is `f.body`.
        //    - If deeper (e.g. `cb = () => { const opts = {}; }`), NEVER promote to module scope — return!
        let in_func_header = m
            .funcs
            .iter()
            .filter(|f| f.sig < eq && eq < f.body.0)
            .min_by_key(|f| f.body.0 - f.sig);
        let param_owner = if let Some(f) = in_func_header {
            let Some(open_p) = (f.sig..f.body.0).find(|&j| m.text(j) == "(") else {
                return;
            };
            if eq <= open_p {
                return;
            }
            let mut depth = 0i32;
            for j in open_p..eq {
                match m.text(j) {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    _ => {}
                }
            }
            if depth == 1 {
                Some(f.body)
            } else {
                // Nested inside a default-parameter callback/object literal; not a param of `f`.
                return;
            }
        } else {
            None
        };
        // 2) If `eq` is inside an inline anonymous `function(...)` or arrow `(opts = {}) => ...`
        //    or a nested block `{ const opts = {}; }`, bind scope to its innermost enclosing `{ ... }`
        //    block (or skip expression-bodied callbacks) instead of leaking to the outer function!
        let scope: Range = if let Some(fb) = param_owner {
            fb
        } else if let Some(fi) = self.p.func_at(mi, eq) {
            let fb = m.funcs[fi].body;
            let mut inner_param_scope: Option<Option<Range>> = None;
            for j in fb.0..eq {
                if m.text(j) == "("
                    && let Some(cl) = close_of(&m.toks, j)
                    && eq > j
                    && eq < cl
                {
                    let is_anon_fn = (j > fb.0 && m.text(j - 1) == "function")
                        || (j > fb.0 + 1 && m.text(j - 1) == "*" && m.text(j - 2) == "function")
                        || (j > fb.0 + 2 && m.text(j - 1) == ">" && {
                            let mut g = j - 1;
                            let mut gd = 0i32;
                            while g > fb.0 {
                                match m.text(g) {
                                    ">" => gd += 1,
                                    "<" => {
                                        gd -= 1;
                                        if gd == 0 {
                                            break;
                                        }
                                    }
                                    _ => {}
                                }
                                g -= 1;
                            }
                            g > fb.0
                                && (m.text(g - 1) == "function"
                                    || (g > fb.0 + 1
                                        && m.text(g - 1) == "*"
                                        && m.text(g - 2) == "function"))
                        });
                    let arrow_pos = if m.text(cl) == "=>" {
                        Some(cl)
                    } else if m.text(cl) == ":" {
                        // Scan past balanced `{ ... }` / `( ... )` / `[ ... ]` / `< ... >` return-type annotations
                        // (e.g. `(opts = {}): { a: number } => ...`) to locate the top-level `=>`.
                        let mut d = 0i32;
                        let mut found = None;
                        for t in cl + 1..fb.1 {
                            match m.text(t) {
                                "{" | "(" | "[" | "<" => d += 1,
                                "}" | ")" | "]" | ">" => d = (d - 1).max(0),
                                ";" if d == 0 => break,
                                "=>" if d == 0 => {
                                    found = Some(t);
                                    break;
                                }
                                _ => {}
                            }
                        }
                        found
                    } else {
                        None
                    };
                    if is_anon_fn {
                        if let Some(ob) = (cl..fb.1).find(|&t| m.text(t) == "{")
                            && let Some(bcl) = close_of(&m.toks, ob)
                        {
                            inner_param_scope = Some(Some((ob + 1, bcl - 1)));
                        } else {
                            inner_param_scope = Some(None);
                        }
                    } else if let Some(ar) = arrow_pos {
                        if m.text(ar + 1) == "{"
                            && let Some(bcl) = close_of(&m.toks, ar + 1)
                        {
                            inner_param_scope = Some(Some((ar + 2, bcl - 1)));
                        } else {
                            inner_param_scope = Some(None);
                        }
                    }
                }
            }
            if let Some(inner) = inner_param_scope {
                let Some(r) = inner else {
                    return;
                };
                r
            } else {
                // Find the innermost `{ ... }` block strictly containing `eq` within `fb`.
                let mut best_block = fb;
                for j in fb.0..eq {
                    if m.text(j) == "{"
                        && let Some(cl) = close_of(&m.toks, j)
                        && eq > j
                        && eq < cl
                        && (cl - 1 - (j + 1)) < (best_block.1 - best_block.0)
                    {
                        best_block = (j + 1, cl - 1);
                    }
                }
                best_block
            }
        } else {
            // Module-level declaration: only treat as module-scoped if at top-level brace depth 0.
            let mut depth = 0i32;
            for j in 0..eq {
                match m.text(j) {
                    "{" | "(" | "[" => depth += 1,
                    "}" | ")" | "]" => depth -= 1,
                    _ => {}
                }
            }
            if depth != 0 {
                return;
            }
            (0, m.toks.len())
        };
        let module_scoped = scope == (0, m.toks.len());
        // `other.opts` is another object than the local `opts`, and a field is read through `this`.
        let mention = |i: usize| {
            let member = matches!(m.text(i.wrapping_sub(1)), "." | "?.");
            m.ident(i) == Some(name) && (!member || (field && m.text(i.wrapping_sub(2)) == "this"))
        };
        // For non-module-scoped `= {}`, only inspect lookups AFTER the assignment (`eq + 3`)
        // so `let opts = Object.create(null); const v = opts[k]; opts = {};` is never flagged!
        let lookup_lo = if module_scoped {
            scope.0
        } else {
            (eq + 3).max(scope.0)
        };
        for i in lookup_lo..scope.1 {
            let indexed = mention(i) && m.text(i + 1) == "[" && i != at;
            let Some(close) = close_of(&m.toks, i + 1).filter(|_| indexed) else {
                continue;
            };
            let start = receiver_start(m, i + 1);
            let write = m.text(close) == "=" || m.text(start.wrapping_sub(1)) == "delete";
            // Inherited members are functions or objects. Only a comparison with another type tells
            // them from own entries.
            let other_type = |k: usize| {
                m.toks.get(k).is_some_and(|t| {
                    t.kind == Kind::Str
                        && matches!(
                            t.text,
                            "number" | "string" | "boolean" | "bigint" | "symbol"
                        )
                })
            };
            let equality = |k: usize| matches!(m.text(k), "===" | "!==" | "==" | "!=");
            let typeof_lookup = m.text(start.wrapping_sub(1)) == "typeof";
            let array_check =
                m.text(start.wrapping_sub(1)) == "(" && m.text(start.wrapping_sub(2)) == "isArray";
            let typed_check = array_check
                || (typeof_lookup
                    && ((equality(close) && other_type(close + 1))
                        || (equality(start.wrapping_sub(2)) && other_type(start.wrapping_sub(3)))));
            let key = (i + 2, close - 1);
            if write || key.1 - key.0 != 1 {
                continue;
            }
            let Some(word) = m.ident(key.0) else {
                continue;
            };
            let Some(fi) = self.p.func_at(mi, i) else {
                continue;
            };
            let f = &m.funcs[fi];
            // Skip lookups shadowed by a same-block (brace_depth == 0) redeclaration OR reassignment
            // (e.g. `opts = Object.create(null)` before `opts[k]`) — ignore nested `{ ... }` decls!
            let redecl_lo = if module_scoped {
                f.body.0
            } else {
                (eq + 3).max(scope.0)
            };
            let shadowed_same_block = redecl_lo < i && {
                let mut depth = 0usize;
                (redecl_lo..i).any(|j| match m.text(j) {
                    // Inspect the pattern *before* entering its braces.
                    "{" | "["
                        if depth == 0
                            && close_of(&m.toks, j).is_some_and(|end| {
                                end < i
                                    && m.text(end) == "="
                                    && m.mentions((j + 1, end - 1), &[name])
                            }) =>
                    {
                        true
                    }
                    "{" => {
                        depth += 1;
                        false
                    }
                    "}" => {
                        depth = depth.saturating_sub(1);
                        false
                    }
                    _ => {
                        depth == 0
                            && m.ident(j) == Some(name)
                            && (matches!(m.text(j.wrapping_sub(1)), "const" | "let" | "var")
                                || (m.text(j.wrapping_sub(1)) != "."
                                    && matches!(m.text(j + 1), "=" | "&&=" | "||=" | "??=")))
                    }
                })
            };
            if (module_scoped && f.params.iter().any(|p| p.name == name)) || shadowed_same_block {
                continue;
            }
            // Only recognize `hasOwn`/`hasOwnProperty`/`getOwnPropertyDescriptor` strictly BEFORE
            // this lookup (`redecl_lo..i`), and downgrade to `Status::Open` (polarity not modelled).
            let owned_before = (redecl_lo..i).any(|k| {
                matches!(
                    m.text(k),
                    "hasOwn" | "hasOwnProperty" | "getOwnPropertyDescriptor"
                ) && ((k..k + 6).any(mention) || mention(k.wrapping_sub(2)))
            });
            let origin = key_origin(m, f, i, word, name);
            let facts = Facts::at(m, f, i);
            let inherited = |s: &str| OBJECT_MEMBERS.contains(&s);
            let excluded = if facts.owns(name, key) {
                Some("the key is an own property on every path to the lookup")
            } else if facts
                .allowed(key)
                .is_some_and(|names| !names.iter().any(|s| inherited(s)))
            {
                Some("the key is one of a fixed set of names on every path to the lookup")
            } else {
                None
            };
            let outcome = if typed_check {
                let reason = "inherited members have another type than the one tested for";
                Some((Status::Discharged, reason.into()))
            } else if let Some(reason) = excluded {
                Some((Status::Discharged, reason.into()))
            } else if typeof_lookup {
                Some((
                    Status::Open,
                    "an inherited function passes this type check; its use is not modelled".into(),
                ))
            } else if owned_before {
                Some((
                    Status::Open,
                    "pre-lookup own-property check present; guard polarity not modelled".into(),
                ))
            } else {
                match origin {
                    KeyOrigin::Closed => continue,
                    KeyOrigin::Unknown if !string_keyed => continue,
                    KeyOrigin::Unknown => Some((
                        Status::Open,
                        "the dictionary accepts any string; the key's origin is not modelled"
                            .into(),
                    )),
                    KeyOrigin::Element(source, loop_at) => {
                        // Settle boolean parameters once and replay one continuous
                        // path. The loop binds the witness in its own scope without
                        // resetting earlier assumptions, taint or branch choices.
                        let env = Env::from([(source, Val::Tainted)]);
                        let callers = self.p.callers(mi, fi);
                        let entry = f.public && callers.as_ref().is_none_or(|c| c.sites.is_empty());
                        let run = |e: &Env<'a>| {
                            let mut unresolved = false;
                            for &proto in OBJECT_MEMBERS {
                                let element = Some((loop_at, word, Val::Str(proto.into())));
                                let arrival = replay_with_element(m, f.body, i, e.clone(), element);
                                match arrival.reach {
                                    Reach::No(_) => {}
                                    Reach::Unknown => unresolved = true,
                                    Reach::Yes => match arrival.env.get(word) {
                                        Some(Val::Str(s))
                                            if PROTOTYPE_KEYS.contains(&s.as_str()) =>
                                        {
                                            return if entry { Local::Hit } else { Local::Open };
                                        }
                                        Some(Val::Str(s)) if !inherited(s) => {}
                                        _ => unresolved = true,
                                    },
                                }
                            }
                            if unresolved {
                                Local::Open
                            } else {
                                Local::Safe(
                                    "all prototype keys are excluded on the loop path".into(),
                                )
                            }
                        };
                        // All inherited names were tried. That covers every key as long as the
                        // loop variable is looked up unchanged.
                        let claim = Claim {
                            law: Law::PrototypeKey,
                            exact: facts.term(key).is_some(),
                        };
                        self.p.settle((mi, fi), &env, claim, &run)
                    }
                    KeyOrigin::Parameter(param) => {
                        let run = |e: &Env<'a>| {
                            let arrival = replay(m, f.body, i, e.clone());
                            match arrival.reach {
                                Reach::No(line) => return guard(m, line),
                                Reach::Unknown => return Local::Open,
                                Reach::Yes => {}
                            }
                            match Eval::new(m, &arrival.env, &f.params).range(key.0, key.1) {
                                Val::Str(s) if inherited(&s) => Local::Hit,
                                Val::Str(_) | Val::Num(..) => {
                                    Local::Safe("the key is not an inherited name".into())
                                }
                                _ => Local::Open,
                            }
                        };
                        // An untyped key may be an array or an object that converts to one of the
                        // names and still passes a comparison with them.
                        let typed = f
                            .params
                            .iter()
                            .any(|p| p.name == param && p.class == Ty::Str);
                        let claim = Claim {
                            law: Law::PrototypeKey,
                            exact: typed && facts.parameter(key) == Some(param),
                        };
                        let settle = |proto: &str| {
                            let env = Env::from([(param, Val::Str(proto.into()))]);
                            self.p.settle((mi, fi), &env, claim, &run)
                        };
                        let main = settle("constructor");
                        if matches!(main, Some((Status::Discharged, _))) {
                            let rest = OBJECT_MEMBERS.iter().map(|proto| {
                                let reason = format!("{word}={proto:?} is not excluded");
                                unproved(settle(proto), &reason)
                            });
                            every(std::iter::once(main).chain(rest))
                        } else {
                            main
                        }
                    }
                }
            };
            // Another object, or a changed prototype, may stand behind the name at the lookup.
            // A block that declares the same name again talks about its own variable.
            let hidden: Vec<Range> = (scope.0..scope.1)
                .filter(|&j| j != at && mention(j))
                .filter(|&j| matches!(m.text(j.wrapping_sub(1)), "const" | "let" | "var"))
                .filter_map(|j| {
                    let open = (scope.0..j).rev().find(|&k| {
                        m.text(k) == "{" && close_of(&m.toks, k).is_some_and(|end| end > j)
                    })?;
                    Some((open, close_of(&m.toks, open)?))
                })
                .collect();
            let mention = |j: usize| mention(j) && !hidden.iter().any(|&(a, b)| a < j && j < b);
            let replaced = (scope.0..scope.1).any(|j| {
                let member = matches!(m.text(j + 1), "[" | "." | "?.");
                let prototype_set = m.text(j) == "setPrototypeOf" && mention(j + 2);
                let assigned = j != at && mention(j) && !member && writes(m, j, scope.1);
                let in_template = scan::interpolated_effects(m, j)
                    .iter()
                    .any(|(n, written)| *n == name && *written);
                prototype_set || assigned || in_template
            });
            let lent = (eq..i).any(|j| mention(j) && scan::passed_on(m, j));
            let keyed = |j: usize| {
                mention(j)
                    && m.text(j + 1) == "["
                    && close_of(&m.toks, j + 1)
                        .is_some_and(|c| join(&m.toks, j + 2, c - 1) == join(&m.toks, key.0, key.1))
            };
            let witness_env = match origin {
                KeyOrigin::Parameter(param) => Env::from([(param, Val::Str("constructor".into()))]),
                _ => Env::new(),
            };
            // After `m[k] = 1` the key is an own property, whatever it is called.
            let owned = (eq..i).filter(|&j| keyed(j) && f.contains(j)).any(|j| {
                let Some(close) = close_of(&m.toks, j + 1).filter(|&c| m.text(c) == "=") else {
                    return false;
                };
                let end = statement_end(m, close + 1, f.body.1);
                if (close + 1..end).any(keyed) {
                    return false;
                }
                match replay(m, f.body, j, witness_env.clone()).reach {
                    Reach::Yes => true,
                    Reach::No(_) => false,
                    Reach::Unknown => !missing_entry(m, f.body, j, &keyed, &mention),
                }
            });
            let tested = tested_later(m, i, close, f.body.1);
            let outcome = match outcome {
                Some((Status::Proved, _)) if replaced || lent => Some((
                    Status::Open,
                    "the object may be replaced or changed before the lookup".into(),
                )),
                Some((Status::Proved, _)) if owned => Some((
                    Status::Open,
                    "the key may have been written before the lookup".into(),
                )),
                Some((Status::Proved, _)) if tested => Some((
                    Status::Open,
                    "the type of the value is tested after the lookup".into(),
                )),
                other => other,
            };
            let witness =
                format!("{word}=\"constructor\": {name}[{word}] is the inherited Object function");
            self.emit(Law::PrototypeKey, mi, i, witness, outcome);
        }
    }

    // ---- L5: nil maps --------------------------------------------------------------------------

    fn nil_map(&mut self, mi: usize, open: usize) {
        let m = &self.p.modules[mi];
        let Some(name) = m.ident(open.wrapping_sub(1)) else {
            return;
        };
        let written = close_of(&m.toks, open)
            .is_some_and(|c| matches!(m.text(c), "=" | "+=" | "-=" | "++" | "--" | "|="));
        if !written || m.text(open.wrapping_sub(2)) == "." {
            return;
        }
        let Some(fi) = self.p.func_at(mi, open) else {
            return;
        };
        let f = &m.funcs[fi];
        let run = |e: &Env<'a>| {
            let arrival = replay(m, f.body, open, e.clone());
            match arrival.reach {
                Reach::No(line) => return guard(m, line),
                Reach::Unknown => return Local::Open,
                Reach::Yes => {}
            }
            match arrival.env.get(name) {
                Some(Val::Nil) => Local::Hit,
                Some(Val::EmptyMap) => Local::Safe("the map is allocated before the write".into()),
                Some(_) => Local::Open,
                None => Local::Unrelated,
            }
        };
        let param = f.params.iter().find(|p| p.name == name);
        let outcome = match param {
            Some(p) if p.class == Ty::Map => {
                // Nil is the only bad argument, provided that the function itself assigns nothing
                // but allocated maps.
                let allocates = |from: usize| {
                    let end = statement_end(m, from, f.body.1);
                    (m.text(from) == "make" && m.text(from + 1) == "(")
                        || (m.text(from) == "map" && m.text(end - 1) == "}")
                };
                let exact = m
                    .occurrences(name, f.body)
                    .iter()
                    .filter(|&&k| m.text(k.wrapping_sub(1)) != "." && m.text(k + 1) != "[")
                    .filter(|&&k| writes(m, k, f.body.1))
                    .all(|&k| m.text(k + 1) == "=" && allocates(k + 2));
                let claim = Claim {
                    law: Law::NilMapWrite,
                    exact,
                };
                let env = Env::from([(p.name, Val::Nil)]);
                let nil = self.p.settle((mi, fi), &env, claim, &run);
                // A nil-only replay can exit at the first guard. A subsequent
                // assignment to nil also needs an initially allocated map.
                if (f.body.0..open).any(|i| {
                    m.ident(i) == Some(name) && m.text(i + 1) == "=" && m.text(i + 2) == "nil"
                }) {
                    let reset = self
                        .p
                        .settle(
                            (mi, fi),
                            &Env::from([(p.name, Val::EmptyMap)]),
                            Claim::probe(Law::NilMapWrite),
                            &run,
                        )
                        .map(|(s, r)| {
                            (
                                s,
                                format!(
                                    "{name} allocated at entry, reset to nil before the write, {r}"
                                ),
                            )
                        });
                    stronger(nil, reset)
                } else {
                    nil
                }
            }
            Some(_) => return,
            None => {
                let declared = (f.body.0..open)
                    .any(|k| m.text(k) == "var" && m.text(k + 1) == name && m.text(k + 2) == "map");
                match run(&Env::new()) {
                    Local::Hit => Some((
                        Status::Proved,
                        "declared with `var` and never allocated".into(),
                    )),
                    Local::Safe(reason) if declared => Some((Status::Discharged, reason)),
                    _ => return,
                }
            }
        };
        let witness = format!("{name}=nil: assignment to entry in nil map panics");
        self.emit(Law::NilMapWrite, mi, open, witness, outcome);
    }

    // ---- L6: sibling safeguards ------------------------------------------------------------------

    fn siblings(&mut self) {
        let mut clusters: BTreeMap<(String, bool), Vec<UrlPart>> = BTreeMap::new();
        for (mi, m) in self.p.modules.iter().enumerate() {
            let dir = m.rel.rsplit_once('/').map_or("", |(d, _)| d).to_string();
            for i in 0..m.toks.len() {
                if !matches!(m.toks[i].kind, Kind::Str | Kind::Template) {
                    continue;
                }
                let Some(built) = built_at(m, i) else {
                    continue;
                };
                let parts = url_parts(self.p, mi, i, &built);
                for part in parts {
                    clusters
                        .entry((format!("{dir}:{:?}", m.lang), part.query))
                        .or_default()
                        .push(part);
                }
            }
        }
        for parts in clusters.into_values() {
            let escaped: HashSet<&str> = parts
                .iter()
                .filter(|u| u.escaped)
                .map(|u| u.name.as_str())
                .collect();
            if escaped.is_empty() {
                continue;
            }
            let guarded = parts.iter().filter(|u| u.escaped).count();
            for u in parts.iter().filter(|u| !u.escaped) {
                if let Some(peer) = parts
                    .iter()
                    .filter(|part| part.escaped)
                    .max_by_key(|p| (p.name == u.name, p.module != u.module))
                {
                    self.unescaped(
                        u,
                        peer,
                        escaped.contains(u.name.as_str()),
                        guarded,
                        parts.len(),
                    );
                }
            }
        }
    }

    fn unescaped(
        &mut self,
        u: &UrlPart,
        peer: &UrlPart,
        same_name: bool,
        guarded: usize,
        total: usize,
    ) {
        let m = &self.p.modules[u.module];
        let hostile = "a&b=c/d";
        let witness = if u.query {
            format!(
                "{}={hostile:?}: `{}={hostile}` parses as {} parameters, expected 1",
                u.name,
                u.key,
                format!("{}={hostile}", u.key).split('&').count()
            )
        } else {
            format!("{}={hostile:?}: one path segment becomes two", u.name)
        };
        let other = &self.p.modules[peer.module];
        let norm = format!(
            "{guarded} of {total} sibling URL components are escaped, e.g. {}:L{}",
            other.rel,
            other.toks[peer.tok].line + 1
        );
        let decided = u.query || same_name;
        let callers_escape = self.p.func_at(u.module, u.tok).is_some_and(|fi| {
            let Some(slot) = m.funcs[fi].params.iter().position(|p| p.name == u.name) else {
                return false;
            };
            // The argument must be the escaped value itself. A mention of an escaping function near
            // the call, or after it, says nothing about what is passed.
            self.p
                .every_call((u.module, fi), |c, g, tok, args| match args.get(slot) {
                    Some(Arg::Given(r)) => is_escaped(&Facts::at(c, g, tok), c, *r),
                    _ => false,
                })
        });
        let outcome = if callers_escape {
            (
                Status::Discharged,
                "every caller escapes the argument".to_string(),
            )
        } else if u.typed
            && decided
            && let Some(fi) = self.p.func_at(u.module, u.tok)
            && let Some(param) = m.funcs[fi]
                .params
                .iter()
                .find(|p| p.name == u.name && matches!(p.class, Ty::Str | Ty::Untyped))
        {
            let env = Env::from([(param.name, Val::Str(hostile.into()))]);
            let (status, path) =
                self.p
                    .tuple_reaches((u.module, fi), u.tok, &env, &super::Search::default());
            (status, format!("{norm}, {path}"))
        } else {
            (Status::Open, norm)
        };
        debug_assert!(u.tok < m.toks.len());
        self.emit(
            Law::SiblingSafeguard,
            u.module,
            u.tok,
            witness,
            Some(outcome),
        );
    }
}

/// A value other than the main witness gets past every guard. That leaves the claim open.
fn unproved(outcome: Option<Outcome>, reason: &str) -> Option<Outcome> {
    outcome.map(|(status, text)| match status {
        Status::Proved => (Status::Open, reason.to_string()),
        _ => (status, text),
    })
}

/// Every value of a parameter whose length is zero.
fn empties(lang: Lang, class: Ty) -> Vec<Val> {
    match class {
        Ty::Seq | Ty::StrSeq | Ty::FloatSeq => vec![Val::Empty],
        Ty::Str => vec![Val::Str(String::new())],
        Ty::Map if lang == Lang::Go => vec![Val::Nil, Val::EmptyMap],
        Ty::Map => vec![Val::EmptyMap],
        Ty::Untyped => vec![Val::Empty, Val::EmptyMap, Val::Str(String::new())],
        _ => Vec::new(),
    }
}

/// End of the operand that starts at `at`, through operators that bind tighter than its parent.
fn operand_end(m: &Module<'_>, at: usize, operators: &[&str]) -> usize {
    let mut end = chain_end(m, at);
    while operators.contains(&m.text(end)) {
        end = chain_end(m, end + 1);
    }
    end
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum FloatSource<'a> {
    /// Never NaN.
    Clean,
    /// Invalid exactly when this parameter is.
    Parameter(&'a str),
}

/// Where a float operand gets its NaN (or infinity, when `infinite` is set) from. Arithmetic can
/// produce both out of finite numbers, so only operations that cannot are looked through.
fn float_source<'a>(facts: &Facts<'_, 'a>, r: Range, infinite: bool) -> Option<FloatSource<'a>> {
    source_of(facts, &facts.term(r)?, infinite)
}

fn source_of<'a>(facts: &Facts<'_, 'a>, t: &Term<'a>, infinite: bool) -> Option<FloatSource<'a>> {
    if let Some(name) = facts.parameter_named(t) {
        return Some(FloatSource::Parameter(name));
    }
    match t {
        Term::Num(n) => n.is_finite().then_some(FloatSource::Clean),
        Term::Neg(inner) => source_of(facts, inner, infinite),
        Term::Method(owner, method, args) => {
            let literal = args.iter().all(|a| a.number().is_some_and(f64::is_finite));
            match (*method, args.len()) {
                ("abs" | "floor" | "ceil" | "round" | "trunc", 0) => {}
                ("clamp", 2) if literal => {}
                // `NaN.max(0.0)` is 0.0, but infinity stays.
                ("max" | "min", 1) if literal && !infinite => return Some(FloatSource::Clean),
                ("max" | "min", 1) if literal => {}
                _ => return None,
            }
            source_of(facts, owner, infinite)
        }
        _ => None,
    }
}

/// The expression is the result of an escaping function, directly or through one local.
fn is_escaped(facts: &Facts<'_, '_>, m: &Module<'_>, r: Range) -> bool {
    let (mut lo, mut hi) = facts.definition(r);
    while m.text(lo) == "&" {
        lo += 1;
    }
    while hi >= lo + 4
        && m.text(hi - 4) == "."
        && matches!(m.text(hi - 3), "to_string" | "into_owned" | "collect")
    {
        hi -= 4;
    }
    let Some(open) = top_level(m, (lo, hi), |t| t == "(") else {
        return false;
    };
    let path = (lo..open).all(|k| m.ident(k).is_some() || matches!(m.text(k), "." | "::"));
    path && m.ident(open - 1).is_some_and(is_escape) && close_of(&m.toks, open) == Some(hi)
}

/// The write at `at` runs only when the entry is missing: `if (!m[k]) m[k] = ..`. An inherited
/// member is neither missing nor falsy.
fn missing_entry(
    m: &Module<'_>,
    body: Range,
    at: usize,
    keyed: &dyn Fn(usize) -> bool,
    mention: &dyn Fn(usize) -> bool,
) -> bool {
    (body.0..at)
        .rev()
        .filter(|&k| m.text(k) == "if")
        .filter_map(|k| if_chain(m, k))
        .flat_map(|chain| chain.branches)
        .filter(|(_, block)| block.0 <= at && at < block.1)
        .filter_map(|(cond, _)| cond)
        .any(|(a, b)| {
            let own = |k: usize| matches!(m.text(k), "hasOwn" | "hasOwnProperty" | "has");
            (a..b).any(|k| keyed(k) || (m.text(k) == "in" && mention(k + 1))) && !(a..b).any(own)
        })
}

/// `const v = m[k];` and later a test that tells an inherited member from an entry.
fn tested_later(m: &Module<'_>, lookup: usize, close: usize, end: usize) -> bool {
    if m.text(lookup.wrapping_sub(1)) != "=" {
        return false;
    }
    let name = (lookup.saturating_sub(12)..lookup)
        .rev()
        .find(|&k| matches!(m.text(k), "const" | "let" | "var"))
        .and_then(|k| m.ident(k + 1));
    let Some(name) = name else {
        return false;
    };
    (close..end).filter(|&k| m.ident(k) == Some(name)).any(|k| {
        m.text(k - 1) == "typeof"
            || m.text(k + 1) == "instanceof"
            || (m.text(k - 1) == "("
                && matches!(
                    m.text(k - 2),
                    "isArray" | "isFinite" | "isInteger" | "isSafeInteger" | "isNaN"
                ))
    })
}

/// Is the Python function wrapped by a decorator that could change how it is called?
fn decorated(m: &Module<'_>, f: &Func<'_>) -> bool {
    m.lines[..f.line.min(m.lines.len())]
        .iter()
        .rev()
        .map(|l| l.trim())
        .take_while(|l| !l.is_empty() && !l.starts_with("def ") && !l.starts_with("class "))
        .take(20)
        .filter_map(|l| l.strip_prefix('@'))
        .any(|name| {
            !matches!(
                name,
                "staticmethod"
                    | "classmethod"
                    | "abstractmethod"
                    | "abc.abstractmethod"
                    | "override"
            )
        })
}

fn at_statement(m: &Module<'_>, i: usize) -> bool {
    i == 0 || matches!(m.text(i - 1), ";" | "{" | "}")
}

fn at_top_level_stmt(m: &Module<'_>, body_start: usize, i: usize) -> bool {
    if !at_statement(m, i) {
        return false;
    }
    let mut depth = 0i32;
    for k in body_start..i {
        match m.text(k) {
            "{" => depth += 1,
            "}" => depth -= 1,
            _ => {}
        }
    }
    depth == 0
}

/// Replay to an arithmetic operator and judge the operands it sees.
fn arithmetic<'a>(
    m: &Module<'a>,
    f: &Func<'a>,
    op: usize,
    env: &Env<'a>,
    check: &dyn Fn(Option<(Val, Val)>) -> Local,
) -> Local {
    let arrival = replay(m, f.body, op, env.clone());
    match arrival.reach {
        Reach::No(line) => guard(m, line),
        Reach::Unknown => Local::Open,
        Reach::Yes => check(operands(m, op, f.body.1, &arrival.env)),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Usage {
    /// The match result is a yes/no decision.
    Decides(Implicit),
    /// Replace, split or iterate: alternatives are independent by design.
    Scans,
    Unknown,
}

fn method_usage(name: &str) -> Option<Usage> {
    Some(match name {
        "test" | "is_match" | "MatchString" | "Match" | "regex" | "matches" => {
            Usage::Decides(Implicit::None)
        }
        "search" => Usage::Decides(Implicit::None),
        "fullmatch" => Usage::Decides(Implicit::Both),
        "match" => Usage::Unknown,
        "replace" | "replaceAll" | "replace_all" | "split" | "matchAll" | "exec" | "sub"
        | "subn" | "findall" | "finditer" | "find" | "find_iter" | "captures" | "captures_iter"
        | "ReplaceAllString" | "FindString" | "FindAllString" | "FindStringSubmatch" => {
            Usage::Scans
        }
        _ => return None,
    })
}

/// If a template/f-string regex embeds `${var}` or `{var}` where `var` was built from `.join("|")`
/// (or `"|".join(...)` in Python) in the enclosing scope before `tok_idx`, materialize `alpha|beta`
/// so the differential regex AST engine can formally prove or discharge anchor precedence.
fn materialize_joined_alt(
    m: &Module<'_>,
    fi: Option<usize>,
    tok_idx: usize,
    raw: &str,
) -> Option<(String, bool)> {
    let facts = fi.map(|f| Facts::at(m, &m.funcs[f], tok_idx));
    let mut guarded = false;
    // A single alternative needs no grouping, so a condition on the list can make the pattern safe.
    let mut joined = |name: &str, range: Option<Range>| {
        let mut names = vec![name];
        names.extend(
            range
                .into_iter()
                .flat_map(|(lo, hi)| lo..hi)
                .filter_map(|k| m.ident(k)),
        );
        guarded |= facts.as_ref().is_some_and(|f| f.conditioned_on(&names));
        range.is_some()
    };
    let (start, end) = fi.map_or((0, tok_idx), |f| {
        (m.funcs[f].body.0, tok_idx.min(m.funcs[f].body.1))
    });
    let format_args: Option<Vec<(usize, usize)>> = if m.lang == Lang::Python
        && m.toks[tok_idx].kind == Kind::Str
        && m.text(tok_idx + 1) == "."
        && m.text(tok_idx + 2) == "format"
        && m.text(tok_idx + 3) == "("
    {
        close_of(&m.toks, tok_idx + 3)
            .map(|close| split_commas(&m.toks, tok_idx + 4, close - 1, false))
    } else {
        None
    };
    let mut out = raw.to_string();
    let mut replaced = false;
    let bytes = raw.as_bytes();
    let mut pos = 0;
    while pos < bytes.len() {
        let (marker_start, name_start) =
            if bytes[pos] == b'$' && pos + 1 < bytes.len() && bytes[pos + 1] == b'{' {
                (pos, pos + 2)
            } else if m.lang == Lang::Python && bytes[pos] == b'{' {
                (pos, pos + 1)
            } else {
                pos += 1;
                continue;
            };
        if let Some(rel_close) = raw[name_start..].find('}') {
            let ident = raw[name_start..name_start + rel_close].trim();
            let matches_pipe = if let Some(fargs) = &format_args {
                !ident.is_empty()
                    && ident.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                    && fargs.iter().any(|&(a, b)| {
                        m.ident(a) == Some(ident)
                            && m.text(a + 1) == "="
                            && (is_pipe_joined_expr(m, a + 2, b)
                                || (b == a + 3
                                    && m.ident(a + 2).is_some_and(|v| {
                                        joined(v, is_pipe_joined_binding(m, start, end, v))
                                    })))
                    })
            } else {
                !ident.is_empty()
                    && ident.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                    && joined(ident, is_pipe_joined_binding(m, start, end, ident))
            };
            if matches_pipe {
                let placeholder = &raw[marker_start..name_start + rel_close + 1];
                out = out.replace(placeholder, "alpha|beta|gamma");
                replaced = true;
            }
            pos = name_start + rel_close + 1;
        } else {
            break;
        }
    }
    replaced.then_some((out, guarded))
}

fn is_pipe_joined_expr(m: &Module<'_>, mut lo: usize, mut hi: usize) -> bool {
    while lo < hi && m.text(lo) == "(" && close_of(&m.toks, lo) == Some(hi) {
        lo += 1;
        hi -= 1;
    }
    if lo >= hi {
        return false;
    }
    if hi >= lo + 5
        && m.toks[lo].kind == Kind::Str
        && unescape(&m.toks[lo]) == "|"
        && m.text(lo + 1) == "."
        && m.text(lo + 2) == "join"
        && m.text(lo + 3) == "("
        && close_of(&m.toks, lo + 3) == Some(hi)
    {
        return true;
    }
    if hi >= lo + 5
        && m.text(hi - 5) == "."
        && m.text(hi - 4) == "join"
        && m.text(hi - 3) == "("
        && m.toks[hi - 2].kind == Kind::Str
        && unescape(&m.toks[hi - 2]) == "|"
        && m.text(hi - 1) == ")"
    {
        let mut depth = 0i32;
        for t in lo..hi - 5 {
            match m.text(t) {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth -= 1,
                "+" | "-" | "*" | "/" | "?" | ":" | "||" | "&&" | "??" if depth == 0 => {
                    return false;
                }
                _ => {}
            }
        }
        return depth == 0;
    }
    false
}

/// Conservative straight-line binding check for dynamic `'|'.join(...)` regex variables.
/// Returns the joined expression ONLY when the last top-level unconditional assignment to `name` in
/// `start..end` is a raw pipe-joined expression AND `name` is never reassigned in any subsequent
/// block, arrow, or conditional before `end`. Anything ambiguous yields `None`.
fn is_pipe_joined_binding(m: &Module<'_>, start: usize, end: usize, name: &str) -> Option<Range> {
    // Work backwards from the use. Only a plain top-level assignment can
    // establish the fact. Any other write (also in a closure, default,
    // loop header or destructuring pattern) kills it.
    for &k in m.occurrences(name, (start, end)).iter().rev() {
        if matches!(m.text(k.wrapping_sub(1)), "." | "?.") {
            continue;
        }
        if m.text(k + 1) == ":"
            && (k + 2..end)
                .take_while(|&i| !matches!(m.text(i), ";" | "}"))
                .any(|i| m.text(i) == "=")
        {
            return None;
        }
        if !writes(m, k, end) {
            continue;
        }
        let head = if matches!(m.text(k.wrapping_sub(1)), "const" | "let" | "var") {
            k - 1
        } else {
            k
        };
        if m.text(k + 1) != "=" || !at_top_level_stmt(m, start, head) {
            return None;
        }
        let mut stop = k + 2;
        while stop < end && m.text(stop) != ";" {
            stop = match m.text(stop) {
                "(" | "[" | "{" => close_of(&m.toks, stop).unwrap_or(end).min(end),
                ")" | "]" | "}" => break,
                _ => stop + 1,
            };
        }
        return is_pipe_joined_expr(m, k + 2, stop).then_some((k + 2, stop));
    }
    None
}

/// How the regex literal at `i` is used, or `None` when it is an ordinary string.
fn regex_usage(m: &Module<'_>, i: usize) -> Option<Usage> {
    let python = |name: &str| {
        if name == "match" {
            Some(Usage::Decides(Implicit::Start))
        } else {
            method_usage(name)
        }
    };
    let callee = (m.text(i.wrapping_sub(1)) == "(").then(|| m.text(i.wrapping_sub(2)));
    let mut end = i + 1;
    if matches!(m.toks[i].kind, Kind::Str | Kind::Template) {
        match (m.lang, callee?) {
            (Lang::Web, "RegExp") | (Lang::Go, "MustCompile" | "Compile") => {}
            (Lang::Rust, "new") if m.text(i.wrapping_sub(4)).ends_with("Regex") => {}
            (Lang::Python, "compile") if m.text(i.wrapping_sub(4)) == "re" => {}
            (Lang::Python, name) if m.text(i.wrapping_sub(4)) == "re" => return python(name),
            (Lang::Go, "MatchString") => return Some(Usage::Decides(Implicit::None)),
            _ => return None,
        }
        end = close_of(&m.toks, i - 1)?;
    } else if let Some(name) = callee.filter(|_| m.text(i.wrapping_sub(3)) == ".") {
        // `s.replace(/../, ..)`, `s.search(/../)` compares an index, `z.regex(/../)` validates.
        return Some(method_usage(name).unwrap_or(Usage::Unknown));
    }
    // Direct use: `/../.test(s)`, `Regex::new(..).unwrap().is_match(s)`.
    while m.text(end) == "." || m.text(end) == "?" {
        let name = m.text(end + 1);
        let found = if m.lang == Lang::Python {
            python(name)
        } else {
            method_usage(name)
        };
        if let Some(usage) = found {
            return Some(usage);
        }
        end = match call_open(m, end + 1) {
            Some((_, close)) => close,
            None => end + 1,
        };
    }
    // Named pattern: look at every method called on the name.
    let mut k = i;
    while k > 0 && !matches!(m.text(k - 1), ";" | "}") {
        k -= 1;
        if matches!(m.text(k), "const" | "let" | "var" | "static") {
            break;
        }
    }
    let name = (k..i).filter_map(|j| m.ident(j)).find(|t| {
        !matches!(
            *t,
            "const" | "let" | "var" | "static" | "pub" | "export" | "ref" | "mut" | "crate"
        )
    })?;
    let scan_end = m.func_at(i).map_or(m.toks.len(), |fi| m.funcs[fi].body.1);
    let mut usage = Usage::Unknown;
    for j in i..scan_end {
        if m.ident(j) != Some(name) || m.text(j + 1) != "." {
            continue;
        }
        let method = m.text(j + 2);
        let found = if m.lang == Lang::Python {
            python(method)
        } else {
            method_usage(method)
        };
        match found {
            Some(Usage::Scans) => return Some(Usage::Scans),
            Some(other) if usage == Usage::Unknown => usage = other,
            _ => {}
        }
    }
    Some(usage)
}

/// Whether `name` is declared as a map or set anywhere in the module.
fn is_container(m: &Module<'_>, name: &str) -> bool {
    (0..m.toks.len()).any(|i| {
        if m.ident(i) != Some(name) || !matches!(m.text(i + 1), ":" | "=" | ":=" | "map") {
            return false;
        }
        let line = m.toks[i].line;
        (i + 1..(i + 30).min(m.toks.len()))
            .take_while(|&k| m.toks[k].line == line && m.text(k) != ";")
            .any(|k| {
                CONTAINERS.contains(&m.text(k))
                    || (m.text(k) == "{" && m.text(k + 1) == "}" && m.lang != Lang::Rust)
            })
    })
}

/// Is `range` used directly as a lookup key?
fn key_position(m: &Module<'_>, range: Range) -> bool {
    let (mut lo, hi) = range;
    if m.text(lo.wrapping_sub(1)) == "&" {
        lo -= 1;
    }
    let before = m.text(lo.wrapping_sub(1));
    let after = m.text(hi);
    if m.lang == Lang::Python && after == "in" {
        return m.ident(hi + 1).is_some_and(|n| is_container(m, n));
    }
    if m.lang == Lang::Python && after == "not" && m.text(hi + 1) == "in" {
        return m.ident(hi + 2).is_some_and(|n| is_container(m, n));
    }
    if before == "[" && after == "]" {
        return lo >= 2 && (m.ident(lo - 2).is_some() || m.text(lo - 2) == ")");
    }
    let method = matches!(
        m.text(lo.wrapping_sub(2)),
        "has"
            | "get"
            | "set"
            | "add"
            | "delete"
            | "insert"
            | "contains"
            | "contains_key"
            | "entry"
            | "remove"
            | "setdefault"
            | "pop"
    );
    before == "("
        && method
        && m.text(lo.wrapping_sub(3)) == "."
        && m.ident(lo.wrapping_sub(4))
            .is_some_and(|n| is_container(m, n))
}

fn is_key_use(p: &Program<'_>, mi: usize, built: &Built) -> bool {
    let m = &p.modules[mi];
    if key_position(m, built.range) {
        return true;
    }
    let Some(fi) = p.func_at(mi, built.range.0) else {
        return false;
    };
    let f = &m.funcs[fi];
    // `key := <expr>` and later `m[key]`.
    let lower = f.name.to_ascii_lowercase();
    if (lower.contains("key") || lower.contains("cache") || lower.contains("lookup"))
        && !["display", "debug", "print", "log", "summary"]
            .iter()
            .any(|v| lower.contains(v))
        && (m.text(built.range.0.wrapping_sub(1)) == "return" || built.range.1 >= f.body.1)
    {
        return true;
    }
    let eq = built.range.0.wrapping_sub(1);
    if matches!(m.text(eq), "=" | ":=") {
        let start = (f.body.0..eq)
            .rev()
            .find(|&k| matches!(m.text(k), ";" | "{" | "}"))
            .map_or(f.body.0, |k| k + 1);
        let name = (start..eq)
            .filter_map(|k| m.ident(k))
            .find(|t| !matches!(*t, "const" | "let" | "var" | "mut"));
        return name.is_some_and(|name| {
            (eq..f.body.1).any(|k| m.ident(k) == Some(name) && key_position(m, (k, k + 1)))
        });
    }
    // `fn key_of(a, b) { <expr> }` whose result is used as a key by some caller.
    let whole =
        m.text(eq) == "return" || built.range.0 == f.body.0 || at_statement(m, built.range.0);
    let ends = built.range.1 >= f.body.1 || matches!(m.text(built.range.1), ";" | "}");
    whole
        && ends
        && p.callers(mi, fi)
            .unwrap_or_default()
            .sites
            .iter()
            .any(|&(cm, tok)| {
                let c = &p.modules[cm];
                let Some((_, close)) = call_open(c, tok) else {
                    return false;
                };
                let start = receiver_start(c, close);
                if key_position(c, (start, close)) {
                    return true;
                }
                let assigned = matches!(c.text(start.wrapping_sub(1)), "=" | ":=")
                    .then(|| c.ident(start.wrapping_sub(2)))
                    .flatten();
                let body = p
                    .func_at(cm, tok)
                    .map_or((0, c.toks.len()), |g| c.funcs[g].body);
                assigned.is_some_and(|name| {
                    (close..body.1).any(|k| c.ident(k) == Some(name) && key_position(c, (k, k + 1)))
                })
            })
}

enum KeyOrigin<'a> {
    /// Literal, numeric, own key or a declared finite type.
    Closed,
    Parameter(&'a str),
    /// Validated input collection and the exact loop binding its element.
    Element(&'a str, usize),
    Unknown,
}

fn key_origin<'a>(
    m: &Module<'a>,
    f: &Func<'a>,
    site: usize,
    key: &str,
    dict: &str,
) -> KeyOrigin<'a> {
    if let Some(p) = f.params.iter().find(|p| p.name == key) {
        return match p.class {
            Ty::Str | Ty::Untyped => KeyOrigin::Parameter(p.name),
            _ => KeyOrigin::Closed,
        };
    }
    // Pick the INNERMOST enclosing `for` loop that binds `key` (avoiding shadowed outer loops).
    let mut best_loop: Option<(usize, usize, Range)> = None;
    for i in f.body.0..f.body.1 {
        if m.text(i) != "for" || m.text(i + 1) != "(" {
            continue;
        }
        let Some(close) = close_of(&m.toks, i + 1) else {
            continue;
        };
        let loop_body = if m.text(close) == "{" {
            match close_of(&m.toks, close) {
                Some(end) => (close + 1, end - 1),
                None => (close, f.body.1),
            }
        } else {
            let end = (close..f.body.1)
                .find(|&k| m.text(k) == ";")
                .unwrap_or(f.body.1);
            (close, end)
        };
        if !(loop_body.0 <= site && site < loop_body.1) {
            continue;
        }
        let binds_key = match (i + 2..close).find(|&k| matches!(m.text(k), "of" | "in")) {
            Some(of) => m.mentions((i + 2, of), &[key]),
            // For C-style `for`, match only numeric loop counters (`let k = 0`, `k++`, `++k`, `k += 1`),
            // NOT member properties (`obj.k++`), string appends (`k += ""`), or arbitrary calls.
            None => (i + 2..close).any(|t| {
                m.ident(t) == Some(key)
                    && m.text(t.wrapping_sub(1)) != "."
                    && (matches!(m.text(t + 1), "++" | "--")
                        || matches!(m.text(t.wrapping_sub(1)), "++" | "--")
                        || (matches!(m.text(t + 1), "=" | "+=" | "-=")
                            && m.toks.get(t + 2).is_some_and(|v| v.kind == Kind::Num)))
            }),
        };
        if !binds_key {
            continue;
        }
        if best_loop.is_none_or(|(_, _, b)| loop_body.1 - loop_body.0 < b.1 - b.0) {
            best_loop = Some((i, close, loop_body));
        }
    }
    let Some((i, close, _)) = best_loop else {
        return KeyOrigin::Unknown;
    };
    let Some(of) = (i + 2..close).find(|&k| matches!(m.text(k), "of" | "in")) else {
        return KeyOrigin::Closed;
    };
    if m.text(of) == "in" || m.mentions((of + 1, close), &[dict]) {
        return KeyOrigin::Closed;
    }
    // Reject destructuring loop headers (`for (const [k] of items)` unpacks 1st code point!).
    if (i + 2..of).any(|t| matches!(m.text(t), "[" | "{")) {
        return KeyOrigin::Unknown;
    }
    // Whitelist the whole source expression. A mere mention of a string
    // collection says nothing about property chains or later assignments.
    let mut expr = (of + 1, close - 1);
    let mut before = i;
    let mut split = false;
    let mut visited = HashSet::new();
    while expr.0 < expr.1 {
        let (a, b) = expr;
        let Some(src) = m.ident(a) else { break };
        if !visited.insert(src) {
            break;
        }
        if b == a + 6
            && m.text(a + 1) == "."
            && m.text(a + 2) == "split"
            && m.text(a + 3) == "("
            && m.toks[a + 4].kind == Kind::Str
            && !unescape(&m.toks[a + 4]).is_empty()
            && m.text(a + 5) == ")"
            && !split
        {
            split = true;
        } else if b != a + 1 {
            break;
        }
        let mut init = None;
        for &k in m.occurrences(src, (f.body.0, before)) {
            if matches!(m.text(k.wrapping_sub(1)), "let" | "const" | "var") {
                if init.is_some() || !at_top_level_stmt(m, f.body.0, k - 1) {
                    return KeyOrigin::Unknown;
                }
                let mut eq = k + 1;
                if m.text(eq) == ":" {
                    while eq < before && !matches!(m.text(eq), "=" | ";") {
                        eq += 1;
                    }
                }
                if eq >= before || m.text(eq) != "=" {
                    return KeyOrigin::Unknown;
                }
                let Some(end) = (eq + 1..before).find(|&t| m.text(t) == ";") else {
                    return KeyOrigin::Unknown;
                };
                init = Some((k, (eq + 1, end)));
            } else if writes(m, k, before) {
                return KeyOrigin::Unknown;
            }
        }
        if let Some((decl, rhs)) = init {
            before = decl;
            expr = rhs;
            continue;
        }
        if let Some(p) = f.params.iter().find(|p| p.name == src)
            && matches!(
                (p.class, split),
                (Ty::StrSeq | Ty::Untyped, false) | (Ty::Str, true)
            )
        {
            return KeyOrigin::Element(p.name, i);
        }
        break;
    }
    KeyOrigin::Unknown
}

#[derive(Clone, Debug)]
struct UrlPart {
    module: usize,
    tok: usize,
    /// Normalised component text (`owner`, `self.owner`).
    name: String,
    /// Query parameter name, empty for path segments.
    key: String,
    query: bool,
    escaped: bool,
    /// A parameter or an own field. Fields of other values may have been validated by their maker.
    typed: bool,
}

/// Components of a URL that sit in a query value or a path segment.
fn url_parts(p: &Program<'_>, mi: usize, tok: usize, built: &Built) -> Vec<UrlPart> {
    let m = &p.modules[mi];
    let literal: String = built
        .parts
        .iter()
        .map(|part| match part {
            Part::Lit(s) => s.as_str(),
            Part::Arg { .. } => "\u{1}",
        })
        .collect();
    let web = literal.contains("://") || literal.starts_with('/') || literal.starts_with("\u{1}/");
    if literal == "/\u{1}" {
        // Adds a leading slash to a whole path; the argument is not one component.
        return Vec::new();
    }
    let query_like = literal.contains(['?', '&']) && literal.contains('=');
    if literal.contains(char::is_whitespace) || !(web || query_like) {
        return Vec::new();
    }
    let func = p.func_at(mi, tok).map(|f| &m.funcs[f]);
    let mut out = Vec::new();
    let mut before = String::new();
    for part in &built.parts {
        match part {
            Part::Lit(s) => before.push_str(s),
            Part::Arg { text, verb } => {
                let query = before.ends_with('=') && before.contains(['?', '&']);
                let segment = before.ends_with('/') && !before.ends_with("//");
                let bare = text.trim_start_matches(['&', '*']);
                let expression: Vec<&str> = words(text).collect();
                let mut escaped = expression.iter().any(|w| is_escape(w));
                let name = if escaped {
                    let inner = expression
                        .iter()
                        .rev()
                        .find(|w| !is_escape(w) && **w != "to_string");
                    inner.map_or(bare, |w| *w).to_string()
                } else {
                    bare.rsplit('.').next().unwrap_or(bare).to_string()
                };
                if let Some(f) = func
                    && !escaped
                {
                    // `let owner = encode(&self.owner);` before the format call.
                    escaped = (f.body.0..f.body.1).any(|k| {
                        m.ident(k) == Some(bare)
                            && matches!(m.text(k + 1), "=" | ":=")
                            && flow(m, f.body, (k, k + 1))
                                .iter()
                                .any(|&j| m.ident(j).is_some_and(is_escape))
                    });
                }
                let param = func.and_then(|f| f.params.iter().find(|q| q.name == bare));
                let numeric = verb.is_some()
                    || param.is_some_and(|q| !matches!(q.class, Ty::Str | Ty::Untyped));
                if (query || segment) && !numeric && !name.is_empty() {
                    let key = before.rsplit(['?', '&']).next().unwrap_or("");
                    out.push(UrlPart {
                        module: mi,
                        tok,
                        name,
                        key: if query {
                            key.trim_end_matches('=').to_string()
                        } else {
                            String::new()
                        },
                        query,
                        escaped,
                        typed: param.is_some()
                            || ["self.", "this."].iter().any(|s| bare.starts_with(s)),
                    });
                }
                before.push('\u{1}');
            }
        }
    }
    out
}
