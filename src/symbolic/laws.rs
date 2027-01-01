//! Site finders and violation predicates for each defect law.
//!
//! A law only says where to look and what counts as a violation there. Guards, callers and value
//! flow are decided by [`crate::symbolic::replay`] and [`Program::settle`], so no law carries its own list of
//! accepted guard spellings.

use std::collections::{BTreeMap, HashSet};
use std::path::Path;

use crate::symbolic::concat::{Alphabet, Built, Part, alphabet, built_at, is_escape, words};
use crate::symbolic::lex::{Kind, Lang, close_of, unescape};
use crate::symbolic::module::{Func, Module, Param, Ty, join, split_commas};
use crate::symbolic::replay::{
    Env, Eval, Num, Reach, Val, expression_start, operands, receiver_start, replay,
};
use crate::symbolic::rx::{Implicit, Precedence, anchor_precedence};
use crate::symbolic::{
    Law, Local, Obligation, Outcome, Program, Status, call_open, show, stronger, witness_env,
    witnesses,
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

const PROTOTYPE_KEYS: &[&str] = &[
    "constructor",
    "toString",
    "valueOf",
    "hasOwnProperty",
    "__proto__",
];

impl<'a> Laws<'_, 'a> {
    fn emit(&mut self, law: Law, mi: usize, tok: usize, witness: String, outcome: Option<Outcome>) {
        let Some((status, reason)) = outcome else {
            return;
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
        let pattern = if has_literal_pipe {
            raw_pattern
        } else {
            match materialize_joined_alt(m, self.p.func_at(mi, i), i, &raw_pattern) {
                Some(mat) => mat,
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
        let delimiters: String = args.windows(2).map(|w| between(w[0], w[1])).collect();
        let prose = delimiters.chars().any(|c| c.is_alphabetic());
        if prose {
            return;
        }
        if delimiters.contains(|c: char| c.is_control()) {
            self.emit(
                Law::KeyInjectivity,
                mi,
                i,
                String::new(),
                Some((Status::Discharged, "control-character delimiter".into())),
            );
            return;
        }
        let classes: Vec<(usize, &str, Alphabet)> = args
            .iter()
            .filter_map(|&k| match &built.parts[k] {
                Part::Arg { text, closed } => {
                    Some((k, text.as_str(), alphabet(func, text, *closed, &delimiters)))
                }
                Part::Lit(_) => None,
            })
            .collect();
        let closed = classes.iter().filter(|c| c.2 == Alphabet::Closed).count();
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
        let open: Vec<_> = classes.iter().filter(|c| c.2 == Alphabet::Any).collect();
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
        if m.lang == Lang::Rust
            && !uses_any(
                m,
                &t_flow,
                &[
                    "to_string_lossy",
                    "to_str",
                    "to_string",
                    "display",
                    "as_str",
                ],
            )
        {
            let reason = "`Path::starts_with` compares whole components";
            self.emit(
                Law::PathPrefix,
                mi,
                i,
                String::new(),
                Some((Status::Discharged, reason.into())),
            );
            return;
        }
        let separated = b_flow.iter().any(|&k| {
            let t = &m.toks[k];
            match t.kind {
                Kind::Str | Kind::Template | Kind::Char => {
                    t.text.ends_with(['/', '\\']) || t.text.ends_with("sep}")
                }
                Kind::Ident => matches!(
                    t.text,
                    "sep" | "Separator" | "PathSeparator" | "MAIN_SEPARATOR" | "MAIN_SEPARATOR_STR"
                ),
                _ => false,
            }
        });
        let component_check = (body.0..body.1).any(|k| {
            matches!(
                m.text(k),
                "is_relative_to"
                    | "relative_to"
                    | "commonpath"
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
        let boundary_followup = matches!(m.text(close), "&&" | "and")
            && has_sep_lit(close + 1, expr_end)
            && (close + 1..expr_end).any(|k| {
                matches!(
                    m.text(k),
                    "[" | "charAt" | "at" | "slice" | "as_bytes" | "bytes"
                ) || (target_ident.is_some()
                    && m.ident(k) == target_ident
                    && matches!(m.text(k + 1), "[" | "."))
            });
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
                Status::Discharged,
                "a component-wise check is applied as well".into(),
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
        for p in f
            .params
            .iter()
            .filter(|p| p.class == Ty::Float && uses(m, &deps, p.name))
        {
            let env = Env::from([(p.name, Val::Num(f64::NAN, Num::Real))]);
            let run = |values: &Env<'a>| {
                let arrival = replay(m, f.body, i, values.clone());
                match arrival.reach {
                    Reach::No(line) => guard(m, line),
                    Reach::Unknown => Local::Open,
                    Reach::Yes => match Eval::new(m, &arrival.env).range(lo, hi) {
                        Val::Bool(false) if matches!(values.get(p.name),Some(Val::Num(n,_)) if n.is_nan()) => {
                            Local::Hit
                        }
                        Val::Bool(true) if !arrival.existential => {
                            Local::Safe("the assertion holds on replay".into())
                        }
                        _ => Local::Open,
                    },
                }
            };
            let outcome = self.p.settle((mi, fi), &env, true, &run);
            self.emit(
                Law::FiniteResult,
                mi,
                i,
                format!("{}=NaN: {} = false", p.name, join(&m.toks, lo, hi)),
                outcome,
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
        let mut best = None;
        let mut witness = String::new();
        let direct = flow(m, f.body, (receiver.0, close));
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
                                .map(|r| Eval::new(m, &arrival.env).range(r.0, r.1));
                            let nan = |v: &Val| matches!(v, Val::Num(n, _) if n.is_nan());
                            if seen.iter().any(nan) {
                                Local::Hit
                            } else if seen.contains(&Val::Tainted) {
                                Local::Open
                            } else if seen.iter().all(|v| *v == Val::Free) {
                                Local::Unrelated
                            } else if arrival.existential {
                                Local::Open
                            } else {
                                Local::Safe("NaN is replaced before the comparison".into())
                            }
                        }
                    }
                };
                self.p.settle((mi, fi), &env, true, &run)
            } else {
                self.nan_elements(m, f, p, i)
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
        self.emit(Law::NanOrder, mi, i, witness, best);
    }

    /// Comparator closures over a float collection: the operands are elements, not parameters.
    fn nan_elements(
        &self,
        m: &Module<'a>,
        f: &Func<'a>,
        p: &Param<'a>,
        site: usize,
    ) -> Option<Outcome> {
        let floats = p.class == Ty::FloatSeq
            || (p.class == Ty::Seq && (p.ty.contains("f64") || p.ty.contains("f32")))
            || (p.class == Ty::Seq && self.float_field(&p.ty, m, site));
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
        // Only a parameter typed directly with `NotNan` guarantees NaN-free elements; upstream
        // `.filter(|&x| NotNan::new(x).is_err())` or `total_cmp`/`OrderedFloat` filters can
        // retain NaN, so downgrade all source-level filter/wrapper expressions to `Status::Open`!
        if p.ty.contains("NotNan") {
            return Some((
                Status::Discharged,
                "collection parameter uses a NaN-free wrapper type (`NotNan`)".into(),
            ));
        }
        if uses_any(m, &source, &["NotNan", "total_cmp", "OrderedFloat"])
            || uses_any(m, &source, NAN_FILTERS)
        {
            return Some((
                Status::Open,
                "collection expression filters or compares floats; NaN-freeness not modelled"
                    .into(),
            ));
        }
        // Check comparator closure body itself (`open..site`) for explicit NaN guards or
        // IEEE self-inequality checks (`a != a || b != b`).
        let closure_slice: Vec<usize> = (open..site).collect();
        let closure_self_neq = (open..site).any(|k| {
            m.text(k) == "!="
                && k > open
                && m.ident(k - 1).is_some()
                && m.ident(k - 1) == m.ident(k + 1)
        });
        if uses_any(m, &closure_slice, NAN_FILTERS) || closure_self_neq {
            return Some((
                Status::Open,
                "comparator closure checks NaN/finiteness before partial_cmp".into(),
            ));
        }
        // Collect parameter `p.name` plus any local alias identifiers from `receiver` / `source`
        // (excluding unrelated parameters like `limit` in `if limit.is_nan() { return; }`)!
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
        let pre_end = receiver.0.clamp(f.body.0, open);
        let pre_has_control = (f.body.0..pre_end).any(|j| {
            matches!(
                m.text(j),
                "if" | "assert" | "debug_assert" | "ensure" | "return" | "retain" | "for"
            )
        });
        let mut pre_sort_nan_guard = false;
        if pre_has_control {
            // Split `f.body.0..pre_end` into top-level statements so an unrelated
            // `if limit.is_nan() { return; }` does not match `xs` from the sort receiver
            // or from an unrelated `let n = xs.len();` statement, while local aliases like
            // `ys.retain(|x| !x.is_nan());`, ordering guards (`xs.iter().all(|x| *x >= 0.0)`),
            // and NaN-scrubbing loops (`for x in xs.iter_mut() { *x = x.max(0.0); }`) stay Open!
            let mut stmt_start = f.body.0;
            let mut bdepth = 0i32;
            let mut idx = f.body.0;
            while idx <= pre_end {
                let end_stmt = if idx == pre_end {
                    true
                } else {
                    match m.text(idx) {
                        "(" | "[" | "{" => {
                            bdepth += 1;
                            false
                        }
                        ")" | "]" => {
                            bdepth = (bdepth - 1).max(0);
                            false
                        }
                        "}" => {
                            bdepth = (bdepth - 1).max(0);
                            bdepth == 0
                        }
                        ";" if bdepth == 0 => true,
                        _ => false,
                    }
                };
                if end_stmt {
                    let stmt_end = (idx + 1).min(pre_end);
                    let stmt: Vec<usize> = (stmt_start..stmt_end).collect();
                    let touches_alias = alias_names.iter().any(|&a| uses(m, &stmt, a));
                    let has_nan_or_order_scrub = uses_any(m, &stmt, NAN_FILTERS)
                        || (stmt.iter().any(|&t| matches!(m.text(t), "all" | "any"))
                            && stmt
                                .iter()
                                .any(|&t| matches!(m.text(t), ">=" | "<=" | ">" | "<" | "!=")))
                        || (stmt.iter().any(|&t| m.text(t) == "iter_mut")
                            && stmt
                                .iter()
                                .any(|&t| matches!(m.text(t), "max" | "min" | "clamp")));
                    if touches_alias && has_nan_or_order_scrub {
                        pre_sort_nan_guard = true;
                        break;
                    }
                    stmt_start = stmt_end;
                }
                idx += 1;
            }
        }
        if pre_sort_nan_guard {
            return Some((
                Status::Open,
                "pre-sort NaN check or retain is present on this collection; exact exit/predicate not modelled".into(),
            ));
        }
        if uses_any(
            m,
            &source,
            &["max", "min", "filter", "filter_map", "retain"],
        ) {
            return Some((
                Status::Open,
                "elements are filtered by code outside the model".into(),
            ));
        }
        if m.doc_of(f).contains("# panics") {
            return Some((
                Status::Discharged,
                "the function documents this precondition".into(),
            ));
        }
        Some(if f.public {
            (
                Status::Proved,
                format!("`{}` compares unchecked elements of `{}`", f.name, p.name),
            )
        } else {
            (
                Status::Open,
                "private function: element values are not known".into(),
            )
        })
    }

    /// `a.score.partial_cmp(..)` where the element type declares `score: f64`.
    fn float_field(&self, ty: &str, home: &Module<'a>, site: usize) -> bool {
        let Some(field) = home.ident(site.wrapping_sub(2)) else {
            return false;
        };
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
                                    m.text(j) == field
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
        let right = (i + 1, crate::symbolic::concat::chain_end(m, i + 1));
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
            for w in super::parameter_witnesses(m, f, p).into_iter().take(3) {
                let env = witness_env(f, p.name, &w);
                let run = |e: &Env<'a>| arithmetic(m, f, i, e, &check);
                let mut outcome = self.p.settle((mi, fi), &env, true, &run);
                // `ZeroDivisionError` for an explicit scalar divisor is ordinary Python contract.
                if m.lang == Lang::Python
                    && matches!(p.class, Ty::Int | Ty::Float)
                    && let Some((s @ Status::Proved, _)) = &mut outcome
                {
                    *s = Status::Open;
                }
                let improved = stronger(best.clone(), outcome);
                if improved != best {
                    witness = format!("{}={}", p.name, show(&w));
                    best = improved;
                }
            }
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
        let span = (
            expression_start(m, i),
            crate::symbolic::concat::chain_end(m, i + 1),
        );
        let used = flow(m, f.body, span);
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
        let mut best = None;
        let mut witness = String::new();
        for p in f.params.iter().filter(|p| uses(m, &used, p.name)) {
            if !matches!(
                p.class,
                Ty::Uint | Ty::Seq | Ty::StrSeq | Ty::FloatSeq | Ty::Str
            ) {
                continue;
            }
            for w in super::parameter_witnesses(m, f, p).into_iter().take(3) {
                let outcome = self
                    .p
                    .settle((mi, fi), &witness_env(f, p.name, &w), true, &run);
                let improved = stronger(best.clone(), outcome);
                if improved != best {
                    witness = format!("{}={}", p.name, show(&w));
                    best = improved;
                }
            }
        }
        // `a - b` over two unsigned parameters is a relation, not a single bad value.
        let pair = [i - 1, i + 1].map(|k| {
            f.params
                .iter()
                .find(|p| p.class == Ty::Uint && m.ident(k) == Some(p.name))
                .map(|p| p.name)
        });
        if let [Some(a), Some(b)] = pair
            && a != b
        {
            let env = Env::from([(a, Val::Num(0.0, Num::Uint)), (b, Val::Num(1.0, Num::Uint))]);
            let outcome = self
                .p
                .settle((mi, fi), &env, true, &run)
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
            let text = match Eval::new(m, &arrival.env).range(receiver.0, receiver.1) {
                Val::Str(s) => s,
                _ => return Local::Unrelated,
            };
            let mut verdict = if arrival.existential {
                Local::Open
            } else {
                Local::Safe("every offset falls on a character boundary".into())
            };
            // Evaluate ALL bounds before deciding `Local::Hit`: if ANY bound evaluates to
            // `Val::Nil` (e.g. `&s[1..s.find("z")?]`), the `?` returns early before slicing runs!
            let evaluated: Vec<(Val, bool)> = bounds
                .iter()
                .map(|&(r, inclusive)| (Eval::new(m, &arrival.env).range(r.0, r.1), inclusive))
                .collect();
            if evaluated.iter().any(|(v, _)| *v == Val::Nil) {
                return verdict;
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
        let mut best = None;
        let mut witness = String::new();
        for p in f
            .params
            .iter()
            .filter(|p| p.class == Ty::Str && uses(m, &used, p.name))
        {
            for w in witnesses(m, f, Ty::Str) {
                let outcome = self
                    .p
                    .settle((mi, fi), &witness_env(f, p.name, &w), true, &run);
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
                            let outcome = self.p.settle((mi, fi), &env, true, &run);
                            // Probing finite offsets `{1, 2}` can existentially prove a bug, NEVER
                            // universally discharge all `usize` offsets (e.g. `if n < 3 { return ""; }`).
                            let outcome = match outcome {
                                Some((Status::Discharged, _)) => Some((
                                    Status::Open,
                                    "finite offset probe did not hit; larger offsets not modelled"
                                        .into(),
                                )),
                                other => other,
                            };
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
        // Do NOT heuristically upgrade unmodeled UTF-8 boundary APIs from `Status::Open` to
        // `Status::Discharged`: `replay` already discharges modeled `find`/`rfind`/`is_char_boundary`
        // paths cleanly, while unmodeled APIs stay honestly `Status::Open` (zero unsound discharges).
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

    fn mutable_default(&mut self, mi: usize, fi: usize) {
        let m = &self.p.modules[mi];
        let f = &m.funcs[fi];
        for p in &f.params {
            let Some((a, b)) = p.default else {
                continue;
            };
            let empty_call = matches!(m.text(a), "list" | "dict" | "set") && m.text(a + 1) == "(";
            if !(empty_call || matches!(m.text(a), "[" | "{")) {
                continue;
            }
            let uses: Vec<usize> = (f.body.0..f.body.1)
                .filter(|&i| m.ident(i) == Some(p.name) && m.text(i.wrapping_sub(1)) != ".")
                .collect();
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
            let mut outcome = (
                Status::Discharged,
                "the default is never mutated and never escapes".to_string(),
            );
            let mut site = f.sig;
            for i in uses {
                if m.text(i + 1) == "="
                    && m.text(i.wrapping_sub(1)) != ","
                    && at_top_level_stmt(m, f.body.0, i)
                {
                    outcome.1 = "rebound to a fresh object before use".into();
                    break;
                }
                let kept = m.text(i.wrapping_sub(1)) == "="
                    && m.text(i + 1) == ";"
                    && m.text(i.wrapping_sub(3)) == ".";
                let how = if kept {
                    let attribute = m.text(i - 2);
                    let mutated = (0..m.toks.len()).any(|k| {
                        m.ident(k) == Some(attribute)
                            && m.text(k.wrapping_sub(1)) == "."
                            && mutates(m, k)
                    });
                    if !mutated {
                        outcome = (
                            Status::Open,
                            "stored on the instance, but nothing in this module mutates it".into(),
                        );
                        site = i;
                        continue;
                    }
                    "mutated through the instance that keeps it"
                } else if mutates(m, i) {
                    "mutated in place"
                } else {
                    ""
                };
                if !how.is_empty() {
                    outcome = match doubt {
                        Some(reason) => (Status::Open, reason.into()),
                        None => (
                            Status::Proved,
                            format!("one object is created at definition time and {how}"),
                        ),
                    };
                    site = i;
                    break;
                }
                let passed = matches!(m.text(i.wrapping_sub(1)), "(" | "," | "return" | "yield")
                    && matches!(m.text(i + 1), ")" | "," | ";")
                    && !matches!(
                        m.text(i.wrapping_sub(2)),
                        "len"
                            | "list"
                            | "dict"
                            | "set"
                            | "tuple"
                            | "sorted"
                            | "sum"
                            | "enumerate"
                            | "iter"
                            | "any"
                            | "all"
                            | "bool"
                            | "max"
                            | "min"
                            | "copy"
                            | "deepcopy"
                    );
                if passed && outcome.0 == Status::Discharged {
                    outcome = (
                        Status::Open,
                        "the shared default escapes to code that may mutate it".into(),
                    );
                    site = i;
                }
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
        while matches!(
            m.text(at),
            "private" | "public" | "readonly" | "static" | "protected" | "this" | "."
        ) {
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
        let mention = |i: usize| m.ident(i) == Some(name);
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
            let typed_check = m.text(i.wrapping_sub(1)) == "typeof"
                || (m.text(i.wrapping_sub(1)) == "(" && m.text(i.wrapping_sub(2)) == "isArray");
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
                let mut bdepth = 0i32;
                let mut found = false;
                for j in redecl_lo..i {
                    match m.text(j) {
                        "{" => bdepth += 1,
                        "}" => bdepth -= 1,
                        _ if bdepth == 0
                            && m.ident(j) == Some(name)
                            && (matches!(m.text(j.wrapping_sub(1)), "const" | "let" | "var")
                                || (m.text(j.wrapping_sub(1)) != "."
                                    && matches!(m.text(j + 1), "=" | "&&=" | "||=" | "??="))
                                || (matches!(m.text(j.wrapping_sub(1)), "[" | "{" | ",")
                                    && (j + 1..i).take(6).any(|t| {
                                        matches!(m.text(t), "]" | "}") && m.text(t + 1) == "="
                                    }))) =>
                        {
                            found = true;
                            break;
                        }
                        _ => {}
                    }
                }
                found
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
            let outcome = if typed_check {
                Some((Status::Discharged, "type check on the lookup".into()))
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
                    KeyOrigin::Element(src_params, loop_at, loop_body) => {
                        let mut pre_env = Env::new();
                        for sp in src_params {
                            pre_env.insert(sp, Val::Tainted);
                        }
                        let arrival_loop = replay(m, f.body, loop_at, pre_env);
                        match arrival_loop.reach {
                            Reach::No(line) => Some((
                                Status::Discharged,
                                format!("loop excluded at {}:L{}", m.rel, line + 1),
                            )),
                            Reach::Unknown => Some((
                                Status::Open,
                                "a pre-loop guard on the input collection is outside the model"
                                    .into(),
                            )),
                            Reach::Yes => {
                                let mut any_hit = false;
                                let mut any_open = arrival_loop.existential;
                                for &proto in PROTOTYPE_KEYS {
                                    let mut env = arrival_loop.env.clone();
                                    env.insert(word, Val::Str(proto.into()));
                                    let arrival = replay(m, loop_body, i, env);
                                    match arrival.reach {
                                        Reach::No(_) => {}
                                        Reach::Unknown => any_open = true,
                                        Reach::Yes => {
                                            match Eval::new(m, &arrival.env).range(key.0, key.1) {
                                                Val::Str(s)
                                                    if PROTOTYPE_KEYS.contains(&s.as_str()) =>
                                                {
                                                    any_hit = true;
                                                    break;
                                                }
                                                Val::Str(_) | Val::Num(..) => {
                                                    if arrival.existential {
                                                        any_open = true;
                                                    }
                                                }
                                                _ => any_open = true,
                                            }
                                        }
                                    }
                                }
                                if any_hit {
                                    let callers = self.p.callers(mi, fi);
                                    let entry =
                                        f.public && callers.as_ref().is_none_or(Vec::is_empty);
                                    Some(if entry {
                                        (
                                            Status::Proved,
                                            format!("`{word}` ranges over caller-supplied strings"),
                                        )
                                    } else {
                                        (
                                            Status::Open,
                                            format!(
                                                "`{word}` ranges over input strings; caller constraints not settled"
                                            ),
                                        )
                                    })
                                } else if any_open {
                                    Some((
                                        Status::Open,
                                        "loop-body guard on key is outside the model".into(),
                                    ))
                                } else {
                                    Some((
                                        Status::Discharged,
                                        "all prototype keys are excluded inside the loop".into(),
                                    ))
                                }
                            }
                        }
                    }
                    KeyOrigin::Parameter(param) => {
                        let env = Env::from([(param, Val::Str("constructor".into()))]);
                        let run = |e: &Env<'a>| {
                            let arrival = replay(m, f.body, i, e.clone());
                            match arrival.reach {
                                Reach::No(line) => return guard(m, line),
                                Reach::Unknown => return Local::Open,
                                Reach::Yes => {}
                            }
                            match Eval::new(m, &arrival.env).range(key.0, key.1) {
                                Val::Str(s) if PROTOTYPE_KEYS.contains(&s.as_str()) => Local::Hit,
                                Val::Str(_) | Val::Num(..) if !arrival.existential => {
                                    Local::Safe("the key is not an inherited name".into())
                                }
                                _ => Local::Open,
                            }
                        };
                        self.p.settle((mi, fi), &env, false, &run)
                    }
                }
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
                Some(Val::Tainted) => Local::Open,
                Some(_) if !arrival.existential => {
                    Local::Safe("the map is allocated before the write".into())
                }
                Some(_) => Local::Open,
                None => Local::Unrelated,
            }
        };
        let param = f.params.iter().find(|p| p.name == name);
        let outcome = match param {
            Some(p) if p.class == Ty::Map => {
                let nil = self
                    .p
                    .settle((mi, fi), &Env::from([(p.name, Val::Nil)]), true, &run);
                // A nil-only replay can exit at the first guard. A subsequent
                // assignment to nil also needs an initially allocated map.
                if (f.body.0..open).any(|i| {
                    m.ident(i) == Some(name) && m.text(i + 1) == "=" && m.text(i + 2) == "nil"
                }) {
                    let reset = self
                        .p
                        .settle((mi, fi), &Env::from([(p.name, Val::EmptyMap)]), true, &run)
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
            let sites = self.p.callers(u.module, fi).unwrap_or_default();
            !sites.is_empty()
                && sites.len() <= super::MAX_CALLERS
                && sites.iter().all(|&(cm, tok)| {
                    let c = &self.p.modules[cm];
                    let body = self
                        .p
                        .func_at(cm, tok)
                        .map_or((tok, tok), |g| c.funcs[g].body);
                    call_open(c, tok).is_some_and(|(a, b)| {
                        split_commas(&c.toks, a + 1, b - 1, false)
                            .get(slot)
                            .is_some_and(|&arg| {
                                flow(c, body, arg)
                                    .iter()
                                    .any(|&k| c.ident(k).is_some_and(is_escape))
                            })
                    })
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

/// Does the statement around token `i` change the Python object named there in place?
fn mutates(m: &Module<'_>, i: usize) -> bool {
    let method = m.text(i + 1) == "."
        && m.text(i + 3) == "("
        && matches!(
            m.text(i + 2),
            "append"
                | "extend"
                | "insert"
                | "add"
                | "update"
                | "setdefault"
                | "pop"
                | "remove"
                | "clear"
                | "sort"
                | "discard"
                | "popitem"
        );
    let store = m.text(i + 1) == "["
        && close_of(&m.toks, i + 1)
            .is_some_and(|c| matches!(m.text(c), "=" | "+=" | "-=" | "|=") || deleted(m, i));
    method || store || matches!(m.text(i + 1), "+=" | "|=")
}

fn deleted(m: &Module<'_>, i: usize) -> bool {
    m.text(receiver_start(m, i + 1).wrapping_sub(1)) == "del"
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
        Reach::Yes => match check(operands(m, op, f.body.1, &arrival.env)) {
            Local::Safe(_) if arrival.existential => Local::Open,
            other => other,
        },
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
) -> Option<String> {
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
                                    && m.ident(a + 2)
                                        .is_some_and(|v| is_pipe_joined_binding(m, start, end, v))))
                    })
            } else {
                !ident.is_empty()
                    && ident.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                    && is_pipe_joined_binding(m, start, end, ident)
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
    replaced.then_some(out)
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
/// Returns `true` ONLY when the last top-level unconditional assignment to `name` in `start..end`
/// is a raw pipe-joined expression AND `name` is never reassigned in any subsequent block,
/// arrow, or conditional before `end` (fail-closed to `false` / `Status::Open` on ambiguity).
fn is_pipe_joined_binding(m: &Module<'_>, start: usize, end: usize, name: &str) -> bool {
    let mut paren_depth = 0i32;
    let mut brace_depth = 0i32;
    let mut latest: Option<(usize, usize)> = None;
    let mut k = start;
    while k < end {
        let txt = m.text(k);
        // Skip nested function / closure bodies cleanly (skip past parameter parens first so
        // `def f(cfg={}):` doesn't mistake `{}` in defaults/types for the body). If the skipped
        // body mutates `name` (e.g. JS `const wrap = () => { p = ... }; wrap();` or Python
        // `nonlocal p`), conservatively invalidate any earlier `latest` pipe-join binding!
        let writes_in_range = |lo_r: usize, hi_r: usize| -> bool {
            (lo_r..hi_r).any(|t| {
                m.ident(t) == Some(name)
                    && m.text(t.wrapping_sub(1)) != "."
                    && (matches!(m.text(t + 1), "=" | "+=" | ":=" | "&&=" | "||=" | "??=")
                        || (m.text(t + 1) == ":"
                            && (t + 2..hi_r)
                                .take_while(|&u| !matches!(m.text(u), ";" | "{" | "}"))
                                .any(|u| m.text(u) == "="))
                        || (matches!(m.text(t.wrapping_sub(1)), "{" | "[" | ",")
                            && (t + 1..hi_r)
                                .take_while(|&u| m.text(u) != ";")
                                .take(6)
                                .any(|u| matches!(m.text(u), "}" | "]") && m.text(u + 1) == "="))
                        || (m.text(t + 1) == ","
                            && (t + 2..hi_r)
                                .take_while(|&u| !matches!(m.text(u), ";" | "{" | "}" | "(" | ")"))
                                .take(12)
                                .any(|u| m.text(u) == "=")))
            })
        };
        if matches!(txt, "def" | "fn" | "function") && k > start {
            let mut j = k + 1;
            while j < end && m.text(j) != "{" {
                if matches!(m.text(j), "(" | "[") {
                    j = close_of(&m.toks, j).unwrap_or(end);
                } else {
                    j += 1;
                }
            }
            if j < end
                && m.text(j) == "{"
                && let Some(cl) = close_of(&m.toks, j)
                && cl <= end
            {
                if writes_in_range(j + 1, cl) {
                    latest = None;
                }
                k = cl;
                continue;
            }
        }
        if txt == "=>"
            && m.text(k + 1) == "{"
            && let Some(cl) = close_of(&m.toks, k + 1)
            && cl <= end
        {
            if writes_in_range(k + 2, cl) {
                latest = None;
            }
            k = cl;
            continue;
        }
        match txt {
            "(" | "[" => {
                paren_depth += 1;
                k += 1;
                continue;
            }
            ")" | "]" => {
                paren_depth = (paren_depth - 1).max(0);
                k += 1;
                continue;
            }
            "{" => {
                // Skip nested block-local `const`/`let` destructuring (`if (cfg) { const { p = ... } = cfg; }`)
                // ONLY when `name` is not written inside a default initializer expression (`{ a = (p = ...) }`);
                // for `({ p } = ...)`, `var { p } = ...`, and object literals `{ run() { p = ... } }`,
                // scan all writes to `name` and invalidate `latest`!
                if m.lang == Lang::Web
                    && m.toks[k].kind != Kind::Layout
                    && matches!(
                        m.text(k.wrapping_sub(1)),
                        "const" | "let" | "var" | "=" | "(" | "," | "return"
                    )
                    && let Some(cl) = close_of(&m.toks, k)
                    && cl <= end
                {
                    let is_nested_block_decl =
                        brace_depth > 0 && matches!(m.text(k.wrapping_sub(1)), "const" | "let");
                    if !is_nested_block_decl {
                        if writes_in_range(k + 1, cl)
                            || (m.text(cl) == "="
                                && (k + 1..cl).any(|t| {
                                    m.ident(t) == Some(name) && m.text(t.wrapping_sub(1)) != "."
                                }))
                        {
                            latest = None;
                        }
                    } else {
                        // Even inside `const { a = (p = ...) } = cfg`, a parenthesized/nested write
                        // to outer `p` inside a default expression mutates outer `p`!
                        let writes_in_default = (k + 1..cl).any(|t| {
                            m.ident(t) == Some(name)
                                && m.text(t.wrapping_sub(1)) == "("
                                && matches!(m.text(t + 1), "=" | "+=" | "&&=" | "||=" | "??=")
                        });
                        if writes_in_default {
                            latest = None;
                        }
                    }
                    k = cl;
                    continue;
                }
                brace_depth += 1;
                k += 1;
                continue;
            }
            "}" => {
                brace_depth = (brace_depth - 1).max(0);
                k += 1;
                continue;
            }
            _ => {}
        }
        // Catch ANY write to `name` — including Python annotated `p: str = ...`, walrus `p := ...`,
        // parenthesized `(p = ...)`, destructured `({ p } = ...)` / `[p] = [...]`, compound logical
        // `p &&= ...` / `p ||= ...` / `p ??= ...`, and unbracketed Python tuple unpacking `p, _ = ...`.
        if k + 2 < end && m.ident(k) == Some(name) && m.text(k.wrapping_sub(1)) != "." {
            let is_walrus_or_paren_write = matches!(m.text(k + 1), ":=" | "&&=" | "||=" | "??=")
                || (paren_depth > 0 && matches!(m.text(k + 1), "=" | "+=" | "&&=" | "||=" | "??="));
            let is_annotated_assign = m.text(k + 1) == ":"
                && (k + 2..end)
                    .take_while(|&t| !matches!(m.text(t), ";" | "{" | "}" | "\n"))
                    .any(|t| m.text(t) == "=");
            let is_destr_assign = matches!(m.text(k.wrapping_sub(1)), "{" | "[" | ",")
                && (k + 1..end)
                    .take_while(|&t| !matches!(m.text(t), ";"))
                    .take(6)
                    .any(|t| matches!(m.text(t), "}" | "]") && m.text(t + 1) == "=");
            let is_tuple_unpack = m.text(k + 1) == ","
                && (k + 2..end)
                    .take_while(|&t| !matches!(m.text(t), ";" | "{" | "}" | "(" | ")"))
                    .take(12)
                    .any(|t| m.text(t) == "=");
            if is_walrus_or_paren_write || is_annotated_assign || is_destr_assign || is_tuple_unpack
            {
                latest = None;
                k += 1;
                continue;
            }
        }
        if paren_depth == 0
            && k + 2 < end
            && m.ident(k) == Some(name)
            && m.text(k.wrapping_sub(1)) != "."
            && matches!(m.text(k + 1), "=" | "+=")
        {
            // Check whether this assignment is preceded on the same statement by an arrow `=>`
            // or unbraced control-flow header (`if (...) p = ...`, `else p = ...`).
            let stmt_lo = (start..k)
                .rev()
                .find(|&t| matches!(m.text(t), ";" | "{" | "}"))
                .map_or(start, |t| t + 1);
            let is_conditional_or_arrow = (stmt_lo..k).any(|t| {
                matches!(
                    m.text(t),
                    "=>" | "if" | "else" | "for" | "while" | "try" | "catch" | "case"
                )
            });
            if brace_depth > 0 || is_conditional_or_arrow {
                // Assignment inside a nested block (e.g. Python `if '|' in p: p = f'(?:{p})'`),
                // expression arrow `() => p = ...`, or unbraced `if`: cannot prove raw pipe-join
                // and invalidates any earlier outer pipe-join binding!
                latest = None;
                k += 1;
                continue;
            }
            let is_plain_assign = m.text(k + 1) == "=";
            let mut j = k + 2;
            let mut depth = 0i32;
            let mut stmt_end = end;
            while j < end {
                match m.text(j) {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => {
                        if depth == 0 {
                            stmt_end = j;
                            break;
                        }
                        depth -= 1;
                    }
                    ";" if depth == 0 => {
                        stmt_end = j;
                        break;
                    }
                    _ if depth == 0
                        && m.toks[j].line > m.toks[k].line
                        && matches!(
                            m.text(j),
                            "const" | "let" | "var" | "return" | "if" | "for" | "while" | "def"
                        ) =>
                    {
                        stmt_end = j;
                        break;
                    }
                    _ => {}
                }
                j += 1;
            }
            latest = if is_plain_assign {
                Some((k + 2, stmt_end))
            } else {
                None
            };
        }
        k += 1;
    }
    let Some((lo, hi)) = latest else {
        return false;
    };
    is_pipe_joined_expr(m, lo, hi)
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
    /// Element of a caller-supplied collection of strings: `(src_params, for_tok, loop_body_range)`.
    Element(Vec<&'a str>, usize, Range),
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
    let Some((i, close, loop_body)) = best_loop else {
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
    let source = flow(m, f.body, (of + 1, close - 1));
    // Reject composite/branching/concat/length/typeof expressions where a StrSeq param
    // may only be inspected (e.g. `[items.length]`, `"n" + items.length`, `typeof items`), and
    // reject any call except single-arg non-empty literal `.split("<sep>")` (never `s.split("")`,
    // `s.split(",", 0)`, regex `.split(/[^0-9]+/)`, `.filter`, `.map`, `.reduce`, `.match`, etc.).
    if source.iter().any(|&k| {
        matches!(
            m.text(k),
            "?" | "&&" | "||" | "??" | "[" | "+" | "length" | "typeof"
        )
    }) {
        return KeyOrigin::Unknown;
    }
    let has_non_literal_split_call = source.iter().any(|&k| {
        m.text(k) == "("
            && !(k >= 2
                && m.text(k - 1) == "split"
                && m.text(k - 2) == "."
                && m.toks
                    .get(k + 1)
                    .is_some_and(|t| t.kind == Kind::Str && !unescape(t).is_empty())
                && m.text(k + 2) == ")")
    });
    if has_non_literal_split_call {
        return KeyOrigin::Unknown;
    }
    let direct = close - 1 - (of + 1) == 1;
    let src_params: Vec<&'a str> = f
        .params
        .iter()
        .filter(|p| uses(m, &source, p.name))
        .map(|p| p.name)
        .collect();
    if src_params.is_empty() {
        return KeyOrigin::Unknown;
    }
    let has_split = uses_any(m, &source, &["split"]);
    let valid_origin = f.params.iter().any(|p| {
        uses(m, &source, p.name)
            && (p.class == Ty::StrSeq
                || (p.class == Ty::Str && has_split)
                || (p.class == Ty::Untyped && direct))
    });
    if valid_origin {
        KeyOrigin::Element(src_params, i, loop_body)
    } else {
        KeyOrigin::Unknown
    }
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
            Part::Arg { text, closed } => {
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
                let numeric =
                    *closed || param.is_some_and(|q| !matches!(q.class, Ty::Str | Ty::Untyped));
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
