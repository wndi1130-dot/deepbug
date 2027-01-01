//! Bounded strongest-postcondition traces over the same token model as replay.
//! Each definition uses a fresh SSA name. Joins are disjunctions of exit paths.
//! Calls stay uninterpreted and loops, mutation of aliases, and exhausted path
//! budgets are explicit unknowns. A trace is a specification, not a proof.
use super::lex::{Kind, Lang, close_of, lex};
use super::module::{Func, Module, Ty, join};
use super::replay::if_chain;
use crate::slicer::SourceFile;
use std::collections::BTreeMap;

#[derive(Default, Clone)]
struct State {
    versions: BTreeMap<String, usize>,
    conditions: Vec<String>,
}

impl State {
    fn expr(&self, m: &Module<'_>, lo: usize, hi: usize) -> String {
        let mut text = String::new();
        let mut prev_word = false;
        for k in lo..hi {
            let t = &m.toks[k];
            let word = matches!(t.kind, Kind::Ident | Kind::Num);
            if word && prev_word {
                text.push(' ');
            }
            if t.kind == Kind::Ident
                && m.text(k.wrapping_sub(1)) != "."
                && let Some(n) = self.versions.get(t.text)
            {
                text.push_str(&format!("{}_{n}", t.text));
            } else {
                text.push_str(&join(&m.toks, k, k + 1));
            }
            prev_word = word;
        }
        text
    }

    fn post(&self) -> String {
        if self.conditions.is_empty() {
            "P".into()
        } else {
            format!("P ∧ {}", self.conditions.join(" ∧ "))
        }
    }
}

struct Trace {
    steps: Vec<String>,
    exits: Vec<String>,
    budget: usize,
    partial: bool,
}
impl Trace {
    fn block(
        &mut self,
        m: &Module<'_>,
        mut i: usize,
        end: usize,
        mut state: State,
        depth: usize,
        tail: bool,
    ) {
        if depth > 8 || end > m.toks.len() {
            self.partial = true;
            return;
        }
        while i < end {
            if self.budget == 0 {
                self.partial = true;
                return;
            }
            self.budget -= 1;
            if m.text(i) == ";" {
                i += 1;
                continue;
            }
            if m.text(i) == "if" {
                let Some(chain) = if_chain(m, i).filter(|c| c.end <= end && c.end > i) else {
                    self.partial = true;
                    return;
                };
                let mut exhaustive = false;
                for (cond, (a, b)) in chain.branches {
                    let mut on = state.clone();
                    if let Some((x, y)) = cond {
                        let test = state.expr(m, x, y);
                        on.conditions.push(format!("({test})"));
                        state.conditions.push(format!("¬({test})"));
                    } else {
                        exhaustive = true;
                    }
                    if !matches!(m.text(a), "return" | "raise" | "throw" | "panic")
                        && chain.end < end
                    {
                        // General phi-nodes require an effect model for the block.
                        self.partial = true;
                        return;
                    }
                    self.block(m, a, b, on, depth + 1, chain.end == end);
                }
                if exhaustive {
                    return;
                }
                i = chain.end;
                continue;
            }
            if matches!(
                m.text(i),
                "while" | "for" | "loop" | "match" | "switch" | "try" | "defer" | "with"
            ) {
                self.partial = true;
                return;
            }
            let mut j = i;
            while j < end && m.text(j) != ";" {
                if matches!(m.text(j), "(" | "[" | "{") {
                    let Some(k) = close_of(&m.toks, j).filter(|k| *k > j && *k <= end) else {
                        self.partial = true;
                        return;
                    };
                    j = k;
                } else {
                    j += 1;
                }
            }
            if j - i > 96 {
                self.partial = true;
                return;
            }
            let loc = m.toks[i].line + 1;
            if matches!(m.text(i), "raise" | "throw" | "panic") {
                self.steps
                    .push(format!("L{loc} {} ⇒ exceptional exit", state.post()));
                return;
            }
            if m.text(i) == "return" {
                let expr = state.expr(m, i + 1, j);
                let exit = format!("({} ∧ result = ({}))", state.post(), expr);
                self.steps
                    .push(format!("L{loc} SP{} = {exit}", self.steps.len() + 1));
                self.exits.push(exit);
                return;
            }
            let top_eq = {
                let mut k = i;
                let mut found = None;
                while k < j {
                    if matches!(m.text(k), "=" | ":=") {
                        found = Some(k);
                        break;
                    }
                    k = match m.text(k) {
                        "(" | "[" | "{" => close_of(&m.toks, k).unwrap_or(j).min(j),
                        _ => k + 1,
                    };
                }
                found
            };
            if let Some(eq) = top_eq {
                let mut lhs = i;
                while lhs < eq && matches!(m.text(lhs), "const" | "var" | "let" | "mut") {
                    lhs += 1;
                }
                let Some(name) = m
                    .ident(lhs)
                    .filter(|_| lhs < eq && (lhs + 1 == eq || m.text(lhs + 1) == ":"))
                else {
                    self.partial = true;
                    return;
                };
                let value = state.expr(m, eq + 1, j);
                let n = state.versions.entry(name.to_owned()).or_default();
                *n += 1;
                state.conditions.push(format!("{name}_{n} = ({value})"));
                self.steps.push(format!(
                    "L{loc} SP{} = {}",
                    self.steps.len() + 1,
                    state.post()
                ));
            } else if tail && j == end && matches!(m.lang, Lang::Rust | Lang::Web) {
                let expr = state.expr(m, i, j);
                let exit = format!("({} ∧ result = ({}))", state.post(), expr);
                self.steps
                    .push(format!("L{loc} SP{} = {exit}", self.steps.len() + 1));
                self.exits.push(exit);
                return;
            } else {
                self.partial = true;
                return;
            }
            i = j + 1;
        }
        if tail {
            self.exits
                .push(format!("({} ∧ result = unit)", state.post()));
        }
    }
}

fn contract(m: &Module<'_>, f: &Func<'_>) -> String {
    let mut pre = Vec::new();
    let mut edges = Vec::new();
    let mut state = State::default();
    for p in f.params.iter().filter(|p| !p.name.is_empty()) {
        let x = p.name;
        let (domain, edge) = match p.class {
            Ty::Uint => ("ℕ", "{0,1,MAX}"),
            Ty::Int => ("ℤ", "{MIN,-1,0,1,MAX}"),
            Ty::Float => ("IEEE754", "{NaN,-0.0,+0.0,-∞,+∞}"),
            Ty::Bool => ("Bool", "{false,true}"),
            Ty::Str => ("String", r#"{ε,"é","한","a:b","/app-sibling"}"#),
            Ty::Map => ("Map", "{nil,∅,alias}"),
            Ty::Seq | Ty::StrSeq | Ty::FloatSeq => ("Seq", "{[],[x],alias}"),
            Ty::Untyped | Ty::Other => (
                if p.ty.is_empty() {
                    "Value"
                } else {
                    p.ty.as_str()
                },
                "∂domain",
            ),
        };
        state.versions.insert(x.to_owned(), 0);
        pre.push(format!("{x}_0 ∈ {domain}"));
        if let Some(max) = super::arithmetic::max_value(&p.ty) {
            pre.push(format!("0 ≤ {x}_0 ≤ {max}"));
            edges.push(format!("{x} ∈ {{0,1,{max}}}"));
        } else if let Some(bits) = p.ty.strip_prefix('i').and_then(|s| s.parse::<u32>().ok())
            && matches!(bits, 8 | 16 | 32 | 64)
        {
            let min = -(1i128 << (bits - 1));
            let max = -min - 1;
            pre.push(format!("{min} ≤ {x}_0 ≤ {max}"));
            edges.push(format!("{x} ∈ {{{min},-1,0,1,{max}}}"));
        } else {
            edges.push(format!("{x} ∈ {edge}"));
        }
    }
    let mut goals = Vec::new();
    let (lo, hi) = f.body;
    for i in lo..hi {
        let left = m.text(i.wrapping_sub(1));
        let right = m.text(i + 1);
        let goal = match m.text(i) {
            "/" | "%" | "//" if i + 1 < hi => {
                let end = super::concat::chain_end(m, i + 1).min(hi);
                format!("{} ≠ 0", join(&m.toks, i + 1, end))
            }
            "-" if i > lo
                && f.params
                    .iter()
                    .any(|p| p.class == Ty::Uint && p.name == left) =>
            {
                format!("{left} ≥ {right}")
            }
            "[" if m.lang == Lang::Rust && m.text(i + 1) == ".." && m.ident(i + 2).is_some() => {
                format!(
                    "0 ≤ {0} ≤ bytes({left}) ∧ boundary({left},{0})",
                    m.text(i + 2)
                )
            }
            "partial_cmp" => "∀a,b,c. a≈b ∧ b≈c ⇒ a≈c".into(),
            "startsWith" | "startswith" | "starts_with" | "HasPrefix" => {
                "prefix(base,path) ⇒ segmentPrefix(base,path)".into()
            }
            _ => continue,
        };
        goals.push(format!("L{} reachable ⇒ {goal}", m.toks[i].line + 1));
        if goals.len() >= 8 {
            break;
        }
    }
    let mut trace = Trace {
        steps: Vec::new(),
        exits: Vec::new(),
        budget: 24,
        partial: false,
    };
    trace.block(m, lo, hi, state, 0, true);
    if trace.partial {
        trace.exits.push("UNKNOWN(effect or path bound)".into());
    }
    if trace.exits.is_empty() {
        trace.exits.push("False".into());
    }
    if pre.is_empty() {
        pre.push("True".into());
    }
    format!(
        "{{P: {}}} {} {{Q: {}}}\nSP0 = P\n{}\n{}\n∂P = {}\n",
        pre.join(" ∧ "),
        f.name,
        trace.exits.join(" ∨ "),
        trace.steps.join("\n"),
        goals.join("\n"),
        edges.join(", ")
    )
}

pub fn math_lift(file: &SourceFile, first: usize, last: usize) -> String {
    let text = file.lines.join("\n");
    let Some(m) = Module::build(file, &text) else {
        return String::new();
    };
    let matching: Vec<&Func<'_>> = m
        .funcs
        .iter()
        .filter(|f| f.line < last && f.end_line + 1 >= first)
        .take(12)
        .collect();
    if matching.is_empty() {
        return String::new();
    }
    let mut out = String::from(
        "Hoare {P} C {Q} · strongest postcondition (bounded SSA, calls uninterpreted)\n",
    );
    for f in matching {
        let trace = contract(&m, f);
        if trace.len() + out.len() > 12000 {
            out.push_str("UNKNOWN(trace size bound)\n");
            break;
        }
        out.push_str(&trace);
    }
    out
}

/// Lexical shape for deduplication. Renaming local identifiers or reformatting
/// a reply cannot manufacture additional votes in the distinguishing oracle.
pub(crate) fn shape(lang: &str, source: &str) -> String {
    let Some(lang) = Lang::from_tag(lang) else {
        return source.to_owned();
    };
    let mut names = BTreeMap::new();
    let mut out = String::new();
    let tokens = lex(source, lang);
    for (i, t) in tokens.iter().enumerate() {
        let name = t.text;
        if t.kind == Kind::Ident
            && !matches!(
                name,
                "if" | "else"
                    | "elif"
                    | "return"
                    | "for"
                    | "while"
                    | "loop"
                    | "match"
                    | "let"
                    | "mut"
                    | "const"
                    | "var"
                    | "break"
                    | "continue"
                    | "fn"
                    | "def"
                    | "func"
                    | "function"
                    | "in"
                    | "as"
                    | "is"
                    | "and"
                    | "or"
                    | "not"
                    | "true"
                    | "false"
                    | "True"
                    | "False"
                    | "None"
                    | "Some"
                    | "Ok"
                    | "Err"
                    | "null"
                    | "undefined"
                    | "nil"
                    | "NaN"
                    | "Infinity"
                    | "typeof"
                    | "instanceof"
                    | "void"
                    | "delete"
                    | "new"
                    | "throw"
                    | "try"
                    | "catch"
                    | "except"
                    | "finally"
                    | "raise"
                    | "with"
                    | "yield"
                    | "lambda"
                    | "pass"
                    | "del"
                    | "class"
                    | "async"
                    | "await"
                    | "switch"
                    | "case"
                    | "default"
                    | "struct"
                    | "enum"
                    | "trait"
                    | "impl"
                    | "where"
                    | "interface"
                    | "defer"
                    | "go"
                    | "select"
                    | "chan"
                    | "map"
                    | "range"
                    | "pub"
                    | "use"
                    | "mod"
                    | "type"
                    | "static"
                    | "ref"
                    | "move"
                    | "Self"
                    | "self"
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
                    | "bool"
                    | "char"
                    | "str"
                    | "String"
                    | "Vec"
                    | "Option"
                    | "Result"
                    | "int"
                    | "float"
                    | "bytes"
                    | "list"
                    | "dict"
                    | "set"
                    | "tuple"
                    | "number"
                    | "string"
                    | "boolean"
                    | "bigint"
                    | "unknown"
                    | "any"
                    | "never"
            )
            && !tokens.get(i + 1).is_some_and(|t| t.is("("))
            && !i
                .checked_sub(1)
                .is_some_and(|i| tokens[i].is(".") || tokens[i].is("::"))
        {
            let n = names.len();
            out.push_str(&format!("v{} ", names.entry(name).or_insert(n)));
        } else {
            out.push_str(&format!("{:?}{}:{name} ", t.kind, name.len()));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn trace_tracks_renaming_and_early_exit() {
        let f=SourceFile{lang:"rust",rel_path:"calc.rs".into(),lines:vec!["pub fn ratio(x: usize, d: usize) -> usize { if d == 0 { return 0; } let mut y = x; y = y / d; y }".into()]};
        let text = math_lift(&f, 1, 1);
        for s in [
            "d_0 ∈ ℕ",
            "¬(d_0==0)",
            "result = (0)",
            "y_1 = (x_0)",
            "y_2 = (y_1/d_0)",
            "d ≠ 0",
            "result = (y_2)",
        ] {
            assert!(text.contains(s), "missing {s}: {text}");
        }
    }
    #[test]
    fn loops_are_not_certified_and_renamings_are_not_votes() {
        let f = SourceFile {
            lang: "rust",
            rel_path: "loop.rs".into(),
            lines: vec!["fn solve(x:u64) { while x > 1 {} }".into()],
        };
        assert!(math_lift(&f, 1, 1).contains("UNKNOWN"));
        assert_eq!(
            shape("rust", "let a=2; a+1"),
            shape("rust", "let b = 2; b + 1 // same")
        );
        assert_ne!(shape("rust", "x+x"), shape("rust", "x*x"));
    }
}
