//! The texts a JavaScript expression can evaluate to, as far as its source shows them.
//!
//! A candidate can spell a restricted name in pieces: `"con" + "structor"`, `["con", ..].join("")`,
//! `"rotcurtsnoc".split("").reverse().join("")`. [`Folder::texts`] puts such pieces together and
//! leaves a gap wherever a value is only known at run time.
use std::collections::BTreeMap;

use crate::symbolic::lex::{
    Kind, Lang, Piece, Tok, close_of, decode, lex_expression, pieces, unescape,
};

type Range = (usize, usize);

/// Steps of one evaluation. Every operand and every text put together costs one.
const MAX_STEPS: usize = 20_000;
/// Names, brackets and templates followed inside each other.
const MAX_DEPTH: usize = 24;
/// Length of a text that `repeat` may build, and elements that `split` may give.
const MAX_LENGTH: usize = 256;

/// Literal pieces with a gap (`None`) for each unknown part.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Text(Vec<Option<String>>);

impl Text {
    fn literal(text: impl Into<String>) -> Self {
        Self(vec![Some(text.into())])
    }

    fn unknown() -> Self {
        Self(vec![None])
    }

    pub fn constant(&self) -> Option<&str> {
        match &self.0[..] {
            [] => Some(""),
            [Some(text)] => Some(text),
            _ => None,
        }
    }

    fn then(mut self, next: &Self) -> Self {
        for piece in &next.0 {
            match (self.0.last_mut(), piece) {
                (Some(Some(last)), Some(text)) => last.push_str(text),
                (Some(None), None) => {}
                _ => self.0.push(piece.clone()),
            }
        }
        self
    }

    /// The text can be `name`. A gap alone could be anything, so at least two characters have to
    /// be written down.
    pub fn may_be(&self, name: &str) -> bool {
        if let Some(text) = self.constant() {
            return text == name;
        }
        let written: usize = self.0.iter().flatten().map(String::len).sum();
        if written < 2 {
            return false;
        }
        let mut rest = name;
        for (i, piece) in self.0.iter().enumerate() {
            let Some(text) = piece else {
                continue;
            };
            let at = if i == 0 {
                rest.starts_with(text.as_str()).then_some(0)
            } else if i + 1 == self.0.len() {
                rest.ends_with(text.as_str())
                    .then(|| rest.len() - text.len())
            } else {
                rest.find(text.as_str())
            };
            let Some(at) = at else {
                return false;
            };
            rest = &rest[at + text.len()..];
        }
        rest.is_empty() || self.0.last().is_some_and(Option::is_none)
    }
}

#[derive(Clone, Debug)]
enum Value {
    /// One of these texts.
    Texts(Vec<Text>),
    /// The elements of an array.
    List(Vec<Value>),
}

impl Value {
    fn unknown() -> Self {
        Self::Texts(vec![Text::unknown()])
    }

    fn literal(text: impl Into<String>) -> Self {
        Self::Texts(vec![Text::literal(text)])
    }

    /// The elements that spreading the value gives.
    fn elements(self) -> Vec<Self> {
        match self {
            Self::List(items) => items,
            Self::Texts(texts) => match single(&texts) {
                Some(text) => characters(text),
                None => vec![Self::unknown()],
            },
        }
    }
}

/// How a name gets a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Write {
    Set,
    Append,
    /// `name.push(..)`
    Push,
}

/// State of one evaluation.
#[derive(Default)]
struct Run<'n> {
    steps: usize,
    /// Names that are being evaluated. `i = i + 1` adds nothing that can be written down.
    active: Vec<&'n str>,
    known: BTreeMap<&'n str, Value>,
}

impl Run<'_> {
    fn exceeded(&self) -> bool {
        self.steps > MAX_STEPS
    }

    /// Every text of `a` followed by every text of `b`.
    fn product(&mut self, a: &[Text], b: &[Text]) -> Vec<Text> {
        self.steps = self.steps.saturating_add(a.len().saturating_mul(b.len()));
        if self.exceeded() {
            return vec![Text::unknown()];
        }
        a.iter()
            .flat_map(|x| b.iter().map(move |y| x.clone().then(y)))
            .collect()
    }

    fn joined(&mut self, items: Vec<Value>, separator: &[Text]) -> Vec<Text> {
        let mut out = vec![Text::literal("")];
        for (i, item) in items.into_iter().enumerate() {
            if i > 0 {
                out = self.product(&out, separator);
            }
            let next = self.texts(item);
            out = self.product(&out, &next);
        }
        out
    }

    /// An array turns into its elements with commas between them.
    fn texts(&mut self, value: Value) -> Vec<Text> {
        match value {
            Value::Texts(texts) => texts,
            Value::List(items) => self.joined(items, &[Text::literal(",")]),
        }
    }
}

fn operator_word(t: &Tok<'_>) -> bool {
    t.is_ident()
        && matches!(
            t.text,
            "return" | "typeof" | "new" | "await" | "in" | "of" | "instanceof" | "void" | "delete"
        )
}

/// A statement without a semicolon ends in front of `toks[k]`.
fn breaks_line(toks: &[Tok<'_>], k: usize) -> bool {
    let (Some(last), Some(next)) = (k.checked_sub(1).and_then(|p| toks.get(p)), toks.get(k)) else {
        return false;
    };
    let complete = match last.kind {
        Kind::Punct => matches!(last.text, ")" | "]" | "}" | "++" | "--"),
        _ => !operator_word(last),
    };
    let begins = match next.kind {
        Kind::Punct => matches!(next.text, "{" | "!" | "~" | "++" | "--" | "@"),
        Kind::Ident => !matches!(next.text, "in" | "instanceof"),
        Kind::Template => false,
        _ => true,
    };
    last.line < next.line && complete && begins
}

/// End of the expression that starts at `from`.
fn expression_end(toks: &[Tok<'_>], from: usize) -> usize {
    let mut k = from;
    while let Some(t) = toks.get(k) {
        if k > from && breaks_line(toks, k) {
            break;
        }
        if matches!(t.kind, Kind::Punct | Kind::Layout) {
            match t.text {
                "(" | "[" | "{" => {
                    k = close_of(toks, k).unwrap_or(toks.len());
                    continue;
                }
                ";" | "," | ")" | "]" | "}" => break,
                _ => {}
            }
        }
        k += 1;
    }
    k
}

/// Top-level pieces of `r` between tokens that are one of `separators`, each with the position of
/// the separator behind it.
fn split(toks: &[Tok<'_>], (lo, hi): Range, separators: &[&str]) -> Vec<(Range, usize)> {
    let mut out = Vec::new();
    let (mut from, mut k) = (lo, lo);
    while k < hi {
        let t = &toks[k];
        if t.kind == Kind::Punct && matches!(t.text, "(" | "[" | "{") {
            k = close_of(toks, k).unwrap_or(hi);
            continue;
        }
        if t.kind == Kind::Punct && separators.contains(&t.text) {
            out.push(((from, k), k));
            from = k + 1;
        }
        k += 1;
    }
    out.push(((from, hi), hi));
    out
}

/// Comma-separated ranges of `r` that hold something.
fn listed(toks: &[Tok<'_>], r: Range) -> impl Iterator<Item = Range> {
    let parts = split(toks, r, &[","]).into_iter();
    parts.map(|(r, _)| r).filter(|(lo, hi)| lo < hi)
}

pub(super) struct Folder<'t, 'a> {
    toks: &'t [Tok<'a>],
    /// Values written to variables and to properties, by the name alone.
    names: BTreeMap<&'a str, Vec<(Write, Range)>>,
}

impl<'t, 'a> Folder<'t, 'a> {
    pub fn new(toks: &'t [Tok<'a>]) -> Self {
        let mut names: BTreeMap<&'a str, Vec<(Write, Range)>> = BTreeMap::new();
        let is = |k: usize, text: &str| toks.get(k).is_some_and(|t| t.is(text));
        let mut open = Vec::new();
        for (i, t) in toks.iter().enumerate() {
            if t.kind == Kind::Punct {
                // W4-S4: Track JS/TS array and object destructuring bindings
                // (`const [a, b] = ["con", "structor"]`, `const { k: x } = { k: "con" }`)
                // so obfuscated dynamic member keys cannot evade Folder resolution.
                if matches!(t.text, "[" | "{")
                    && let Some(close) = close_of(toks, i)
                {
                    let mut eq = close;
                    if is(eq, ":") {
                        eq = (eq + 1..(eq + 16).min(toks.len()))
                            .find(|&k| matches!(toks[k].text, "=" | ";" | ")"))
                            .unwrap_or(eq);
                    }
                    if is(eq, "=") {
                        let rhs_start = eq + 1;
                        let rhs_end = expression_end(toks, rhs_start);
                        if t.text == "[" {
                            let lhs_elems: Vec<Range> =
                                listed(toks, (i + 1, close.saturating_sub(1))).collect();
                            let rhs_elems: Option<Vec<Range>> = if is(rhs_start, "[")
                                && let Some(rc) = close_of(toks, rhs_start)
                            {
                                Some(listed(toks, (rhs_start + 1, rc.saturating_sub(1))).collect())
                            } else {
                                None
                            };
                            for (pos, part) in lhs_elems.iter().enumerate() {
                                if let Some(ident) = (part.0..part.1)
                                    .find(|&k| toks[k].is_ident())
                                    .map(|k| toks[k].text)
                                {
                                    let val_range = rhs_elems
                                        .as_ref()
                                        .and_then(|v| v.get(pos).copied())
                                        .unwrap_or((rhs_start, rhs_end));
                                    names
                                        .entry(ident)
                                        .or_default()
                                        .push((Write::Set, val_range));
                                }
                            }
                        } else if t.text == "{" {
                            let mut rhs_props: BTreeMap<&'a str, Range> = BTreeMap::new();
                            if is(rhs_start, "{")
                                && let Some(rc) = close_of(toks, rhs_start)
                            {
                                for prop in listed(toks, (rhs_start + 1, rc.saturating_sub(1))) {
                                    if prop.0 < prop.1 && toks[prop.0].is_ident() {
                                        let key = toks[prop.0].text;
                                        let val_r = if prop.0 + 1 < prop.1 && is(prop.0 + 1, ":") {
                                            (prop.0 + 2, prop.1)
                                        } else {
                                            (prop.0, prop.0 + 1)
                                        };
                                        rhs_props.insert(key, val_r);
                                    }
                                }
                            }
                            for part in listed(toks, (i + 1, close.saturating_sub(1))) {
                                if part.0 >= part.1 || !toks[part.0].is_ident() {
                                    continue;
                                }
                                let key = toks[part.0].text;
                                let local = if part.0 + 2 < part.1
                                    && is(part.0 + 1, ":")
                                    && toks[part.0 + 2].is_ident()
                                {
                                    toks[part.0 + 2].text
                                } else {
                                    key
                                };
                                let val_range =
                                    rhs_props.get(key).copied().unwrap_or((rhs_start, rhs_end));
                                names
                                    .entry(local)
                                    .or_default()
                                    .push((Write::Set, val_range));
                            }
                        }
                    }
                }
                match t.text {
                    "(" | "[" | "{" => open.push(t.text),
                    ")" | "]" | "}" => _ = open.pop(),
                    _ => {}
                }
            }
            if !t.is_ident() {
                continue;
            }
            if is(i + 1, ".") && is(i + 2, "push") && is(i + 3, "(") {
                let end = close_of(toks, i + 3).unwrap_or(toks.len());
                let write = (Write::Push, (i + 4, end.saturating_sub(1)));
                names.entry(t.text).or_default().push(write);
                continue;
            }
            let starts_entry = i > 0 && (is(i - 1, "{") || is(i - 1, ","));
            let property = open.last() == Some(&"{") && starts_entry && is(i + 1, ":");
            let mut eq = i + 1;
            // `const k: string = ..`.
            if is(eq, ":") && !property {
                eq = (eq + 1..(eq + 12).min(toks.len()))
                    .find(|&k| matches!(toks[k].text, "=" | ";" | "," | ")"))
                    .unwrap_or(eq);
            }
            let write = match toks.get(eq) {
                Some(t) if property || t.is("=") || t.is("??=") || t.is("||=") => Write::Set,
                Some(t) if t.is("+=") => Write::Append,
                _ => continue,
            };
            let range = (eq + 1, expression_end(toks, eq + 1));
            names.entry(t.text).or_default().push((write, range));
        }
        Self { toks, names }
    }

    /// The texts of the expression `r`, and whether the steps were enough for all of them.
    pub fn texts(&self, r: Range) -> (Vec<Text>, bool) {
        let mut run = Run::default();
        let value = self.value(self.toks, r, MAX_DEPTH, &mut run);
        let texts = run.texts(value);
        (texts, !run.exceeded())
    }

    /// End of the sum that starts at `from`: operands with their calls, joined by `+`.
    pub fn sum_end(&self, from: usize) -> usize {
        let toks = self.toks;
        let mut k = from;
        while let Some(t) = toks.get(k) {
            let operand = match t.kind {
                Kind::Punct => match t.text {
                    "(" | "[" => close_of(toks, k),
                    _ => None,
                },
                Kind::Layout | Kind::Regex => None,
                _ => Some(k + 1),
            };
            let Some(mut end) = operand else {
                return k;
            };
            while let Some(t) = toks.get(end).filter(|t| t.kind == Kind::Punct) {
                end = match t.text {
                    "." | "?." => end + 2,
                    "(" | "[" => close_of(toks, end).unwrap_or(toks.len()),
                    _ => break,
                };
            }
            k = end;
            if !toks.get(k).is_some_and(|t| t.is("+")) {
                break;
            }
            k += 1;
        }
        k.min(toks.len())
    }

    fn value<'s>(&'s self, toks: &[Tok<'_>], r: Range, depth: usize, run: &mut Run<'s>) -> Value {
        let (mut lo, mut hi) = r;
        while lo < hi && toks[hi - 1].kind == Kind::Layout {
            hi -= 1;
        }
        while lo < hi && toks[lo].kind == Kind::Layout {
            lo += 1;
        }
        if lo >= hi || run.exceeded() {
            return Value::unknown();
        }
        let Some(depth) = depth.checked_sub(1) else {
            run.steps = usize::MAX;
            return Value::unknown();
        };
        // `(a, b)` is `b`, and `k = a` is `a`.
        for separators in [&[","][..], &["=", "??=", "||=", "&&="]] {
            if let [.., ((from, to), _)] = split(toks, (lo, hi), separators)[..]
                && from > lo
            {
                return self.value(toks, (from, to), depth, run);
            }
        }
        // Any branch of a conditional may be taken.
        let branches = split(toks, (lo, hi), &["?", ":", "||", "&&", "??"]);
        if branches.len() > 1 {
            let skip = usize::from(toks[branches[0].1].is("?"));
            let mut texts: Vec<Text> = Vec::new();
            for (r, _) in branches.into_iter().skip(skip) {
                let branch = self.value(toks, r, depth, run);
                texts.extend(run.texts(branch));
            }
            return Value::Texts(texts);
        }
        let operands = split(toks, (lo, hi), &["+"]);
        if let [_] = operands[..] {
            return self.operand(toks, (lo, hi), depth, run);
        }
        let mut out = vec![Text::literal("")];
        // `+x` has nothing in front of its sign.
        for (r, _) in operands.into_iter().filter(|((lo, hi), _)| lo < hi) {
            let next = self.operand(toks, r, depth, run);
            let next = run.texts(next);
            out = run.product(&out, &next);
        }
        Value::Texts(out)
    }

    fn template<'s>(&'s self, tok: &Tok<'_>, depth: usize, run: &mut Run<'s>) -> Value {
        let mut out = vec![Text::literal("")];
        for piece in pieces(tok, Lang::Web) {
            let next = match piece {
                Piece::Text(text) => vec![Text::literal(decode(text, tok.raw))],
                Piece::Code(code, _) => {
                    let toks = lex_expression(code, Lang::Web);
                    let value = self.value(&toks, (0, toks.len()), depth, run);
                    run.texts(value)
                }
            };
            out = run.product(&out, &next);
        }
        Value::Texts(out)
    }

    /// What any of the writes to `name` gives it.
    fn named<'s>(&'s self, name: &str, depth: usize, run: &mut Run<'s>) -> Value {
        let Some((&name, writes)) = self.names.get_key_value(name) else {
            return Value::unknown();
        };
        if let Some(value) = run.known.get(name) {
            return value.clone();
        }
        if run.active.contains(&name) {
            return Value::unknown();
        }
        run.active.push(name);
        let mut texts: Vec<Text> = Vec::new();
        // The text after all appends so far, in the order of the source.
        let mut whole: Vec<Text> = Vec::new();
        let mut list: Option<Vec<Value>> = None;
        for &(write, r) in writes {
            match write {
                Write::Set => match self.value(self.toks, r, depth, run) {
                    Value::List(items) => list = Some(items),
                    Value::Texts(found) => {
                        texts.extend(found.iter().cloned());
                        whole = found;
                    }
                },
                Write::Append => {
                    let next = self.value(self.toks, r, depth, run);
                    let next = run.texts(next);
                    // The statement may also run again, or not at all.
                    let gap = [Text::unknown()];
                    // A counter never becomes a name.
                    if single(&next).is_some_and(|t| t.parse::<f64>().is_ok()) {
                        whole = run.product(&whole, &gap);
                    } else {
                        texts.extend(run.product(&whole, &gap));
                        whole = run.product(&whole, &next);
                    }
                    texts.extend(whole.iter().cloned());
                }
                Write::Push => {
                    let items = listed(self.toks, r);
                    let items = items.map(|r| self.value(self.toks, r, depth, run));
                    list.get_or_insert_default().extend(items);
                }
            }
        }
        run.active.pop();
        let value = match list {
            Some(items) if texts.iter().all(|t| *t == Text::unknown()) => Value::List(items),
            _ if texts.is_empty() => Value::unknown(),
            _ => Value::Texts(texts),
        };
        run.known.insert(name, value.clone());
        value
    }

    /// One operand with its calls, members and indices.
    fn operand<'s>(
        &'s self,
        toks: &[Tok<'_>],
        (mut lo, hi): Range,
        depth: usize,
        run: &mut Run<'s>,
    ) -> Value {
        run.steps = run.steps.saturating_add(1);
        let is = |k: usize, text: &str| k < hi && toks[k].is(text);
        // `<string>x`
        if is(lo, "<") {
            lo = (lo..hi).find(|&k| is(k, ">")).map_or(lo, |k| k + 1);
        }
        if lo >= hi {
            return Value::unknown();
        }
        let t = &toks[lo];
        let mut i = lo + 1;
        let mut value = match t.kind {
            Kind::Str => Value::literal(unescape(t)),
            Kind::Num => Value::literal(t.text),
            // `-1` counts from the end.
            Kind::Punct if t.text == "-" && i < hi && toks[i].kind == Kind::Num => {
                i += 1;
                Value::literal(format!("-{}", toks[lo + 1].text))
            }
            Kind::Template => self.template(t, depth, run),
            Kind::Ident if t.text == "String" && is(i, "(") => {
                i = close_of(toks, i).unwrap_or(hi);
                self.value(toks, (lo + 2, i - 1), depth, run)
            }
            // `String.raw` keeps its escapes.
            Kind::Ident
                if t.text == "String"
                    && is(i, ".")
                    && is(i + 1, "raw")
                    && i + 2 < hi
                    && toks[i + 2].kind == Kind::Template =>
            {
                let mut raw = toks[i + 2];
                raw.raw = true;
                i += 3;
                self.template(&raw, depth, run)
            }
            Kind::Ident => self.named(t.text, depth, run),
            Kind::Punct if t.text == "(" => {
                i = close_of(toks, lo).unwrap_or(hi);
                self.value(toks, (lo + 1, i - 1), depth, run)
            }
            Kind::Punct if t.text == "[" => {
                i = close_of(toks, lo).unwrap_or(hi);
                let mut items = Vec::new();
                for (from, to) in listed(toks, (lo + 1, i - 1)) {
                    // `[...a]` and `[..."ab"]` hold the elements of another list.
                    if toks[from].is("...") {
                        items.extend(self.value(toks, (from + 1, to), depth, run).elements());
                    } else {
                        items.push(self.value(toks, (from, to), depth, run));
                    }
                }
                Value::List(items)
            }
            _ => return Value::unknown(),
        };
        while i < hi {
            // `x as string` and `x!` only speak to the type checker.
            if toks[i].is_ident() && matches!(toks[i].text, "as" | "satisfies") {
                break;
            }
            if is(i, "!") {
                i += 1;
                continue;
            }
            let member = is(i, ".") || is(i, "?.");
            let bracket = i + usize::from(is(i, "?."));
            if is(bracket, "[") {
                let end = close_of(toks, bracket).unwrap_or(hi);
                let index = self.value(toks, (bracket + 1, end - 1), depth, run);
                value = at(value, index);
                i = end;
            } else if member && is(i + 2, "(") {
                let end = close_of(toks, i + 2).unwrap_or(hi);
                let args: Vec<Value> = listed(toks, (i + 3, end - 1))
                    .map(|r| self.value(toks, r, depth, run))
                    .collect();
                value = method(value, toks[i + 1].text, args, run);
                i = end;
            } else if member && i + 1 < hi {
                value = self.named(toks[i + 1].text, depth, run);
                i += 2;
            } else {
                return Value::unknown();
            }
        }
        value
    }
}

fn characters(text: &str) -> Vec<Value> {
    let chars = text.chars().take(MAX_LENGTH);
    chars.map(Value::literal).collect()
}

fn single(texts: &[Text]) -> Option<&str> {
    match texts {
        [text] => text.constant(),
        _ => None,
    }
}

fn constant(value: Option<&Value>) -> Option<&str> {
    match value? {
        Value::Texts(texts) => single(texts),
        Value::List(_) => None,
    }
}

fn number(value: &Value) -> Option<i64> {
    let text = constant(Some(value))?.replace('_', "");
    let (sign, digits) = match text.strip_prefix('-') {
        Some(digits) => (-1, digits),
        None => (1, text.as_str()),
    };
    let radix = [("0x", 16), ("0o", 8), ("0b", 2)];
    let (digits, radix) = radix
        .iter()
        .find_map(|(prefix, radix)| Some((digits.strip_prefix(prefix)?, *radix)))
        .unwrap_or((digits, 10));
    i64::from_str_radix(digits, radix).ok().map(|n| sign * n)
}

/// `value[index]`
fn at(value: Value, index: Value) -> Value {
    if let Some(n) = number(&index) {
        let items = value.elements().into_iter();
        return usize::try_from(n)
            .ok()
            .and_then(|n| items.into_iter().nth(n))
            .unwrap_or_else(Value::unknown);
    }
    match value {
        // Any of the elements.
        Value::List(items) => Value::Texts(
            items
                .into_iter()
                .flat_map(|item| match item {
                    Value::Texts(texts) => texts,
                    Value::List(_) => vec![Text::unknown()],
                })
                .collect(),
        ),
        Value::Texts(_) => Value::unknown(),
    }
}

/// The argument `k` as a position in `len` elements. A missing argument takes the default. One
/// that cannot be read gives nothing.
fn position(args: &[Value], k: usize, len: usize, default: usize) -> Option<usize> {
    let Some(arg) = args.get(k) else {
        return Some(default);
    };
    let n = number(arg)?;
    let from_end = i64::try_from(len).ok()?.checked_add(n)?;
    let n = if n < 0 { from_end.max(0) } else { n };
    usize::try_from(n).ok().map(|n| n.min(len))
}

fn method(value: Value, name: &str, args: Vec<Value>, run: &mut Run<'_>) -> Value {
    match value {
        Value::List(items) => list_method(items, name, args, run),
        Value::Texts(texts) => match name {
            "concat" => {
                let parts = std::iter::once(Value::Texts(texts)).chain(args).collect();
                Value::Texts(run.joined(parts, &[Text::literal("")]))
            }
            "split" => match (single(&texts), constant(args.first())) {
                (Some(text), Some("")) => Value::List(characters(text)),
                (Some(text), Some(separator)) => {
                    let parts = text.split(separator).take(MAX_LENGTH);
                    Value::List(parts.map(Value::literal).collect())
                }
                _ => Value::unknown(),
            },
            _ => {
                let change = |text: &Text| {
                    let changed = text.constant().and_then(|t| text_method(t, name, &args));
                    changed.map_or_else(Text::unknown, Text::literal)
                };
                Value::Texts(texts.iter().map(change).collect())
            }
        },
    }
}

fn list_method(mut items: Vec<Value>, name: &str, args: Vec<Value>, run: &mut Run<'_>) -> Value {
    match name {
        "join" => {
            let separator = match args.into_iter().next() {
                Some(separator) => run.texts(separator),
                None => vec![Text::literal(",")],
            };
            Value::Texts(run.joined(items, &separator))
        }
        "toString" => Value::Texts(run.joined(items, &[Text::literal(",")])),
        // Most reductions of texts put them together.
        "reduce" => Value::Texts(run.joined(items, &[Text::literal("")])),
        "reverse" | "toReversed" => {
            items.reverse();
            Value::List(items)
        }
        "sort" | "toSorted" if args.is_empty() => {
            items.sort_by(|a, b| constant(Some(a)).cmp(&constant(Some(b))));
            Value::List(items)
        }
        "flat" => Value::List(
            items
                .into_iter()
                .flat_map(|item| match item {
                    Value::List(inner) => inner,
                    texts => vec![texts],
                })
                .collect(),
        ),
        "concat" => {
            for arg in args {
                match arg {
                    Value::List(more) => items.extend(more),
                    texts => items.push(texts),
                }
            }
            Value::List(items)
        }
        "slice" => {
            let len = items.len();
            let range = position(&args, 0, len, 0).zip(position(&args, 1, len, len));
            range.map_or_else(Value::unknown, |(from, to)| {
                Value::List(items.get(from..to).unwrap_or_default().to_vec())
            })
        }
        "at" => match position(&args, 0, items.len(), 0) {
            Some(n) => items.into_iter().nth(n).unwrap_or_else(Value::unknown),
            None => Value::unknown(),
        },
        // The elements may change, but not their number.
        "map" => Value::List(items.iter().map(|_| Value::unknown()).collect()),
        "filter" | "sort" | "toSorted" => Value::List(items),
        _ => Value::unknown(),
    }
}

/// What a method of a text returns, when it only depends on texts that are written down.
fn text_method(text: &str, name: &str, args: &[Value]) -> Option<String> {
    let chars: Vec<char> = text.chars().collect();
    let len = chars.len();
    let part = |from: usize, to: usize| -> String {
        let part = chars.get(from..to.min(len)).unwrap_or_default();
        part.iter().collect()
    };
    Some(match name {
        "toString" | "valueOf" | "normalize" => text.to_string(),
        "toLowerCase" | "toLocaleLowerCase" => text.to_lowercase(),
        "toUpperCase" | "toLocaleUpperCase" => text.to_uppercase(),
        "trim" => text.trim().to_string(),
        "trimStart" => text.trim_start().to_string(),
        "trimEnd" => text.trim_end().to_string(),
        "slice" => part(position(args, 0, len, 0)?, position(args, 1, len, len)?),
        // Negative positions count as zero, and the smaller one comes first.
        "substring" => {
            let clamped = |k: usize, default: usize| match args.get(k) {
                Some(arg) => usize::try_from(number(arg)?.max(0))
                    .ok()
                    .map(|n| n.min(len)),
                None => Some(default),
            };
            let (a, b) = (clamped(0, 0)?, clamped(1, len)?);
            part(a.min(b), a.max(b))
        }
        "substr" => {
            let from = position(args, 0, len, 0)?;
            let count = match args.get(1) {
                Some(arg) => usize::try_from(number(arg)?.max(0)).ok()?,
                None => len,
            };
            part(from, from.saturating_add(count))
        }
        "at" => {
            let n = position(args, 0, len, 0)?;
            part(n, n + 1)
        }
        "charAt" => {
            let n = args.first().map_or(Some(0), number)?;
            usize::try_from(n).map_or_else(|_| String::new(), |n| part(n, n.saturating_add(1)))
        }
        "replace" => text.replacen(constant(args.first())?, constant(args.get(1))?, 1),
        "replaceAll" => text.replace(constant(args.first())?, constant(args.get(1))?),
        "repeat" => {
            let n = usize::try_from(number(args.first()?)?).ok()?;
            if n.saturating_mul(text.len()) > MAX_LENGTH {
                return None;
            }
            text.repeat(n)
        }
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbolic::lex::lex;

    fn evaluated(src: &str) -> (Vec<Text>, bool) {
        let toks = lex(src, Lang::Web);
        let at = toks.iter().rposition(|t| t.is("use")).unwrap();
        let end = close_of(&toks, at + 1).unwrap();
        Folder::new(&toks).texts((at + 2, end - 1))
    }

    /// The texts of the argument of `use(..)`, with `*` for a gap.
    fn texts(src: &str) -> Vec<String> {
        let (texts, complete) = evaluated(src);
        assert!(complete, "{src}");
        let show = |t: &Text| {
            let pieces = t.0.iter().map(|p| p.as_deref().unwrap_or("*"));
            pieces.collect::<String>()
        };
        texts.iter().map(show).collect()
    }

    #[test]
    fn strings_are_put_together() {
        for (src, want) in [
            (r#"use("a" + "b" + 1)"#, "ab1"),
            (r#"use(("a" + `b${"c"}`).concat("d", "e"))"#, "abcde"),
            (r#"use(["a", "b", "c"].join(""))"#, "abc"),
            (r#"use(["a", "b"].join())"#, "a,b"),
            (r#"use(["a"].concat(["b"], "c").join("-"))"#, "a-b-c"),
            (r#"use(["a", ["b", "c"]].flat().join(""))"#, "abc"),
            (r#"use([["a", "b"], ["c"]][0][1])"#, "b"),
            (r#"use(["b", "a"].sort().join(""))"#, "ab"),
            (r#"use("cba".split("").reverse().join(""))"#, "abc"),
            (r#"use([..."cba"].reverse().join(""))"#, "abc"),
            (r#"use("xabcx".slice(1, -1).toUpperCase())"#, "ABC"),
            (r#"use("xabc".slice(0x1))"#, "abc"),
            (r#"use("abcx".substring(3, -1))"#, "abc"),
            (r#"use("xabcx".substr(1, 3))"#, "abc"),
            (r#"use("abc".slice(x))"#, "*"),
            (r#"use("a-b-c".split("-").join(""))"#, "abc"),
            (r#"use("aXb".replace("X", ""))"#, "ab"),
            (r#"use("abc"[1] + "abc".charAt(0) + "abc".at(-1))"#, "bac"),
            (r#"const a = "x"; const b: string = a + "y"; use(b)"#, "xy"),
            (
                r#"const a = ["x"]; a.push("y", "z"); use(a.join(""))"#,
                "xyz",
            ),
            (r#"const o = { a: "x", b: "y" }; use(o.a + o.b)"#, "xy"),
            (r#"o.a = "x"; use(o.a + "y")"#, "xy"),
            ("const a = \"x\"\nconst b = a + \"y\"\nuse(b)", "xy"),
            ("const a = \"x\"\n  + \"y\"\nuse(a)", "xy"),
            (r#"use(("a" as string) + <any>"b"! + ("c" as any))"#, "abc"),
            (r#"use((0, "a"))"#, "a"),
            (r#"use(k = "a")"#, "a"),
            (r#"use("a" + x + "b")"#, "a*b"),
            (r#"use(`a${x}b`)"#, "a*b"),
            (r#"use(x)"#, "*"),
            (r#"use(x.join(""))"#, "*"),
            (r#"use(String("a") + String.raw`\b`)"#, r"a\b"),
            ("a = b; b = a; use(a)", "*"),
        ] {
            assert_eq!(texts(src), [want], "{src}");
        }
        assert_eq!(texts(r#"use(x ? "a" : "b")"#), ["a", "b"]);
        assert_eq!(texts(r#"const a = ["x", "y"]; use(a[i])"#), ["x", "y"]);
        let appended = r#"let a = "x"; a += "y"; a += "z"; use(a)"#;
        assert!(texts(appended).contains(&"xyz".to_string()));
        assert_eq!(texts("let i = 0; i = i + 1; use(i)"), ["0", "*1"]);
    }

    #[test]
    fn a_gap_matches_only_between_its_neighbours() {
        let text =
            |pieces: &[Option<&str>]| Text(pieces.iter().map(|p| p.map(str::to_string)).collect());
        for (pieces, want) in [
            (&[Some("constructor")][..], true),
            (&[Some("con"), None], true),
            (&[None, Some("or")], true),
            (&[Some("co"), None, Some("uct"), None], true),
            (&[Some("c"), None], false),
            (&[None], false),
            (&[Some("user:"), None], false),
            (&[Some("on"), None], false),
            (&[None, Some("construct")], false),
            (&[Some("constructor"), None, Some("r")], false),
        ] {
            assert_eq!(text(pieces).may_be("constructor"), want, "{pieces:?}");
        }
    }

    #[test]
    fn large_expressions_end_within_the_steps() {
        let wide = (0..300).map(|n| format!("\"k{n}\",")).collect::<String>();
        for src in [
            format!("use({}1{})", "(".repeat(5000), ")".repeat(5000)),
            format!("use({}\"a\")", "\"a\" + ".repeat(20_000)),
            format!("use({}x{})", "`${".repeat(2000), "}`".repeat(2000)),
            format!("const a = [{wide}]; use(a[i] + a[j] + a[k])"),
        ] {
            assert!(!evaluated(&src).1, "{}", &src[..40]);
        }
        // A long table alone is no reason to give up.
        assert_eq!(texts(&format!("const a = [{wide}]; use(a[i])")).len(), 300);
        // Names are evaluated once, however often they are used.
        let chain: String = (1..20)
            .map(|n| format!("const a{n} = x ? a{} : a{0};", n - 1))
            .collect();
        assert!(evaluated(&format!("const a0 = y; {chain} use(a1)")).1);
    }
}
