//! Functions, parameters, declared types and call sites on top of [`crate::symbolic::lex`].

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::slicer::SourceFile;
use crate::symbolic::lex::{Kind, Lang, Tok, close_of, lex};
use crate::symbolic::replay::collect_names;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    Uint,
    Int,
    Float,
    Bool,
    Str,
    StrSeq,
    FloatSeq,
    Seq,
    Map,
    /// Declared, but not a domain the engine can build a witness for.
    Other,
    /// No annotation at all.
    Untyped,
}

#[derive(Clone, Debug)]
pub struct Param<'a> {
    /// Empty for destructuring patterns; the slot still counts for argument positions.
    pub name: &'a str,
    pub ty: String,
    pub class: Ty,
    pub optional: bool,
    pub default: Option<(usize, usize)>,
    /// `*args`, `**kwargs`, `...rest` or Go `xs ...T`: it collects any number of arguments.
    pub variadic: bool,
}

#[derive(Clone, Debug)]
pub struct Func<'a> {
    pub name: &'a str,
    pub owner: Option<&'a str>,
    pub params: Vec<Param<'a>>,
    pub has_receiver: bool,
    pub ret: String,
    /// Token range strictly inside the body braces (or the arrow expression).
    pub body: (usize, usize),
    /// Token index of the name.
    pub sig: usize,
    /// Callable from outside the repository.
    pub public: bool,
    pub line: usize,
    pub end_line: usize,
    /// Integers outside this range may wrap in some fixed-width type the function names.
    pub int_range: (f64, f64),
}

impl Func<'_> {
    pub fn contains(&self, tok: usize) -> bool {
        self.body.0 <= tok && tok < self.body.1
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ConstVal {
    Int(f64),
    Uint(f64),
    Real(f64),
    Opaque,
}

impl ConstVal {
    pub fn as_f64(self) -> Option<f64> {
        match self {
            Self::Int(n) | Self::Uint(n) | Self::Real(n) => Some(n),
            Self::Opaque => None,
        }
    }
}

/// Names of one function body that a replay treats with care. Every replay of the body needs the
/// same three sets, so they are collected once.
#[derive(Debug)]
pub struct Names<'a> {
    pub single_precision: HashSet<&'a str>,
    /// Another reference or a closure can change these at any time.
    pub unstable: HashSet<&'a str>,
    /// Rust names that can change in place.
    pub mutable: HashSet<&'a str>,
}

pub struct Module<'a> {
    pub rel: &'a str,
    pub tag: &'static str,
    pub lang: Lang,
    pub lines: &'a [String],
    pub toks: Vec<Tok<'a>>,
    pub funcs: Vec<Func<'a>>,
    /// Module-level constants and globals (`Int`/`Real` for immutable `const` literals, `Opaque` for
    /// `f32`, non-literal consts, and mutable `static`/`var`/`let` globals so they taint rather than becoming `Free`).
    pub consts: HashMap<&'a str, ConstVal>,
    /// Functions of the repository by name: whether a call may fail to come back.
    pub halts: Arc<HashMap<&'a str, bool>>,
    /// Per function, in the order of `funcs`.
    pub names: Vec<Arc<Names<'a>>>,
    /// Token positions of every identifier, ascending.
    places: HashMap<&'a str, Vec<usize>>,
}

/// Split `[lo, hi)` at top-level commas inside a parameter list. Angle brackets nest only inside
/// type annotations (after `:`, before `=`), never inside default-value expressions like `a = x < y`.
fn split_params(toks: &[Tok<'_>], lo: usize, hi: usize, allow_angles: bool) -> Vec<(usize, usize)> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut angle_depth = 0i32;
    let mut in_type = false;
    let mut in_default = false;
    let mut in_default_type = false;
    let mut start = lo;
    for (i, t) in toks.iter().enumerate().take(hi).skip(lo) {
        if t.kind == Kind::Ident {
            if allow_angles
                && in_default
                && depth == 0
                && angle_depth == 0
                && matches!(t.text, "as" | "satisfies" | "new")
            {
                in_default_type = true;
            }
            continue;
        }
        if t.kind != Kind::Punct {
            continue;
        }
        match t.text {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            ":" if depth == 0 && angle_depth == 0 && !in_default => in_type = true,
            "=" if depth == 0 && angle_depth == 0 => {
                in_type = false;
                in_default = true;
                in_default_type = false;
            }
            "<" if allow_angles
                && depth == 0
                && (in_type
                    || angle_depth > 0
                    || (in_default && {
                        // Treat `<` inside a default value as a generic type-argument opener when
                        // a balanced `>` closes it with no top-level operators/assignments inside,
                        // and either `in_default_type` is active (`as`/`satisfies`/`new`) OR `(`
                        // immediately follows `>` (generic call like `makeMap<string, number>()`).
                        let mut d = 0i32;
                        let mut ad = 0i32;
                        let mut close_idx = None;
                        for (off, t2) in toks[i..hi].iter().enumerate() {
                            if t2.kind != Kind::Punct {
                                continue;
                            }
                            match t2.text {
                                "(" | "[" | "{" => d += 1,
                                ")" | "]" | "}" => {
                                    if d == 0 {
                                        break;
                                    }
                                    d -= 1;
                                }
                                "<" if d == 0 => ad += 1,
                                ">" if d == 0 => {
                                    ad -= 1;
                                    if ad == 0 {
                                        close_idx = Some(i + off);
                                        break;
                                    }
                                }
                                "=" | ";" | "==" | "!=" | "===" | "!==" | "<=" | ">=" | "&&"
                                | "||" | "+" | "-" | "*" | "/"
                                    if d == 0 =>
                                {
                                    break;
                                }
                                _ => {}
                            }
                        }
                        close_idx.is_some_and(|ci| {
                            in_default_type || toks.get(ci + 1).is_some_and(|n| n.is("("))
                        })
                    })) =>
            {
                angle_depth += 1;
            }
            ">" if allow_angles && depth == 0 && angle_depth > 0 => {
                // A closed generic may itself be a member of a union.
                angle_depth -= 1;
            }
            "," if depth == 0 && angle_depth == 0 => {
                parts.push((start, i));
                start = i + 1;
                in_type = false;
                in_default = false;
                in_default_type = false;
            }
            "." | "|" | "&" | "?" if depth == 0 && angle_depth == 0 && in_default_type => {}
            _ if depth == 0 && angle_depth == 0 && in_default_type => {
                in_default_type = false;
            }
            _ => {}
        }
    }
    if start < hi {
        parts.push((start, hi));
    }
    parts
}

/// Split `[lo, hi)` at top-level commas. Angle brackets nest only where they can be type arguments.
pub fn split_commas(toks: &[Tok<'_>], lo: usize, hi: usize, angles: bool) -> Vec<(usize, usize)> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = lo;
    for (i, t) in toks.iter().enumerate().take(hi).skip(lo) {
        if t.kind != Kind::Punct {
            continue;
        }
        match t.text {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            "<" if angles => depth += 1,
            ">" if angles => depth -= 1,
            "," if depth == 0 => {
                parts.push((start, i));
                start = i + 1;
            }
            _ => {}
        }
    }
    if start < hi {
        parts.push((start, hi));
    }
    parts
}

pub fn join(toks: &[Tok<'_>], lo: usize, hi: usize) -> String {
    let mut out = String::new();
    let mut prev_word = false;
    for t in toks.iter().take(hi).skip(lo) {
        let word = matches!(t.kind, Kind::Ident | Kind::Num);
        if word && prev_word {
            out.push(' ');
        }
        if matches!(t.kind, Kind::Str | Kind::Char) {
            out.push('"');
            out.push_str(t.text);
            out.push('"');
        } else {
            out.push_str(t.text);
        }
        prev_word = word;
    }
    out
}

fn strip_wrapper<'t>(ty: &'t str, names: &[&str], open: char, close: char) -> Option<&'t str> {
    names
        .iter()
        .find_map(|n| ty.strip_prefix(n)?.strip_prefix(open)?.strip_suffix(close))
}

/// `Cow<'_, str>`, `Arc<str>`, `Box<str>`: a string behind a smart pointer is sliced like any other.
/// The lexer has dropped the lifetime.
fn shared_text(ty: &str) -> bool {
    let Some((path, rest)) = ty.split_once('<') else {
        return false;
    };
    let pointer = path.rsplit("::").next().unwrap_or(path);
    let inner = rest.strip_suffix('>').unwrap_or(rest);
    matches!(pointer, "Cow" | "Arc" | "Rc" | "Box")
        && matches!(inner.trim_start_matches([',', ' ']), "str" | "String")
}

/// A value of the declared type can hold an element. `[T; 0]`, the tuple type `[]` and a collection
/// of `never` cannot, and nothing is known about a type of the program.
pub fn holds_elements(ty: &str, lang: Lang) -> bool {
    let mut t = ty.trim();
    loop {
        let before = t;
        t = t.trim_start_matches(['&', ' ']);
        t = t.strip_prefix("mut ").unwrap_or(t);
        t = t
            .strip_prefix("mut")
            .filter(|r| r.starts_with('['))
            .unwrap_or(t);
        t = t.strip_prefix("readonly ").unwrap_or(t);
        t = strip_wrapper(t, &["Option"], '<', '>').unwrap_or(t);
        t = strip_wrapper(t, &["Optional", "typing.Optional"], '[', ']').unwrap_or(t);
        for suffix in ["|None", "|undefined", "|null"] {
            t = t.strip_suffix(suffix).unwrap_or(t);
        }
        if t == before {
            break;
        }
    }
    let inner = t.find(['<', '[']).map_or("", |at| &t[at + 1..]);
    let inner = inner.trim_end_matches(['>', ']']);
    let mut words = inner.split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '!')));
    if words.any(|w| matches!(w, "!" | "Infallible" | "never" | "Never" | "NoReturn")) {
        return false;
    }
    if !matches!(classify(ty, lang).0, Ty::Other)
        && !matches!(t, "[]" | "never[]")
        && !t.ends_with("[()]")
    {
        return true;
    }
    let head = t.split(['<', '[']).next().unwrap_or(t);
    let head = head
        .trim_start_matches("impl ")
        .rsplit(['.', ':'])
        .next()
        .unwrap_or(head);
    let known = |names: &[&str]| names.contains(&head);
    let fixed = |n: &str| parse_num(n.trim(), lang).is_some_and(|n| n > 0.0);
    match lang {
        Lang::Rust => match t.strip_prefix('[').and_then(|r| r.strip_suffix(']')) {
            Some(array) => array.rsplit_once(';').is_none_or(|(_, n)| fixed(n)),
            None => known(&[
                "HashSet",
                "BTreeSet",
                "BinaryHeap",
                "LinkedList",
                "Iterator",
                "IntoIterator",
                "ExactSizeIterator",
                "DoubleEndedIterator",
            ]),
        },
        Lang::Go => match t.strip_prefix('[').and_then(|r| r.split_once(']')) {
            Some((n, _)) => n.is_empty() || fixed(n),
            None => known(&["chan"]) || t.starts_with("...") || t.starts_with("chan "),
        },
        Lang::Web => t != "[]" && (t.starts_with('[') || known(&["Set", "Iterable", "Generator"])),
        Lang::Python => {
            !t.ends_with("[()]")
                && known(&[
                    "Iterator",
                    "Generator",
                    "deque",
                    "frozenset",
                    "FrozenSet",
                    "ndarray",
                ])
        }
    }
}

/// Map a declared type to `(class, optional)`.
pub fn classify(ty: &str, lang: Lang) -> (Ty, bool) {
    let mut t = ty.trim();
    if t.is_empty() {
        return (Ty::Untyped, false);
    }
    let mut optional = false;
    match lang {
        Lang::Rust => {
            loop {
                let before = t;
                t = t.trim_start_matches('&').trim_start_matches("mut ");
                t = t
                    .strip_prefix("mut")
                    .filter(|r| r.starts_with('['))
                    .unwrap_or(t);
                if let Some(inner) = strip_wrapper(t, &["Option"], '<', '>') {
                    optional = true;
                    t = inner;
                }
                if t == before {
                    break;
                }
            }
            let class = match t {
                "u8" | "u16" | "u32" | "u64" | "u128" | "usize" => Ty::Uint,
                "i8" | "i16" | "i32" | "i64" | "i128" | "isize" => Ty::Int,
                "f32" | "f64" => Ty::Float,
                "bool" => Ty::Bool,
                "str" | "String" | "impl AsRef<str>" | "impl Into<String>" => Ty::Str,
                _ if shared_text(t) => Ty::Str,
                _ => {
                    let inner = t
                        .strip_prefix('[')
                        .and_then(|r| r.strip_suffix(']'))
                        .or_else(|| strip_wrapper(t, &["Vec", "VecDeque"], '<', '>'));
                    match inner {
                        // `[T; 4]` has a fixed length, so emptiness is not a witness.
                        Some(e) if e.contains(';') => Ty::Other,
                        Some("f32" | "f64") => Ty::FloatSeq,
                        Some("String" | "&str") => Ty::StrSeq,
                        Some(_) => Ty::Seq,
                        None if t.contains("Map<") => Ty::Map,
                        None => Ty::Other,
                    }
                }
            };
            (class, optional)
        }
        Lang::Go => {
            let class = match t.trim_start_matches("...") {
                "uint" | "uint8" | "uint16" | "uint32" | "uint64" | "byte" => Ty::Uint,
                "int" | "int8" | "int16" | "int32" | "int64" => Ty::Int,
                "float32" | "float64" => Ty::Float,
                "bool" => Ty::Bool,
                "string" => Ty::Str,
                "[]float64" | "[]float32" => Ty::FloatSeq,
                "[]string" => Ty::StrSeq,
                _ if t.starts_with("map[") => Ty::Map,
                _ if t.starts_with("[]") => Ty::Seq,
                _ => Ty::Other,
            };
            (class, false)
        }
        Lang::Python => {
            if let Some(inner) = strip_wrapper(t, &["Optional", "typing.Optional"], '[', ']') {
                optional = true;
                t = inner;
            }
            if let Some(inner) = t.strip_suffix("|None") {
                optional = true;
                t = inner;
            }
            let head = t.split('[').next().unwrap_or(t);
            let head = head.rsplit('.').next().unwrap_or(head);
            let class = match head {
                "int" => Ty::Int,
                "float" => Ty::Float,
                "bool" => Ty::Bool,
                "str" => Ty::Str,
                "list" | "List" | "Sequence" | "Iterable" | "tuple" | "Tuple" | "set" | "Set"
                | "Collection" => {
                    if t.ends_with("[str]") {
                        Ty::StrSeq
                    } else if t.ends_with("[float]") {
                        Ty::FloatSeq
                    } else {
                        Ty::Seq
                    }
                }
                "dict" | "Dict" | "Mapping" | "MutableMapping" => Ty::Map,
                "Any" => Ty::Untyped,
                _ => Ty::Other,
            };
            (class, optional)
        }
        Lang::Web => {
            for suffix in ["|undefined", "|null"] {
                if let Some(inner) = t.strip_suffix(suffix) {
                    optional = true;
                    t = inner;
                }
            }
            t = t.strip_prefix("readonly ").unwrap_or(t);
            let element = t.strip_suffix("[]").or_else(|| {
                strip_wrapper(t, &["Array", "ReadonlyArray", "Iterable", "Set"], '<', '>')
            });
            let class = match (t, element) {
                ("string", _) => Ty::Str,
                ("number" | "bigint", _) => Ty::Int,
                ("boolean", _) => Ty::Bool,
                ("any" | "unknown", _) => Ty::Untyped,
                (_, Some("string")) => Ty::StrSeq,
                (_, Some("number")) => Ty::FloatSeq,
                (_, Some(_)) => Ty::Seq,
                _ if t.starts_with("Record<") || t.starts_with("Map<") => Ty::Map,
                _ => Ty::Other,
            };
            (class, optional)
        }
    }
}

struct Scope<'a> {
    name: &'a str,
    range: (usize, usize),
    public: bool,
}

struct Builder<'a, 't> {
    toks: &'t [Tok<'a>],
    lang: Lang,
}

impl<'a> Builder<'a, '_> {
    fn text(&self, i: usize) -> &'a str {
        self.toks
            .get(i)
            .filter(|t| {
                !matches!(
                    t.kind,
                    Kind::Str | Kind::Template | Kind::Regex | Kind::Char
                )
            })
            .map_or("", |t| t.text)
    }

    fn ident(&self, i: usize) -> Option<&'a str> {
        self.toks.get(i).filter(|t| t.is_ident()).map(|t| t.text)
    }

    /// Past a `<...>` or `[...]` generic list starting at `i`, if there is one.
    fn skip_generics(&self, i: usize) -> usize {
        match self.text(i) {
            "[" => close_of(self.toks, i).unwrap_or(i),
            "<" => {
                let mut depth = 0i32;
                let mut nest = 0i32;
                for (k, t) in self.toks.iter().enumerate().skip(i).take(400) {
                    if t.is("(") || t.is("[") || t.is("{") {
                        nest += 1;
                    } else if t.is(")") || t.is("]") || t.is("}") {
                        nest = (nest - 1).max(0);
                    } else if nest == 0 && t.is("<") {
                        depth += 1;
                    } else if nest == 0 && t.is(">") {
                        depth -= 1;
                        if depth == 0 {
                            return k + 1;
                        }
                    } else if t.is(";") && depth <= 1 && nest == 0 {
                        break;
                    }
                }
                i
            }
            _ => i,
        }
    }

    fn params(&self, open: usize, close: usize) -> (Vec<Param<'a>>, bool) {
        let angles = matches!(self.lang, Lang::Rust | Lang::Web);
        let mut out: Vec<Param<'a>> = Vec::new();
        let mut untyped_go: Vec<usize> = Vec::new();
        let mut has_receiver = false;
        for (index, (a, b)) in split_params(self.toks, open + 1, close - 1, angles)
            .into_iter()
            .enumerate()
        {
            let mut lo = a;
            while lo < b
                && matches!(
                    self.text(lo),
                    "mut"
                        | "&"
                        | "*"
                        | "**"
                        | "..."
                        | "public"
                        | "private"
                        | "protected"
                        | "readonly"
                )
                && lo + 1 < b
            {
                lo += 1;
            }
            let first = self.ident(lo).unwrap_or("");
            if index == 0
                && matches!(first, "self" | "cls")
                && matches!(self.lang, Lang::Rust | Lang::Python)
            {
                has_receiver = true;
                continue;
            }
            // TypeScript's `this: T` declares the receiver type. It is not an argument slot, and
            // `self` or `cls` are ordinary names there.
            if index == 0 && first == "this" && self.lang == Lang::Web {
                continue;
            }
            if self.lang == Lang::Go {
                if b - lo == 1 && !first.is_empty() {
                    untyped_go.push(out.len());
                    out.push(self.param(first, String::new(), None));
                } else {
                    let ty = join(self.toks, lo + 1, b);
                    for k in untyped_go.drain(..) {
                        let name = out[k].name;
                        out[k] = self.param(name, ty.clone(), None);
                    }
                    out.push(self.param(first, ty, None));
                }
                continue;
            }
            let mut depth = 0i32;
            let mut angle_depth = 0i32;
            let mut colon = None;
            let mut equals = None;
            for k in lo..b {
                match self.text(k) {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth -= 1,
                    "<" if angles && depth == 0 && colon.is_some() && equals.is_none() => {
                        angle_depth += 1;
                    }
                    ">" if angles
                        && depth == 0
                        && colon.is_some()
                        && equals.is_none()
                        && angle_depth > 0 =>
                    {
                        angle_depth -= 1;
                    }
                    ":" if depth == 0
                        && angle_depth == 0
                        && colon.is_none()
                        && equals.is_none() =>
                    {
                        colon = Some(k);
                    }
                    "=" if depth == 0 && angle_depth == 0 && equals.is_none() => equals = Some(k),
                    _ => {}
                }
            }
            if self.text(lo) == "/" || (first.is_empty() && b - lo == 1) {
                continue;
            }
            let ty_end = equals.unwrap_or(b);
            let ty = colon.map_or(String::new(), |c| join(self.toks, c + 1, ty_end));
            let default = equals.map(|e| (e + 1, b));
            let mut param = self.param(first, ty, default);
            param.optional |= self.text(lo + 1) == "?";
            param.variadic = (a..lo).any(|k| matches!(self.text(k), "*" | "**" | "..."));
            out.push(param);
        }
        (out, has_receiver)
    }

    fn param(&self, name: &'a str, ty: String, default: Option<(usize, usize)>) -> Param<'a> {
        let (class, optional) = classify(&ty, self.lang);
        Param {
            variadic: self.lang == Lang::Go && ty.starts_with("..."),
            name,
            ty,
            class,
            optional,
            default,
        }
    }

    /// Find the body after a parameter list: `(return type text, inner token range)`.
    fn body(&self, after_params: usize) -> Option<(String, (usize, usize))> {
        let mut i = after_params;
        let ret_start = i;
        while i < self.toks.len() {
            let t = &self.toks[i];
            match t.text {
                "{" if matches!(t.kind, Kind::Punct | Kind::Layout) => {
                    let end = close_of(self.toks, i)?;
                    let type_literal = match self.lang {
                        Lang::Web => {
                            matches!(self.text(i.wrapping_sub(1)), ":" | "|" | "&")
                        }
                        Lang::Go => matches!(self.text(i.wrapping_sub(1)), "struct" | "interface"),
                        _ => false,
                    };
                    if type_literal {
                        i = end;
                        continue;
                    }
                    let ret = join(self.toks, ret_start, i);
                    let ret = ret
                        .trim_start_matches("->")
                        .trim_start_matches(':')
                        .trim_end_matches(':')
                        .to_string();
                    return Some((ret, (i + 1, end - 1)));
                }
                "=>" if self.lang == Lang::Web && t.kind == Kind::Punct => {
                    let ret = join(self.toks, ret_start, i)
                        .trim_start_matches(':')
                        .to_string();
                    if self.text(i + 1) == "{" {
                        let end = close_of(self.toks, i + 1)?;
                        return Some((ret, (i + 2, end - 1)));
                    }
                    return Some((ret, (i + 1, self.expression_end(i + 1))));
                }
                "(" | "[" if t.kind == Kind::Punct => {
                    i = close_of(self.toks, i)?;
                    continue;
                }
                ";" | "}" | "=" if matches!(t.kind, Kind::Punct | Kind::Layout) => return None,
                _ => {}
            }
            i += 1;
        }
        None
    }

    fn expression_end(&self, start: usize) -> usize {
        let mut i = start;
        while i < self.toks.len() {
            match self.text(i) {
                "(" | "[" | "{" => match close_of(self.toks, i) {
                    Some(end) => {
                        i = end;
                        continue;
                    }
                    None => return self.toks.len(),
                },
                ")" | "]" | "}" | "," | ";" => return i,
                _ => {}
            }
            i += 1;
        }
        i
    }

    /// `impl`/`class` bodies with the type that owns their methods.
    fn scopes(&self, exported: &dyn Fn(usize, &str) -> bool) -> Vec<Scope<'a>> {
        let mut out = Vec::new();
        for i in 0..self.toks.len() {
            let head = self.text(i);
            let is_scope = match self.lang {
                Lang::Rust => head == "impl",
                Lang::Python | Lang::Web => head == "class" && self.text(i.wrapping_sub(1)) != ".",
                Lang::Go => false,
            };
            if !is_scope {
                continue;
            }
            let mut j = self.skip_generics(i + 1);
            let mut name = self.ident(j).unwrap_or("");
            let mut trait_impl = false;
            while j < self.toks.len() && !matches!(self.text(j), "{" | ";" | "where") {
                match self.text(j) {
                    "for" if self.lang == Lang::Rust => {
                        trait_impl = true;
                        name = self.ident(j + 1).unwrap_or(name);
                    }
                    "::" => name = self.ident(j + 1).unwrap_or(name),
                    "<" => {
                        let end = self.skip_generics(j);
                        if end > j {
                            j = end;
                            continue;
                        }
                    }
                    "(" | "[" => {
                        j = close_of(self.toks, j).unwrap_or(j + 1);
                        continue;
                    }
                    _ => {}
                }
                j += 1;
            }
            while j < self.toks.len() && !matches!(self.text(j), "{" | ";") {
                j += 1;
            }
            if self.text(j) == "{"
                && let Some(end) = close_of(self.toks, j)
            {
                out.push(Scope {
                    name,
                    range: (j + 1, end - 1),
                    public: match self.lang {
                        Lang::Web => exported(i, name),
                        Lang::Python => !name.starts_with('_'),
                        _ => !trait_impl,
                    },
                });
            }
        }
        out
    }

    fn rust_public(&self, fn_tok: usize) -> bool {
        let mut k = fn_tok;
        while k > 0 && matches!(self.text(k - 1), "async" | "const" | "unsafe" | "extern") {
            k -= 1;
        }
        (k > 0 && self.text(k - 1) == "pub")
            || (k >= 4
                && self.text(k - 4) == "pub"
                && self.text(k - 3) == "("
                && self.text(k - 2) == "crate"
                && self.text(k - 1) == ")")
    }

    /// Names listed in `export { a, b }`, `module.exports = { a }` or `exports.a =`.
    fn web_exports(&self) -> (HashSet<&'a str>, bool) {
        let mut names = HashSet::new();
        let mut any = false;
        for i in 0..self.toks.len() {
            match self.text(i) {
                "export" => {
                    any = true;
                    if self.text(i + 1) == "{"
                        && let Some(end) = close_of(self.toks, i + 1)
                    {
                        names.extend((i + 2..end - 1).filter_map(|k| self.ident(k)));
                    } else if self.text(i + 1) == "default" {
                        names.extend(self.ident(i + 2));
                    }
                }
                "exports" => {
                    any = true;
                    if self.text(i + 1) == "." {
                        names.extend(self.ident(i + 2));
                    } else if self.text(i + 1) == "=" {
                        names.extend(self.ident(i + 2));
                        if self.text(i + 2) == "{"
                            && let Some(end) = close_of(self.toks, i + 2)
                        {
                            names.extend((i + 3..end - 1).filter_map(|k| self.ident(k)));
                        }
                    }
                }
                _ => {}
            }
        }
        (names, any)
    }

    fn funcs(&self) -> Vec<Func<'a>> {
        let (exports, has_exports) = if self.lang == Lang::Web {
            self.web_exports()
        } else {
            (HashSet::new(), false)
        };
        let exported = |at: usize, name: &str| {
            // A file without any export is a classic script: its top level is globally reachable.
            let near = (1..=3).any(|k| at >= k && self.text(at - k) == "export");
            !has_exports || near || exports.contains(name)
        };
        let scopes = self.scopes(&exported);
        let owner_of = |i: usize| {
            scopes
                .iter()
                .filter(|s| s.range.0 <= i && i < s.range.1)
                .min_by_key(|s| s.range.1 - s.range.0)
        };
        let mut out: Vec<Func<'a>> = Vec::new();
        for i in 0..self.toks.len() {
            let scope = owner_of(i);
            let found = match (self.lang, self.text(i)) {
                (Lang::Rust, "fn") => self.ident(i + 1).map(|name| {
                    let public = self.rust_public(i) && scope.is_none_or(|s| s.public);
                    (i + 1, name, self.skip_generics(i + 2), public, None)
                }),
                (Lang::Python, "def") => self.ident(i + 1).map(|name| {
                    let public = (!name.starts_with('_') || name == "__init__")
                        && scope.is_none_or(|s| s.public);
                    (i + 1, name, self.skip_generics(i + 2), public, None)
                }),
                (Lang::Go, "func") => {
                    let (at, receiver) = if self.text(i + 1) == "(" {
                        let end = close_of(self.toks, i + 1).unwrap_or(i + 1);
                        let owner = (i + 2..end.saturating_sub(1))
                            .filter_map(|k| self.ident(k))
                            .nth(1);
                        (end, owner)
                    } else {
                        (i + 1, None)
                    };
                    self.ident(at).map(|name| {
                        let public = name.starts_with(|c: char| c.is_uppercase());
                        (at, name, self.skip_generics(at + 1), public, receiver)
                    })
                }
                (Lang::Web, "function") => {
                    let at = i + 1 + usize::from(self.text(i + 1) == "*");
                    self.ident(at).map(|name| {
                        (
                            at,
                            name,
                            self.skip_generics(at + 1),
                            exported(i, name),
                            None,
                        )
                    })
                }
                (Lang::Web, "const" | "let" | "var") => self
                    .web_arrow(i)
                    .map(|(at, name, open)| (at, name, open, exported(i, name), None)),
                (Lang::Web, _) if scope.is_some() => self.web_method(i, scope),
                _ => None,
            };
            let Some((sig, name, open, public, receiver)) = found else {
                continue;
            };
            let single = self.lang == Lang::Web && self.text(open + 1) == "=>";
            let (params, has_receiver, after) = if single {
                let param = self.param(self.ident(open).unwrap_or(""), String::new(), None);
                (vec![param], false, open + 1)
            } else {
                if self.text(open) != "(" {
                    continue;
                }
                let Some(close) = close_of(self.toks, open) else {
                    continue;
                };
                let (params, has_receiver) = self.params(open, close);
                (params, has_receiver, close)
            };
            let Some((ret, body)) = self.body(after) else {
                continue;
            };
            let end_line = self
                .toks
                .get(body.1.min(self.toks.len().saturating_sub(1)))
                .map_or(0, |t| t.line);
            out.push(Func {
                name,
                owner: receiver.or(scope.map(|s| s.name)),
                params,
                has_receiver,
                ret,
                body,
                sig,
                public,
                line: self.toks[sig].line,
                end_line,
                int_range: int_range(&self.toks[sig..body.1], self.lang),
            });
        }
        // Closures and local functions are only reachable through their parent.
        let bodies: Vec<(usize, usize)> = out.iter().map(|f| f.body).collect();
        for f in &mut out {
            if bodies.iter().any(|b| b.0 <= f.sig && f.sig < b.1) {
                f.public = false;
            }
        }
        out
    }

    /// `const name = async <T>(…) =>` / `const name = x =>`.
    fn web_arrow(&self, i: usize) -> Option<(usize, &'a str, usize)> {
        let name = self.ident(i + 1)?;
        let mut k = i + 2;
        if self.text(k) == ":" {
            while k < self.toks.len() && !matches!(self.text(k), "=" | ";") {
                k = match self.text(k) {
                    "(" | "{" | "[" => close_of(self.toks, k)?,
                    _ => k + 1,
                };
            }
        }
        if self.text(k) != "=" {
            return None;
        }
        k += 1;
        if self.text(k) == "async" {
            k += 1;
        }
        if self.text(k) == "function" {
            k += 1;
            k += usize::from(self.text(k) == "*");
            k += usize::from(self.ident(k).is_some());
            return Some((i + 1, name, k));
        }
        k = self.skip_generics(k);
        if self.ident(k).is_some() && self.text(k + 1) == "=>" {
            return Some((i + 1, name, k));
        }
        if self.text(k) != "(" {
            return None;
        }
        let mut after = close_of(self.toks, k)?;
        if self.text(after) == ":" {
            while after < self.toks.len() && !matches!(self.text(after), "=>" | ";" | "=") {
                after = match self.text(after) {
                    "(" | "{" | "[" => close_of(self.toks, after)?,
                    _ => after + 1,
                };
            }
        }
        (self.text(after) == "=>").then_some((i + 1, name, k))
    }

    #[allow(clippy::type_complexity)]
    fn web_method(
        &self,
        i: usize,
        scope: Option<&Scope<'a>>,
    ) -> Option<(usize, &'a str, usize, bool, Option<&'a str>)> {
        let name = self.ident(i)?;
        let scope = scope?;
        if matches!(
            name,
            "if" | "for" | "while" | "switch" | "catch" | "return" | "function" | "super" | "await"
        ) || !matches!(
            self.text(i.wrapping_sub(1)),
            "{" | "}"
                | ";"
                | "async"
                | "static"
                | "public"
                | "private"
                | "protected"
                | "get"
                | "set"
                | "*"
                | "override"
        ) {
            return None;
        }
        let open = self.skip_generics(i + 1);
        if self.text(open) != "(" {
            return None;
        }
        let after = close_of(self.toks, open)?;
        if !matches!(self.text(after), "{" | ":") {
            return None;
        }
        // Only direct members: the enclosing brace must be the class body itself.
        let mut depth = 0i32;
        for k in (scope.range.0..i).rev() {
            match self.text(k) {
                "}" | ")" | "]" => depth += 1,
                "{" | "(" | "[" => depth -= 1,
                _ => {}
            }
            if depth < 0 {
                return None;
            }
        }
        let hidden =
            (1..=3).any(|k| i >= k && self.text(i - k) == "private") || name.starts_with('_');
        Some((i, name, open, scope.public && !hidden, None))
    }
}

pub fn parse_num(text: &str, lang: Lang) -> Option<f64> {
    fn strip_int_suffix(s: &str) -> &str {
        for suf in [
            "usize", "isize", "u128", "i128", "u64", "i64", "u32", "i32", "u16", "i16", "u8", "i8",
            "n",
        ] {
            if let Some(rest) = s.strip_suffix(suf)
                && !rest.is_empty()
            {
                return rest;
            }
        }
        s
    }
    let clean = text.replace('_', "");
    if let Some(hex) = clean
        .strip_prefix("0x")
        .or_else(|| clean.strip_prefix("0X"))
    {
        let digits = strip_int_suffix(hex);
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        return u128::from_str_radix(digits, 16).ok().map(|v| v as f64);
    }
    if let Some(bin) = clean
        .strip_prefix("0b")
        .or_else(|| clean.strip_prefix("0B"))
    {
        let digits = strip_int_suffix(bin);
        if digits.is_empty() || !digits.bytes().all(|b| matches!(b, b'0' | b'1')) {
            return None;
        }
        return u128::from_str_radix(digits, 2).ok().map(|v| v as f64);
    }
    if let Some(oct) = clean
        .strip_prefix("0o")
        .or_else(|| clean.strip_prefix("0O"))
    {
        let digits = strip_int_suffix(oct);
        if digits.is_empty() || !digits.bytes().all(|b| matches!(b, b'0'..=b'7')) {
            return None;
        }
        return u128::from_str_radix(digits, 8).ok().map(|v| v as f64);
    }
    let mut body = clean.as_str();
    if lang == Lang::Go
        && clean.len() > 1
        && clean.starts_with('0')
        && clean.bytes().all(|b| b.is_ascii_digit())
    {
        return u128::from_str_radix(&clean, 8).ok().map(|v| v as f64);
    }
    for suf in [
        "f64", "f32", "usize", "isize", "u128", "i128", "u64", "i64", "u32", "i32", "u16", "i16",
        "u8", "i8", "n",
    ] {
        if let Some(rest) = body.strip_suffix(suf)
            && !rest.is_empty()
        {
            body = rest;
            break;
        }
    }
    body.parse::<f64>().ok()
}

/// True when an integer literal text represents an exact IEEE-754 f64 integer (`< 2^53`).
pub fn is_exact_f64_int(raw: &str) -> bool {
    let clean = raw.replace('_', "");
    let base_prefix = clean.starts_with("0x")
        || clean.starts_with("0X")
        || clean.starts_with("0b")
        || clean.starts_with("0B")
        || clean.starts_with("0o")
        || clean.starts_with("0O");
    let mut body = clean.as_str();
    if base_prefix {
        for suffix in [
            "usize", "isize", "u128", "i128", "u64", "i64", "u32", "i32", "u16", "i16", "u8", "i8",
            "n",
        ] {
            if let Some(rest) = body.strip_suffix(suffix)
                && !rest.is_empty()
            {
                body = rest;
                break;
            }
        }
        let (radix, digits) = match &body[..2] {
            "0x" | "0X" => (16, &body[2..]),
            "0b" | "0B" => (2, &body[2..]),
            _ => (8, &body[2..]),
        };
        return u128::from_str_radix(digits, radix).is_ok_and(|n| n < (1u128 << 53));
    }
    if body.contains('.') || body.contains('e') || body.contains('E') {
        return true;
    }
    for suffix in [
        "usize", "isize", "u128", "i128", "u64", "i64", "u32", "i32", "u16", "i16", "u8", "i8",
        "f64", "f32", "n",
    ] {
        if let Some(rest) = body.strip_suffix(suffix)
            && !rest.is_empty()
        {
            body = rest;
            break;
        }
    }
    body.parse::<u128>().is_ok_and(|n| n < (1u128 << 53))
}

/// Narrowest range shared by every fixed-width integer type of at most 32 bits that the code names.
/// A replayed integer does not carry its width, so a result outside this range may have wrapped.
/// Element types of slices are skipped: elements are never concrete in a replay.
fn int_range(toks: &[Tok<'_>], lang: Lang) -> (f64, f64) {
    let wide = (f64::NEG_INFINITY, f64::INFINITY);
    let width = |word: &str| -> Option<(f64, f64)> {
        let unsigned = |max: u32| (f64::NEG_INFINITY, f64::from(max));
        let signed = |min: i32, max: i32| (f64::from(min), f64::from(max));
        Some(match (lang, word) {
            (Lang::Rust, "u8") | (Lang::Go, "uint8" | "byte") => unsigned(u8::MAX.into()),
            (Lang::Rust, "u16") | (Lang::Go, "uint16") => unsigned(u16::MAX.into()),
            (Lang::Rust, "u32") | (Lang::Go, "uint32") => unsigned(u32::MAX),
            (Lang::Rust, "i8") | (Lang::Go, "int8") => signed(i8::MIN.into(), i8::MAX.into()),
            (Lang::Rust, "i16") | (Lang::Go, "int16") => signed(i16::MIN.into(), i16::MAX.into()),
            (Lang::Rust, "i32") | (Lang::Go, "int32" | "rune") => signed(i32::MIN, i32::MAX),
            _ => return None,
        })
    };
    if !matches!(lang, Lang::Rust | Lang::Go) {
        return wide;
    }
    let before = |i: usize, back: usize| i.checked_sub(back).map_or("", |k| toks[k].text);
    let mut range = wide;
    for (i, t) in toks.iter().enumerate() {
        let word = match t.kind {
            Kind::Ident => t.text,
            Kind::Num => t
                .text
                .find(['u', 'i'])
                .map_or("", |suffix| &t.text[suffix..]),
            _ => continue,
        };
        let element = match lang {
            Lang::Rust => before(i, 1) == "[" || (before(i, 1) == "<" && before(i, 2) == "Vec"),
            _ => before(i, 1) == "]",
        };
        if let Some((min, max)) = width(word).filter(|_| !element) {
            range = (range.0.max(min), range.1.min(max));
        }
    }
    range
}

/// Scan only module statements. Skip entire balanced groups (including
/// multiline parameter lists and synthetic Python suites) before looking
/// for declarations. Parse each declaration from the name forwards so a
/// type annotation can never be mistaken for the binding.
fn module_consts<'a>(
    toks: &[Tok<'a>],
    funcs: &[Func<'a>],
    lang: Lang,
) -> HashMap<&'a str, ConstVal> {
    let mut out = HashMap::new();
    let group = |i: usize| toks[i].is("(") || toks[i].is("[") || toks[i].is("{");
    let mut i = 0;
    while i < toks.len() {
        if group(i) {
            i = close_of(toks, i).unwrap_or(toks.len());
            continue;
        }
        let decl = match lang {
            Lang::Python => i == 0 || toks[i - 1].is(";") || toks[i - 1].is("}"),
            Lang::Rust => {
                (toks[i].is("const") || toks[i].is("static"))
                    && !toks.get(i + 1).is_some_and(|t| t.is("fn"))
            }
            Lang::Web => toks[i].is("const") || toks[i].is("let") || toks[i].is("var"),
            Lang::Go => toks[i].is("const") || toks[i].is("var"),
        };
        if !decl || !toks[i].is_ident() || funcs.iter().any(|f| f.contains(i)) {
            i += 1;
            continue;
        }
        let immutable = toks[i].is("const");
        let mut lo = i + usize::from(lang != Lang::Python);
        if lang == Lang::Rust && toks.get(lo).is_some_and(|t| t.is("mut")) {
            lo += 1;
        }
        // `const ( A = 1; B; C = iota )`: one specification per line.
        let block = (lang == Lang::Go && toks.get(lo).is_some_and(|t| t.is("(")))
            .then(|| close_of(toks, lo))
            .flatten();
        if block.is_none() && !toks.get(lo).is_some_and(Tok::is_ident) {
            i += 1;
            continue;
        }
        let statement_end = |from: usize, limit: usize| {
            let mut end = from;
            while end < limit && !toks[end].is(";") {
                if toks[end].kind == Kind::Layout && toks[end].is("{") {
                    break;
                }
                end = if group(end) {
                    close_of(toks, end).unwrap_or(limit)
                } else {
                    end + 1
                };
            }
            end
        };
        let (slots, end) = if let Some(close) = block {
            let mut specs = Vec::new();
            let mut from = lo + 1;
            while from < close - 1 {
                let stop = statement_end(from, close - 1);
                specs.push((from, stop));
                from = stop + 1;
            }
            (specs, close)
        } else {
            let end = statement_end(lo, toks.len());
            (
                match lang {
                    Lang::Web => split_params(toks, lo, end, true),
                    _ => vec![(lo, end)],
                },
                end,
            )
        };
        for (start, stop) in slots {
            if start >= stop || !toks[start].is_ident() {
                continue;
            }
            let mut eq = start + 1;
            while eq < stop && !toks[eq].is("=") {
                eq = if group(eq) {
                    close_of(toks, eq).unwrap_or(stop)
                } else {
                    eq + 1
                };
            }
            if eq >= stop {
                // A bare name in a constant block repeats the previous expression, which may
                // depend on `iota`. It is a fixed value, never a free input.
                if block.is_some() {
                    let names = toks[start..stop].iter().filter(|t| t.is_ident());
                    out.extend(names.map(|t| (t.text, ConstVal::Opaque)));
                }
                continue;
            }
            if matches!(lang, Lang::Python | Lang::Go) {
                // Parallel assignment does not imply a scalar literal binding.
                let mut k = start;
                while k < eq && toks[k].is_ident() && toks[k + 1].is(",") {
                    out.insert(toks[k].text, ConstVal::Opaque);
                    k += 2;
                }
                if k > start {
                    if k < eq && toks[k].is_ident() {
                        out.insert(toks[k].text, ConstVal::Opaque);
                    }
                    continue;
                }
                if lang == Lang::Python && eq != start + 1 && !toks[start + 1].is(":") {
                    continue;
                }
            }
            let value = if immutable && stop == eq + 2 && toks[eq + 1].kind == Kind::Num {
                numeric_const(&toks[start + 1..eq], toks[eq + 1].text, lang)
            } else {
                ConstVal::Opaque
            };
            out.insert(toks[start].text, value);
        }
        i = end.max(i + 1);
    }
    out
}

fn numeric_const(ty: &[Tok<'_>], raw: &str, lang: Lang) -> ConstVal {
    let Some(value) = parse_num(raw, lang) else {
        return ConstVal::Opaque;
    };
    let clean = raw.replace('_', "");
    let decimal = !["0x", "0X", "0b", "0B", "0o", "0O"]
        .iter()
        .any(|s| clean.starts_with(s));
    let unsigned = match lang {
        Lang::Rust => {
            let names = ["usize", "u128", "u64", "u32", "u16", "u8"];
            ty.iter().any(|t| names.contains(&t.text)) || names.iter().any(|s| clean.ends_with(s))
        }
        Lang::Go => ty
            .iter()
            .any(|t| t.is("byte") || (t.is_ident() && t.text.starts_with("uint"))),
        _ => false,
    };
    if ty.iter().any(|t| t.is("f32") || t.is("float32")) || (decimal && clean.ends_with("f32")) {
        ConstVal::Opaque
    } else if ty.iter().any(|t| t.is("f64") || t.is("float64"))
        || (decimal && (clean.contains(['.', 'e', 'E']) || clean.ends_with("f64")))
    {
        ConstVal::Real(value)
    } else if is_exact_f64_int(raw) {
        if unsigned {
            ConstVal::Uint(value)
        } else {
            ConstVal::Int(value)
        }
    } else {
        ConstVal::Opaque
    }
}

impl<'a> Module<'a> {
    pub fn build(file: &'a SourceFile, src: &'a str) -> Option<Self> {
        let lang = Lang::from_tag(file.lang)?;
        let toks = lex(src, lang);
        let funcs = Builder { toks: &toks, lang }.funcs();
        let consts = module_consts(&toks, &funcs, lang);
        let mut places: HashMap<&'a str, Vec<usize>> = HashMap::new();
        for (i, t) in toks.iter().enumerate().filter(|(_, t)| t.is_ident()) {
            places.entry(t.text).or_default().push(i);
        }
        let mut m = Self {
            places,
            halts: Arc::default(),
            names: Vec::new(),
            rel: &file.rel_path,
            tag: file.lang,
            lang,
            lines: &file.lines,
            toks,
            funcs,
            consts,
        };
        let names = m.funcs.iter().map(|f| Arc::new(collect_names(&m, f.body)));
        m.names = names.collect();
        Some(m)
    }

    /// Text of a structural token; literal bodies never match syntax checks.
    pub fn text(&self, i: usize) -> &'a str {
        self.toks
            .get(i)
            .filter(|t| {
                !matches!(
                    t.kind,
                    Kind::Str | Kind::Template | Kind::Regex | Kind::Char
                )
            })
            .map_or("", |t| t.text)
    }

    pub fn ident(&self, i: usize) -> Option<&'a str> {
        self.toks.get(i).filter(|t| t.is_ident()).map(|t| t.text)
    }

    /// Positions of the identifier `name` inside `range`.
    pub fn occurrences(&self, name: &str, range: (usize, usize)) -> &[usize] {
        let all = self.places.get(name).map_or(&[][..], Vec::as_slice);
        let lo = all.partition_point(|&i| i < range.0);
        let hi = all.partition_point(|&i| i < range.1);
        all.get(lo..hi).unwrap_or(&[])
    }

    /// Innermost function containing the token.
    pub fn func_at(&self, tok: usize) -> Option<usize> {
        (0..self.funcs.len())
            .filter(|&f| self.funcs[f].contains(tok))
            .min_by_key(|&f| self.funcs[f].body.1 - self.funcs[f].body.0)
    }

    /// Doc comment or docstring attached to a function, lowercased.
    pub fn doc_of(&self, func: &Func<'_>) -> String {
        let mut doc = String::new();
        if self.lang == Lang::Python {
            if let Some(t) = self.toks.get(func.body.0)
                && t.kind == Kind::Str
            {
                doc.push_str(t.text);
            }
        } else {
            for line in self.lines[..func.line.min(self.lines.len())]
                .iter()
                .rev()
                .take(40)
            {
                let t = line.trim();
                let comment = t.starts_with("//") || t.starts_with('*') || t.starts_with("/*");
                if !(comment || t.starts_with("#[") || t.starts_with('@')) {
                    break;
                }
                if comment {
                    doc.push_str(t);
                    doc.push('\n');
                }
            }
        }
        doc.to_lowercase()
    }

    pub fn mentions(&self, range: (usize, usize), names: &[&str]) -> bool {
        (range.0..range.1).any(|i| self.ident(i).is_some_and(|t| names.contains(&t)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn with_module(lang: &'static str, src: &str, check: impl Fn(&Module<'_>)) {
        let file = SourceFile {
            rel_path: "m".into(),
            lang,
            lines: src.lines().map(str::to_string).collect(),
        };
        let text = file.lines.join("\n");
        let module = Module::build(&file, &text).unwrap();
        check(&module);
    }

    #[test]
    fn neon_pass8_module_bindings_are_structural() {
        with_module(
            "rust",
            r#"const TAG: &str = "ok";
const OPT: Option<u32> = Some(1);
const TABLE: [u8; 2] = [1, 2];"#,
            |m| {
                for name in ["TAG", "OPT", "TABLE"] {
                    assert_eq!(m.consts.get(name), Some(&ConstVal::Opaque), "{name}");
                }
            },
        );
        with_module(
            "typescript",
            "const a = 1, b = 2, c: Foo<string, number> = make();",
            |m| {
                assert_eq!(m.consts.get("a"), Some(&ConstVal::Int(1.0)));
                assert_eq!(m.consts.get("b"), Some(&ConstVal::Int(2.0)));
                assert_eq!(m.consts.get("c"), Some(&ConstVal::Opaque));
            },
        );
        with_module(
            "python",
            "A, B = 1, 2\ndef other(\n    a,\n    flag=1\n):\n    pass\n",
            |m| {
                assert_eq!(m.consts.len(), 2);
                for name in ["A", "B"] {
                    assert_eq!(m.consts.get(name), Some(&ConstVal::Opaque));
                }
            },
        );
        with_module("go", "package p\nconst Mode = 0644\n", |m| {
            assert_eq!(m.consts.get("Mode"), Some(&ConstVal::Int(420.0)));
        });
        for prefix in ["Foo[] | ", "Foo<number> & ", "(Foo | Baz)[] & ", "Foo | "] {
            let src = format!(
                "function f(a = x as {prefix}Bar<string, number>, b: string) {{ return b; }}"
            );
            with_module("typescript", &src, |m| {
                assert_eq!(
                    m.funcs[0].params.iter().map(|p| p.name).collect::<Vec<_>>(),
                    ["a", "b"]
                );
            });
        }
    }

    #[test]
    fn extracts_functions_params_and_visibility_in_every_language() {
        with_module(
            "rust",
            "const MAX: usize = 80;\npub fn a(s: &str, n: Option<usize>) -> usize { n }\nimpl<T> Foo<T> { fn b(&self, x: f64) {} pub fn c(v: &mut [f64]) {} }\n",
            |m| {
                let names: Vec<_> = m.funcs.iter().map(|f| (f.name, f.public)).collect();
                assert_eq!(names, [("a", true), ("b", false), ("c", true)]);
                assert_eq!(m.funcs[0].params[0].class, Ty::Str);
                assert_eq!(m.funcs[0].params[1].class, Ty::Uint);
                assert!(m.funcs[0].params[1].optional);
                assert_eq!(m.funcs[1].owner, Some("Foo"));
                assert_eq!(m.funcs[2].params[0].class, Ty::FloatSeq);
                assert_eq!(m.consts.get("MAX"), Some(&ConstVal::Uint(80.0)));
            },
        );
        with_module(
            "go",
            "package p\nfunc (c *Client) Put(dst map[string]int, a, b int) error {\n return nil\n}\nfunc low() {}\n",
            |m| {
                assert_eq!(m.funcs[0].owner, Some("Client"));
                assert!(m.funcs[0].public && !m.funcs[1].public);
                let classes: Vec<_> = m.funcs[0].params.iter().map(|p| p.class).collect();
                assert_eq!(classes, [Ty::Map, Ty::Int, Ty::Int]);
            },
        );
        with_module(
            "python",
            "class Box:\n    def put(self, xs: list[str], *, k=[]):\n        return xs\n\ndef _hidden(a): return a\n",
            |m| {
                assert_eq!(m.funcs[0].params.len(), 2, "{:?}", m.funcs[0].params);
                assert_eq!(m.funcs[0].params[0].class, Ty::StrSeq);
                assert!(m.funcs[0].params[1].default.is_some());
                assert!(!m.funcs[1].public);
            },
        );
        with_module(
            "typescript",
            "export const f = (a: string, b?: number): string => `${a}`;\nfunction g(x) { return x }\nexport class C { run(k: string) { return k } private hid(z: number) { return z } }\n",
            |m| {
                let got: Vec<_> = m.funcs.iter().map(|f| (f.name, f.public)).collect();
                assert_eq!(
                    got,
                    [("f", true), ("g", false), ("run", true), ("hid", false)]
                );
                assert!(m.funcs[0].params[1].optional);
            },
        );
    }

    #[test]
    fn script_without_exports_is_globally_reachable() {
        with_module("javascript", "function g(x) { return x }\n", |m| {
            assert!(m.funcs[0].public);
        });
    }

    #[test]
    fn pass10_self_is_an_ordinary_web_parameter() {
        for name in ["self", "cls"] {
            with_module(
                "javascript",
                &format!("function f({name}, k) {{ return {name}[k]; }}"),
                |m| {
                    let names: Vec<_> = m.funcs[0].params.iter().map(|p| p.name).collect();
                    assert_eq!(names, [name, "k"]);
                    assert!(!m.funcs[0].has_receiver);
                },
            );
        }
        with_module("typescript", "function f(this: Foo, k: string) {}", |m| {
            assert_eq!(m.funcs[0].params.len(), 1);
            assert_eq!(m.funcs[0].params[0].name, "k");
        });
        with_module("python", "def f(self, k):\n    return k\n", |m| {
            assert!(m.funcs[0].has_receiver);
            assert_eq!(m.funcs[0].params.len(), 1);
        });
    }

    #[test]
    fn pass10_constant_blocks_and_unsigned_constants_keep_their_type() {
        with_module(
            "go",
            "package p\nconst (\n\tA = 1\n\tB uint = 2\n\tC\n\tD = iota\n\tE, F = 3, 4\n\tG float64 = 5\n)\nvar (\n\tV = 6\n)\nfunc f(x int) int {\n\treturn x / A\n}\n",
            |m| {
                for (name, want) in [
                    ("A", ConstVal::Int(1.0)),
                    ("B", ConstVal::Uint(2.0)),
                    ("C", ConstVal::Opaque),
                    ("D", ConstVal::Opaque),
                    ("E", ConstVal::Opaque),
                    ("F", ConstVal::Opaque),
                    ("G", ConstVal::Real(5.0)),
                    ("V", ConstVal::Opaque),
                ] {
                    assert_eq!(m.consts.get(name), Some(&want), "{name}");
                }
                assert_eq!(m.funcs.len(), 1);
            },
        );
        for ty in ["usize", "u8", "u16", "u32", "u64", "u128"] {
            with_module("rust", &format!("const X: {ty} = 3;"), |m| {
                assert_eq!(m.consts.get("X"), Some(&ConstVal::Uint(3.0)), "{ty}");
            });
        }
        with_module("rust", "const X: i32 = 3;", |m| {
            assert_eq!(m.consts.get("X"), Some(&ConstVal::Int(3.0)));
        });
    }

    #[test]
    fn pass10_integer_ranges_follow_the_narrowest_named_type() {
        with_module("rust", "fn f(a: u8, b: i32, c: &[u8]) {}", |m| {
            assert_eq!(m.funcs[0].int_range, (f64::from(i32::MIN), 255.0));
        });
        with_module("rust", "fn f(a: usize, c: &[u8], d: Vec<u8>) {}", |m| {
            assert!(m.funcs[0].int_range.1.is_infinite());
        });
    }
}
