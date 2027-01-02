//! String construction (`format!`, f-strings, templates, `Sprintf`, `a + "-" + b`) as one shape:
//! literal pieces around components. Key injectivity and URL escaping are both questions about it.

use crate::symbolic::facts::Facts;
use crate::symbolic::lex::{
    Kind, Lang, Piece, Tok, close_of, decode, lex_expression, pieces, unescape,
};
use crate::symbolic::module::{Func, Module, Param, Ty, join, split_commas};
use crate::symbolic::replay::receiver_start;

#[derive(Clone, Debug, PartialEq)]
pub enum Part {
    Lit(String),
    Arg {
        /// Source text of the expression.
        text: String,
        /// What the formatting verb makes of it, whatever the value is.
        verb: Option<Form>,
    },
}

#[derive(Clone, Debug)]
pub struct Built {
    pub parts: Vec<Part>,
    /// Token range of the whole expression, including `format!(...)`.
    pub range: (usize, usize),
}

const ESCAPES: &[&str] = &[
    "encodeURIComponent",
    "encodeURI",
    "PathEscape",
    "QueryEscape",
    "quote",
    "quote_plus",
    "urlencode",
    "utf8_percent_encode",
    "percent_encode",
    "urlencoding",
    "escapeURIComponent",
    "form_urlencoded",
];

pub fn is_escape(word: &str) -> bool {
    ESCAPES.contains(&word)
}

pub fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .filter(|w| !w.is_empty())
}

/// Split a Rust format string at its `{..}`.
fn braces(raw: &str) -> Vec<Part> {
    let mut parts = Vec::new();
    let mut lit = String::new();
    let mut rest = raw;
    while let Some(c) = rest.chars().next() {
        if rest.starts_with("{{") || rest.starts_with("}}") {
            lit.push(c);
            rest = &rest[2..];
            continue;
        }
        let end = rest.find('}').filter(|_| c == '{');
        let Some(end) = end else {
            lit.push(c);
            rest = &rest[c.len_utf8()..];
            continue;
        };
        if !lit.is_empty() {
            parts.push(Part::Lit(std::mem::take(&mut lit)));
        }
        let (name, spec) = rest[1..end].split_once(':').unwrap_or((&rest[1..end], ""));
        parts.push(Part::Arg {
            text: name.trim().to_string(),
            verb: rust_verb(spec.trim()),
        });
        rest = &rest[end + 1..];
    }
    if !lit.is_empty() {
        parts.push(Part::Lit(lit));
    }
    parts
}

fn rust_verb(spec: &str) -> Option<Form> {
    match spec.chars().last()? {
        '?' => Some(Form::Quoted),
        'x' | 'X' | 'b' | 'o' => Some(Form::Alnum),
        'e' | 'E' => Some(Form::Real),
        _ => None,
    }
}

/// The conversion and format of an f-string field: `!r`, `:>8`, `:02d`.
fn python_verb(format: &str) -> Option<Form> {
    let (conversion, spec) = match format.split_once(':') {
        Some((conversion, spec)) => (conversion, spec),
        None => (format, ""),
    };
    if matches!(conversion.trim(), "!r" | "!a") {
        return Some(Form::Quoted);
    }
    // `%Y-%m-%d` formats a date.
    if spec.contains(['%', '{']) {
        return None;
    }
    match spec.chars().last()? {
        'd' | 'x' | 'X' | 'b' | 'o' => Some(Form::Signed),
        'e' | 'E' | 'f' | 'F' | 'g' | 'G' => Some(Form::Real),
        _ => None,
    }
}

/// The parts of a template literal or an f-string.
fn template(tok: &Tok<'_>, lang: Lang) -> Vec<Part> {
    pieces(tok, lang)
        .into_iter()
        .map(|piece| match piece {
            Piece::Text(text) => {
                let text = decode(text, tok.raw);
                Part::Lit(if lang == Lang::Python {
                    text.replace("{{", "{").replace("}}", "}")
                } else {
                    text
                })
            }
            Piece::Code(code, format) => {
                let code = code.trim();
                // `{x=}` prints the name and the `repr` of the value.
                let shown = code.ends_with('=') && lang == Lang::Python;
                Part::Arg {
                    text: code.to_string(),
                    verb: if shown {
                        Some(Form::Quoted)
                    } else {
                        python_verb(format)
                    },
                }
            }
        })
        .collect()
}

fn sprintf(m: &Module<'_>, format: usize, args: &[(usize, usize)]) -> Vec<Part> {
    let text = unescape(&m.toks[format]);
    let mut parts = Vec::new();
    let mut lit = String::new();
    let mut next = args.iter();
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '%' {
            lit.push(c);
            continue;
        }
        while chars
            .peek()
            .is_some_and(|c| c.is_ascii_digit() || matches!(c, '+' | '-' | '#' | '.' | ' '))
        {
            chars.next();
        }
        let Some(verb) = chars.next().filter(|v| *v != '%') else {
            lit.push('%');
            continue;
        };
        if !lit.is_empty() {
            parts.push(Part::Lit(std::mem::take(&mut lit)));
        }
        let text = next
            .next()
            .map_or(String::new(), |&(a, b)| join(&m.toks, a, b));
        parts.push(Part::Arg {
            text,
            verb: match verb {
                // G3-S07: In Go `fmt.Sprintf`, `%x`/`%X`/`%b`/`%o` print leading `-` for negative ints!
                'd' | 'x' | 'X' | 'b' | 'o' => Some(Form::Signed),
                't' => Some(Form::Alnum),
                'q' => Some(Form::Quoted),
                'e'..='g' => Some(Form::Real),
                _ => None,
            },
        });
    }
    if !lit.is_empty() {
        parts.push(Part::Lit(lit));
    }
    parts
}

/// End of the postfix chain (`a.b(c)[d]`) starting at `at`.
pub fn chain_end(m: &Module<'_>, at: usize) -> usize {
    let mut i = at;
    while i < m.toks.len() && matches!(m.text(i), "&" | "*") {
        i += 1;
    }
    i = if m.text(i) == "(" {
        close_of(&m.toks, i).unwrap_or(i + 1)
    } else {
        i + 1
    };
    loop {
        i = match m.text(i) {
            "." | "?." | "::" => i + 2,
            "(" | "[" => match close_of(&m.toks, i) {
                Some(end) => end,
                None => return i,
            },
            _ => return i,
        };
    }
}

/// `a + "-" + b`, reported once, from the first literal between two operands.
fn plus_chain(m: &Module<'_>, lit: usize) -> Option<Built> {
    if m.toks[lit].kind != Kind::Str || m.text(lit + 1) != "+" || m.text(lit.checked_sub(1)?) != "+"
    {
        return None;
    }
    let mut start = receiver_start(m, lit - 1);
    while start >= 2 && m.text(start - 1) == "+" {
        // An earlier literal already reported this chain.
        if m.toks[start - 2].kind == Kind::Str && m.text(start.wrapping_sub(3)) == "+" {
            return None;
        }
        let before = receiver_start(m, start - 1);
        if before >= start - 1 {
            break;
        }
        start = before;
    }
    let mut parts = Vec::new();
    let mut i = start;
    loop {
        let end = chain_end(m, i);
        if m.toks.get(i).is_some_and(|t| t.kind == Kind::Str) && end == i + 1 {
            parts.push(Part::Lit(unescape(&m.toks[i])));
        } else {
            parts.push(Part::Arg {
                text: join(&m.toks, i, end),
                verb: None,
            });
        }
        if m.text(end) != "+" {
            return Some(Built {
                parts,
                range: (start, end),
            });
        }
        i = end + 1;
    }
}

/// The string built by the expression whose format literal is token `i`.
pub fn built_at(m: &Module<'_>, i: usize) -> Option<Built> {
    let t = m.toks.get(i)?;
    match (m.lang, t.kind) {
        (Lang::Web, Kind::Template) => Some(Built {
            parts: template(t, m.lang),
            range: (i, i + 1),
        }),
        (Lang::Python, Kind::Template) => Some(Built {
            parts: template(t, m.lang),
            range: (i, i + 1),
        }),
        (Lang::Rust, Kind::Str)
            if m.text(i.checked_sub(1)?) == "("
                && m.text(i.checked_sub(2)?) == "!"
                && m.text(i.checked_sub(3)?) == "format" =>
        {
            let close = close_of(&m.toks, i - 1)?;
            let mut args = split_commas(&m.toks, i + 1, close - 1, false)
                .into_iter()
                .filter(|(a, b)| b > a)
                .map(|(a, b)| join(&m.toks, a, b));
            let parts = braces(&unescape(t))
                .into_iter()
                .map(|p| match p {
                    Part::Arg { text, verb } if text.is_empty() => Part::Arg {
                        text: args.next().unwrap_or_default(),
                        verb,
                    },
                    other => other,
                })
                .collect();
            Some(Built {
                parts,
                range: (i - 3, close),
            })
        }
        (Lang::Go, Kind::Str)
            if m.text(i.checked_sub(1)?) == "(" && m.text(i.checked_sub(2)?) == "Sprintf" =>
        {
            let close = close_of(&m.toks, i - 1)?;
            let args: Vec<_> = split_commas(&m.toks, i + 1, close - 1, false)
                .into_iter()
                .filter(|(a, b)| b > a)
                .collect();
            Some(Built {
                parts: sprintf(m, i, &args),
                range: (i.checked_sub(4)?, close),
            })
        }
        (Lang::Go | Lang::Web | Lang::Python, Kind::Str) => plus_chain(m, i),
        _ => None,
    }
}

/// What a component of a built string can consist of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// Quoted, with the quotes inside it escaped.
    Quoted,
    /// ASCII letters and digits: a length, a hash in hex, a bool.
    Alnum,
    /// An integer that may be negative.
    Signed,
    /// A number with a sign, a fraction and an exponent.
    Real,
    /// Percent encoding that leaves these characters besides letters and digits.
    Encoded(&'static str),
    /// Any string.
    Any,
    Unknown,
}

impl Form {
    fn number(self) -> bool {
        matches!(self, Self::Alnum | Self::Signed | Self::Real)
    }

    /// The component never contains a character of the text between two components, so its end is
    /// found again. `numbers` tells that every component is one: `1--2` then reads in one way.
    pub fn excludes(self, gaps: &[String], numbers: bool) -> bool {
        let free = |extra: &str| {
            gaps.iter().all(|gap| {
                let mut chars = gap.chars();
                !gap.is_empty() && !chars.any(|c| c.is_alphanumeric() || extra.contains(c))
            })
        };
        match self {
            Self::Quoted => gaps.iter().all(|gap| !gap.is_empty()),
            Self::Alnum => free(""),
            Self::Signed => free(if numbers { "" } else { "-" }),
            Self::Real => free(if numbers { "." } else { "-+." }),
            Self::Encoded(kept) => free("%") && free(kept),
            Self::Any | Self::Unknown => false,
        }
    }
}

/// Every component is a number.
pub fn all_numbers(forms: &[Form]) -> bool {
    forms.iter().all(|f| f.number())
}

/// Names that usually hold numbers. They only ever lower confidence, never raise it.
fn numeric_name(name: &str) -> bool {
    let n = name.to_ascii_lowercase();
    n.len() <= 1
        || [
            "row", "col", "idx", "index", "count", "num", "width", "height", "line", "page",
            "size", "offset", "year", "month", "day", "port", "id", "start", "end", "x1", "x2",
            "y1", "y2",
        ]
        .iter()
        .any(|s| n.ends_with(s))
}

/// Judges components by their outermost step and by declared types. A name alone says nothing: a
/// parameter called `digest` can hold any text.
pub struct Components<'m, 'a> {
    pub m: &'m Module<'a>,
    pub func: Option<&'m Func<'a>>,
    pub facts: Option<&'m Facts<'m, 'a>>,
}

impl Components<'_, '_> {
    pub fn form(&self, text: &str, verb: Option<Form>) -> Form {
        let toks = lex_expression(text, self.m.lang);
        let value = self.value(&toks, (0, toks.len()), 4);
        match verb {
            // `{n:?}` of a number has no quotes.
            Some(Form::Quoted) if value.number() => value,
            Some(form) => form,
            None => value,
        }
    }

    fn value(&self, toks: &[Tok<'_>], (mut lo, mut hi): (usize, usize), depth: usize) -> Form {
        let is = |k: usize, text: &str| toks.get(k).is_some_and(|t| t.is(text));
        let closes = |open: usize, end: usize| is(open, "(") && close_of(toks, open) == Some(end);
        // Steps that keep the characters of a string.
        loop {
            if lo + 1 < hi && (is(lo, "&") || is(lo, "*")) {
                lo += 1;
            } else if lo + 2 < hi && closes(lo, hi) {
                (lo, hi) = (lo + 1, hi - 1);
            } else if lo + 3 < hi && (is(lo, "String") || is(lo, "str")) && closes(lo + 1, hi) {
                (lo, hi) = (lo + 2, hi - 1);
            } else if lo + 4 < hi
                && is(hi - 4, ".")
                && closes(hi - 2, hi)
                && matches!(
                    toks[hi - 3].text,
                    "to_string" | "clone" | "to_owned" | "as_str" | "toString"
                )
            {
                hi -= 4;
            } else {
                break;
            }
        }
        if lo >= hi {
            return Form::Unknown;
        }
        let last = &toks[hi - 1];
        if hi == lo + 1 {
            return match last.kind {
                Kind::Num if last.text.bytes().all(|b| b.is_ascii_digit()) => Form::Alnum,
                Kind::Num => Form::Real,
                Kind::Str if last.text.chars().all(char::is_alphanumeric) => Form::Alnum,
                Kind::Ident if matches!(last.text, "true" | "false" | "True" | "False") => {
                    Form::Alnum
                }
                Kind::Ident => self.named(last.text, depth),
                _ => Form::Unknown,
            };
        }
        if is(lo, "-") && hi == lo + 2 && last.kind == Kind::Num {
            return Form::Real;
        }
        if is(hi - 2, ".") && is(hi - 1, "length") {
            return if hi == lo + 3 && self.sized(toks[lo].text) {
                Form::Alnum
            } else {
                Form::Unknown
            };
        }
        // The call that is made last. `f(a) + g(b)` has no such call.
        let open = (lo..hi).find(|&k| closes(k, hi));
        let chain = open.is_some_and(|open| {
            let mut k = lo;
            while k < open {
                k = match toks[k].text {
                    "(" | "[" if toks[k].kind == Kind::Punct => match close_of(toks, k) {
                        Some(end) => end,
                        None => return false,
                    },
                    "." | "::" | "?." | "?" => k + 1,
                    _ if toks[k].is_ident() => k + 1,
                    _ => return false,
                };
            }
            true
        });
        match open.filter(|_| chain) {
            Some(open) => self.call(toks, lo, open, hi, depth),
            None => Form::Unknown,
        }
    }

    fn is_string_expr(&self, toks: &[Tok<'_>], (mut lo, mut hi): (usize, usize)) -> bool {
        let is = |k: usize, text: &str| toks.get(k).is_some_and(|t| t.is(text));
        while lo + 2 < hi && is(lo, "(") && close_of(toks, lo) == Some(hi) {
            (lo, hi) = (lo + 1, hi - 1);
        }
        if lo + 3 < hi
            && (is(lo, "String") || is(lo, "str"))
            && is(lo + 1, "(")
            && close_of(toks, lo + 1) == Some(hi)
        {
            return true;
        }
        if hi == lo + 1 {
            if toks[lo].kind == Kind::Str {
                return true;
            }
            if toks[lo].is_ident() {
                return self
                    .param(toks[lo].text)
                    .is_some_and(|p| p.class == Ty::Str);
            }
        }
        false
    }

    fn call(&self, toks: &[Tok<'_>], lo: usize, open: usize, hi: usize, depth: usize) -> Form {
        let text = |k: Option<usize>| {
            k.filter(|&k| k >= lo)
                .and_then(|k| toks.get(k))
                .map_or("", |t| t.text)
        };
        let callee = text(open.checked_sub(1));
        let owner = match text(open.checked_sub(2)) {
            "." | "::" | "?." => Some(text(open.checked_sub(3))),
            _ => None,
        };
        let args = (open + 1, hi - 1);
        let single = args.0 < args.1 && !(args.0..args.1).any(|k| toks[k].is(","));
        // A function of this file under a well-known name does something else.
        if owner.is_none() && self.m.funcs.iter().any(|f| f.name == callee) {
            return Form::Unknown;
        }
        match (self.m.lang, owner, callee) {
            (Lang::Python | Lang::Go, None, "len") => Form::Alnum,
            (Lang::Rust, Some(_), "len" | "count") if args.0 == args.1 => Form::Alnum,
            (Lang::Web, Some(_), "indexOf" | "lastIndexOf" | "findIndex") => Form::Signed,
            // `JSON.stringify(1.5)` / `json.dumps(1.5)` / `repr(1.5)` produce unquoted `"1.5"`,
            // which collides across a `.` separator (`"1.5" + "." + "2" == "1" + "." + "5.2"`).
            // Only emit `Form::Quoted` when the single argument is proven to be a string.
            (Lang::Web, Some("JSON"), "stringify")
            | (Lang::Python, None, "repr")
            | (Lang::Python, Some("json"), "dumps") => {
                if !single {
                    Form::Unknown
                } else if self.is_string_expr(toks, args) {
                    Form::Quoted
                } else if depth > 0 {
                    let inner = self.value(toks, args, depth - 1);
                    if inner.number() { inner } else { Form::Unknown }
                } else {
                    Form::Unknown
                }
            }
            (Lang::Python, Some(_), "hexdigest") if args.0 == args.1 => Form::Alnum,
            (Lang::Web, Some(_), "digest")
                if single && toks[args.0].kind == Kind::Str && toks[args.0].text == "hex" =>
            {
                Form::Alnum
            }
            (Lang::Rust, Some("hex"), "encode") => Form::Alnum,
            (Lang::Web, None, "encodeURIComponent") => Form::Encoded("-_.!~*'()"),
            (Lang::Web, None, "encodeURI") => Form::Encoded("-_.!~*'();/?:@&=+$,#"),
            // W2-S3: `quote` of `shlex` is another function; verify bare `quote`/`quote_plus`/`urlencode`
            // was actually imported from `urllib.parse` and not from `shlex` or another module.
            (Lang::Python, None | Some("parse"), name)
                if single && self.is_urllib_quote(owner, name) =>
            {
                match name {
                    "quote" => Form::Encoded("-_.~/"),
                    "quote_plus" => Form::Encoded("-_.~+"),
                    "urlencode" => Form::Encoded("-_.~+=&"),
                    _ => Form::Unknown,
                }
            }
            // G3-S07: Go `net/url.PathEscape` (`encodePathSegment`) leaves `,` and `;` unescaped.
            (Lang::Go, Some("url"), "PathEscape") => Form::Encoded("-_.~$&+,;=:@"),
            (Lang::Go, Some("url"), "QueryEscape") => Form::Encoded("-_.~+"),
            (Lang::Rust, Some("urlencoding"), "encode") => Form::Encoded("-_.~"),
            _ => Form::Unknown,
        }
    }

    fn is_urllib_quote(&self, owner: Option<&str>, name: &str) -> bool {
        let m = self.m;
        if owner == Some("parse") {
            return m.mentions((0, m.toks.len()), &["urllib"]);
        }
        // Bare `quote(...)` / `quote_plus(...)` / `urlencode(...)`: require explicit
        // `from urllib.parse import ... <name>` and reject any foreign `from shlex import quote`.
        let n = m.toks.len();
        let mut from_urllib = false;
        let mut from_other = false;
        for i in 0..n {
            if m.text(i) == "from" {
                let is_urllib_parse = m.text(i + 1) == "urllib"
                    && m.text(i + 2) == "."
                    && m.text(i + 3) == "parse"
                    && m.text(i + 4) == "import";
                let import_pos = if is_urllib_parse {
                    Some(i + 4)
                } else {
                    (i + 1..n.min(i + 8)).find(|&k| m.text(k) == "import")
                };
                if let Some(imp) = import_pos {
                    let mut j = imp + 1;
                    while j < n && m.toks[j].kind != Kind::Layout && m.text(j) != ";" {
                        if m.text(j) == name && m.text(j + 1) != "as" {
                            if is_urllib_parse && m.text(j.wrapping_sub(1)) != "as" {
                                from_urllib = true;
                            } else {
                                from_other = true;
                            }
                        }
                        j += 1;
                    }
                }
            }
        }
        from_urllib && !from_other
    }

    fn param(&self, name: &str) -> Option<&Param<'_>> {
        let param = self.func?.params.iter().find(|p| p.name == name)?;
        let kept = self.facts.is_none_or(|f| f.untouched(name));
        (kept && !param.variadic).then_some(param)
    }

    /// `name.length` is a number of characters or elements.
    fn sized(&self, name: &str) -> bool {
        self.param(name)
            .is_some_and(|p| matches!(p.class, Ty::Str | Ty::Seq | Ty::StrSeq | Ty::FloatSeq))
    }

    fn named(&self, name: &str, depth: usize) -> Form {
        if let Some(param) = self.param(name) {
            return match param.class {
                Ty::Str => Form::Any,
                Ty::Uint | Ty::Bool => Form::Alnum,
                // A `number` can be a fraction.
                Ty::Int if self.m.lang != Lang::Web => Form::Signed,
                Ty::Int | Ty::Float => Form::Real,
                Ty::Untyped if !numeric_name(name) => Form::Any,
                _ => Form::Unknown,
            };
        }
        // `const digest = hash.digest("hex")`
        match self.facts.and_then(|f| f.defined(name)) {
            Some(r) if depth > 0 => self.value(&self.m.toks, r, depth - 1),
            _ => Form::Unknown,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slicer::SourceFile;

    fn parts(lang: &'static str, src: &str) -> Vec<Vec<Part>> {
        let file = SourceFile {
            rel_path: "m".into(),
            lang,
            lines: src.lines().map(str::to_string).collect(),
        };
        let text = file.lines.join("\n");
        let m = Module::build(&file, &text).unwrap();
        (0..m.toks.len())
            .filter_map(|i| built_at(&m, i))
            .map(|b| b.parts)
            .collect()
    }

    fn lit(s: &str) -> Part {
        Part::Lit(s.into())
    }

    /// An argument, and whether its formatting verb decides what it looks like.
    fn arg(s: &str, verb: Option<Form>) -> Part {
        Part::Arg {
            text: s.into(),
            verb,
        }
    }

    #[test]
    fn every_language_yields_the_same_shape() {
        let want = vec![vec![arg("a", None), lit("-"), arg("b", None)]];
        assert_eq!(parts("typescript", "const k = `${a}-${b}`;"), want);
        assert_eq!(parts("python", "k = f\"{a}-{b}\"\n"), want);
        assert_eq!(parts("rust", "fn f() { format!(\"{a}-{}\", b) }"), want);
        assert_eq!(
            parts("go", "package p\nvar k = fmt.Sprintf(\"%s-%s\", a, b)\n"),
            want
        );
        assert_eq!(parts("go", "package p\nvar k = a + \"-\" + b\n"), want);
    }

    #[test]
    fn specs_verbs_and_escaped_braces_are_understood() {
        assert_eq!(
            parts("rust", "fn f() { format!(\"{{{a:?}}}:{n:02x}\") }"),
            [vec![
                lit("{"),
                arg("a", Some(Form::Quoted)),
                lit("}:"),
                arg("n", Some(Form::Alnum))
            ]]
        );
        assert_eq!(
            parts("go", "package p\nvar k = fmt.Sprintf(\"%d%%%q\", n, s)\n"),
            [vec![
                arg("n", Some(Form::Signed)),
                lit("%"),
                arg("s", Some(Form::Quoted))
            ]]
        );
        assert_eq!(
            parts("rust", "fn f() { format!(\"{}\", a::b(c)) }"),
            [vec![arg("a::b(c)", None)]]
        );
    }

    #[test]
    fn longer_concatenations_are_reported_once() {
        let got = parts("typescript", "const k = a.x + ':' + f(b) + ':' + c;");
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(
            got[0],
            [
                arg("a.x", None),
                lit(":"),
                arg("f(b)", None),
                lit(":"),
                arg("c", None)
            ]
        );
    }
}
