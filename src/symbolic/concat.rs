//! String construction (`format!`, f-strings, templates, `Sprintf`, `a + "-" + b`) as one shape:
//! literal pieces around components. Key injectivity and URL escaping are both questions about it.

use crate::symbolic::lex::{Kind, Lang, close_of, unescape};
use crate::symbolic::module::{Func, Module, Ty, join, split_commas};
use crate::symbolic::replay::receiver_start;

#[derive(Clone, Debug, PartialEq)]
pub enum Part {
    Lit(String),
    Arg {
        /// Source text of the expression.
        text: String,
        /// The formatting verb already guarantees a delimiter-free or quoted rendering.
        closed: bool,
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

/// Split a template at `${..}` (web) or `{..}` (Python, Rust) into parts.
fn braces(raw: &str, web: bool) -> Vec<Part> {
    let mut parts = Vec::new();
    let mut lit = String::new();
    let mut rest = raw;
    while let Some(c) = rest.chars().next() {
        let doubled = !web && (rest.starts_with("{{") || rest.starts_with("}}"));
        if doubled {
            lit.push(c);
            rest = &rest[2..];
            continue;
        }
        let open = if web {
            rest.starts_with("${").then_some(2)
        } else {
            rest.starts_with('{').then_some(1)
        };
        let Some(skip) = open else {
            lit.push(c);
            rest = &rest[c.len_utf8()..];
            continue;
        };
        let body = &rest[skip..];
        let mut depth = 1usize;
        let end = body.char_indices().find_map(|(i, c)| {
            match c {
                '{' => depth += 1,
                '}' => depth -= 1,
                _ => {}
            }
            (depth == 0).then_some(i)
        });
        let Some(end) = end else {
            lit.push_str(rest);
            break;
        };
        if !lit.is_empty() {
            parts.push(Part::Lit(std::mem::take(&mut lit)));
        }
        parts.push(Part::Arg {
            text: body[..end].trim().to_string(),
            closed: false,
        });
        rest = &body[end + 1..];
    }
    if !lit.is_empty() {
        parts.push(Part::Lit(lit));
    }
    parts
}

/// Separate a format spec (`{a:?}`, `{a!r}`) from its expression.
fn strip_spec(part: Part) -> Part {
    let Part::Arg { text, .. } = &part else {
        return part;
    };
    let single_colon = text
        .char_indices()
        .find(|(i, c)| *c == ':' && !text[i + 1..].starts_with(':') && !text[..*i].ends_with(':'));
    let (name, spec) = match (single_colon, text.split_once('!')) {
        (Some((i, _)), _) => (&text[..i], &text[i + 1..]),
        (None, Some((name, spec))) if !spec.starts_with('=') => (name, spec),
        _ => (text.as_str(), ""),
    };
    let closed = matches!(spec, "?" | "#?" | "r") || spec.ends_with(['d', 'x', 'X', 'b', 'e']);
    Part::Arg {
        text: name.trim().to_string(),
        closed,
    }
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
            closed: matches!(verb, 'd' | 'x' | 'X' | 'q' | 't' | 'f' | 'e' | 'g' | 'c'),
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
                closed: false,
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
            parts: braces(&unescape(t), true),
            range: (i, i + 1),
        }),
        (Lang::Python, Kind::Template) => Some(Built {
            parts: braces(&unescape(t), false)
                .into_iter()
                .map(strip_spec)
                .collect(),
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
            let parts = braces(&unescape(t), false)
                .into_iter()
                .map(strip_spec)
                .map(|p| match p {
                    Part::Arg { text, closed } if text.is_empty() => Part::Arg {
                        text: args.next().unwrap_or_default(),
                        closed,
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

/// What a component can contain, judged from declared types and the rendering call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Alphabet {
    /// Any string, including the delimiter.
    Any,
    /// Never contains the delimiter, or is self-delimiting.
    Closed,
    Unknown,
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

pub fn alphabet(func: Option<&Func<'_>>, text: &str, closed: bool, delimiter: &str) -> Alphabet {
    if closed {
        return Alphabet::Closed;
    }
    let unreserved = delimiter
        .chars()
        .all(|c| c.is_alphanumeric() || "-_.!~*'()".contains(c));
    for w in words(text) {
        let quoting = matches!(w, "stringify" | "hexdigest" | "digest" | "dumps" | "repr");
        let sized = matches!(w, "length" | "len" | "size" | "count" | "indexOf");
        if quoting || sized || (is_escape(w) && !unreserved) {
            return Alphabet::Closed;
        }
    }
    if text.parse::<f64>().is_ok() {
        return Alphabet::Closed;
    }
    let bare = text
        .trim_start_matches(['&', '*'])
        .trim_end_matches(".to_string()")
        .trim_end_matches(".clone()");
    let param = func.and_then(|f| f.params.iter().find(|p| p.name == bare));
    match param.map(|p| p.class) {
        Some(Ty::Str) => Alphabet::Any,
        Some(Ty::Uint | Ty::Int | Ty::Float | Ty::Bool) => Alphabet::Closed,
        Some(Ty::Untyped) if !numeric_name(bare) => Alphabet::Any,
        _ => Alphabet::Unknown,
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

    fn arg(s: &str, closed: bool) -> Part {
        Part::Arg {
            text: s.into(),
            closed,
        }
    }

    #[test]
    fn every_language_yields_the_same_shape() {
        let want = vec![vec![arg("a", false), lit("-"), arg("b", false)]];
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
            [vec![lit("{"), arg("a", true), lit("}:"), arg("n", true)]]
        );
        assert_eq!(
            parts("go", "package p\nvar k = fmt.Sprintf(\"%d%%%q\", n, s)\n"),
            [vec![arg("n", true), lit("%"), arg("s", true)]]
        );
        assert_eq!(
            parts("rust", "fn f() { format!(\"{}\", a::b(c)) }"),
            [vec![arg("a::b(c)", false)]]
        );
    }

    #[test]
    fn longer_concatenations_are_reported_once() {
        let got = parts("typescript", "const k = a.x + ':' + f(b) + ':' + c;");
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(
            got[0],
            [
                arg("a.x", false),
                lit(":"),
                arg("f(b)", false),
                lit(":"),
                arg("c", false)
            ]
        );
    }
}
