//! One lexer for Rust, Python, TypeScript/JavaScript and Go that keeps literal bodies.
//!
//! `slicer::tokenize` drops strings because it only needs call names. The proof engine needs the
//! opposite: regex, template and string bodies are the evidence. Python indentation and Go/JS
//! newlines are turned into explicit `{`, `}` and `;` layout tokens, so every later analysis works
//! on a single brace grammar instead of four.

use crate::symbolic::position::Position;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lang {
    Rust,
    Python,
    Web,
    Go,
}

impl Lang {
    pub fn from_tag(tag: &str) -> Option<Self> {
        match tag {
            "rust" => Some(Self::Rust),
            "python" => Some(Self::Python),
            "typescript" | "javascript" => Some(Self::Web),
            "go" => Some(Self::Go),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Ident,
    Num,
    /// String body without quotes. Escapes are still encoded unless `raw` is set.
    Str,
    /// JS template or Python f-string body with its interpolations.
    Template,
    Regex,
    Char,
    Punct,
    /// Synthetic block or statement boundary derived from indentation or a newline.
    Layout,
}

#[derive(Clone, Copy, Debug)]
pub struct Tok<'a> {
    pub kind: Kind,
    pub text: &'a str,
    /// Zero-based source line.
    pub line: usize,
    pub raw: bool,
    /// A `/` that divides in one dialect of JavaScript and opens a regular expression in another.
    pub doubtful: bool,
    /// Index just past the matching bracket, zero when there is none.
    close: usize,
}

impl Tok<'_> {
    pub fn is(&self, text: &str) -> bool {
        self.text == text
            && matches!(
                self.kind,
                Kind::Punct | Kind::Ident | Kind::Layout | Kind::Num
            )
    }

    pub fn is_ident(&self) -> bool {
        self.kind == Kind::Ident
    }
}

const PUNCT3: &[&str] = &[
    "===", "!==", "...", "..=", "**=", "<<=", "&&=", "||=", "//=", "&^=",
];
const PUNCT2: &[&str] = &[
    "==", "!=", "<=", ">=", "&&", "||", "=>", "->", "::", "..", "+=", "-=", "*=", "/=", "%=", "|=",
    "&=", "^=", "<<",
];
const PUNCT2_WEB: &[&str] = &["??", "?.", "++", "--", "**"];
const PUNCT2_GO: &[&str] = &[":=", "++", "--", "<-"];
const PUNCT2_PY: &[&str] = &[":=", "**", "//", "@="];

const PY_BLOCK_HEADS: &[&str] = &[
    "if", "elif", "else", "for", "while", "with", "try", "except", "finally", "def", "class",
    "async", "match", "case",
];

fn ident_start(c: char) -> bool {
    c.is_alphabetic() || matches!(c, '_' | '$')
}

fn ident_char(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '$')
}

/// Python reads a lone `\r` as the end of a line, and JavaScript also knows two Unicode separators.
fn ends_line(c: char, lang: Lang) -> bool {
    match c {
        '\n' => true,
        '\r' => matches!(lang, Lang::Web | Lang::Python),
        '\u{2028}' | '\u{2029}' => lang == Lang::Web,
        _ => false,
    }
}

/// Byte length of `rest` up to and including the unescaped `quote`, or up to the line end when a
/// single-line literal is not terminated. `stops` are the characters that end such a line. Returns
/// `(body_len, total_len)`.
fn quoted(rest: &str, quote: char, stops: &[char], raw: bool) -> (usize, usize) {
    let mut chars = rest.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        if c == '\\' && !raw {
            // `\` and CRLF continue the line together.
            if chars.next().is_some_and(|(_, c)| c == '\r') {
                chars.next_if(|&(_, c)| c == '\n');
            }
        } else if c == quote {
            return (i, i + c.len_utf8());
        } else if stops.contains(&c) {
            return (i, i);
        }
    }
    (rest.len(), rest.len())
}

/// Body of a triple-quoted Python literal. A backslash protects the next character, and in a raw
/// literal it still protects the quote, so `"""\""""""` is a literal holding `\"` and an empty one.
fn triple_body(inner: &str, triple: &str) -> (usize, usize) {
    let mut escaped = false;
    for (i, c) in inner.char_indices() {
        if escaped {
            escaped = false;
        } else if c == '\\' {
            escaped = true;
        } else if inner[i..].starts_with(triple) {
            return (i, i + triple.len());
        }
    }
    (inner.len(), inner.len())
}

/// Byte length of the comment that starts `rest`, or `None` when there is none.
fn comment_len(rest: &str, lang: Lang) -> Option<usize> {
    let line = if lang == Lang::Python { "#" } else { "//" };
    if rest.starts_with(line) {
        return Some(rest.find(|c| ends_line(c, lang)).unwrap_or(rest.len()));
    }
    if lang == Lang::Python || !rest.starts_with("/*") {
        return None;
    }
    let bytes = rest.as_bytes();
    let mut depth = 1usize;
    let mut i = 2;
    while i < bytes.len() && depth > 0 {
        if lang == Lang::Rust && bytes[i..].starts_with(b"/*") {
            depth += 1;
            i += 2;
        } else if bytes[i..].starts_with(b"*/") {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    Some(i)
}

fn regex_body(rest: &str) -> Option<usize> {
    let mut escaped = false;
    let mut in_class = false;
    for (i, c) in rest.char_indices() {
        if ends_line(c, Lang::Web) {
            return None;
        }
        if escaped {
            escaped = false;
            continue;
        }
        match c {
            '\\' => escaped = true,
            '[' => in_class = true,
            ']' => in_class = false,
            '/' if !in_class => return (i > 0).then_some(i),
            _ => {}
        }
    }
    None
}

/// Byte length of the number that starts `rest`. Python lets a keyword follow at once: `1if x`.
fn number_width(rest: &str, lang: Lang) -> usize {
    let bytes = rest.as_bytes();
    let at = |k: usize| bytes.get(k).copied().unwrap_or(b' ');
    let python = lang == Lang::Python;
    if at(0) == b'0' && matches!(at(1), b'x' | b'X' | b'b' | b'B' | b'o' | b'O') {
        let hex = matches!(at(1), b'x' | b'X');
        let digit = |c: u8| match (python, hex) {
            (true, true) => c.is_ascii_hexdigit(),
            (true, false) => c.is_ascii_digit(),
            _ => c.is_ascii_alphanumeric(),
        };
        return 2 + bytes[2..]
            .iter()
            .take_while(|&&c| c == b'_' || digit(c))
            .count();
    }
    let mut point = false;
    let mut i = 1;
    while i < bytes.len() {
        let signed = matches!(at(i + 1), b'+' | b'-') && at(i + 2).is_ascii_digit();
        let more = match at(i) {
            b'0'..=b'9' | b'_' => true,
            // `1.` is a number, except in Rust: `1..n` is a range and `1.max(n)` a call. In
            // JavaScript a name cannot follow it.
            b'.' if point => false,
            b'.' => match lang {
                Lang::Rust => at(i + 1).is_ascii_digit(),
                Lang::Web => !at(i + 1).is_ascii_alphabetic() || matches!(at(i + 1), b'e' | b'E'),
                Lang::Python | Lang::Go => true,
            },
            b'+' | b'-' => matches!(at(i - 1), b'e' | b'E') && at(i + 1).is_ascii_digit(),
            b'e' | b'E' if python => at(i + 1).is_ascii_digit() || signed,
            b'j' | b'J' if python => true,
            c => !python && c.is_ascii_alphanumeric(),
        };
        if !more {
            break;
        }
        point |= at(i) == b'.';
        i += 1;
    }
    i
}

// ---- interpolated literals -----------------------------------------------------------------------

/// The end of a literal. A body that has lost its quote has an empty one.
#[derive(Clone, Copy, Debug)]
struct Quote {
    closing: &'static str,
    raw: bool,
}

/// One `${..}` of a template or `{..}` of an f-string.
#[derive(Clone, Copy, Debug)]
struct Field {
    /// From the opening bracket past the closing one.
    span: (usize, usize),
    /// The expression. Conversion and format follow it.
    code: (usize, usize),
    /// It stands in the format of another field.
    nested: bool,
}

/// Where the text of a literal stops.
enum Stop {
    /// The quote, and what follows it.
    Quote(usize, usize),
    /// A field, and its code.
    Field(usize, usize),
    /// The bracket that ends the format of a field.
    Brace(usize),
    /// A line end goes back from the format to the code.
    Line(usize),
    End,
}

fn text_stop(src: &str, from: usize, lang: Lang, quote: Quote, format: bool) -> Stop {
    let bytes = src.as_bytes();
    let at = |k: usize| bytes.get(k).copied().unwrap_or(b' ');
    let python = lang == Lang::Python;
    let closing = quote.closing.as_bytes();
    // `\N{BULLET}` names a character.
    let mut named = false;
    let mut i = from;
    while i < bytes.len() {
        if !closing.is_empty() && bytes[i..].starts_with(closing) {
            return Stop::Quote(i, i + closing.len());
        }
        i += match at(i) {
            b'\\' if python && matches!(at(i + 1), b'{' | b'}') => 1,
            b'\\' if python && !quote.raw && at(i + 1) == b'N' && at(i + 2) == b'{' => {
                named = true;
                3
            }
            b'\\' => 2 + usize::from(at(i + 1) == b'\r' && at(i + 2) == b'\n'),
            b'$' if !python && at(i + 1) == b'{' => return Stop::Field(i, i + 2),
            b'{' if python && !format && at(i + 1) == b'{' => 2,
            b'{' if python => return Stop::Field(i, i + 1),
            b'}' if python && named => {
                named = false;
                1
            }
            b'}' if python && format => return Stop::Brace(i),
            b'\n' | b'\r' if python && closing.len() == 1 => {
                return if format {
                    Stop::Line(i)
                } else {
                    Stop::Quote(i, i)
                };
            }
            _ => 1,
        };
    }
    Stop::End
}

enum Level<'a> {
    Text(Quote),
    /// The format of an f-string field. The quote of the literal ends it as well.
    Format(Quote),
    Code {
        lexer: Box<Lexer<'a>>,
        /// The field of the outermost literal this code belongs to.
        field: Option<usize>,
    },
}

/// Reads a literal behind its opening quote. The code of a field is lexed like any other code, so a
/// quote, a bracket, a comment or a regular expression in it never ends the literal. The levels are
/// a stack on purpose: nesting depth is attacker controlled.
struct Reader<'a> {
    src: &'a str,
    lang: Lang,
    levels: Vec<Level<'a>>,
    /// Literals among the levels.
    literals: usize,
    fields: Vec<Field>,
}

impl<'a> Reader<'a> {
    /// Returns the length of the body, the length with the quote, and the fields.
    fn read(src: &'a str, lang: Lang, quote: Quote) -> (usize, usize, Vec<Field>) {
        let mut reader = Self {
            src,
            lang,
            levels: vec![Level::Text(quote)],
            literals: 1,
            fields: Vec::new(),
        };
        let mut pos = 0;
        loop {
            let next = match reader.levels.last() {
                Some(Level::Text(quote)) => reader.text(pos, *quote, false),
                Some(Level::Format(quote)) => reader.text(pos, *quote, true),
                Some(Level::Code { .. }) => reader.code(pos),
                None => None,
            };
            match next {
                // The outermost literal is closed.
                Some((body, past)) if reader.levels.is_empty() => {
                    return (body, past, reader.fields);
                }
                Some((_, past)) => pos = past,
                None => return (src.len(), src.len(), reader.fields),
            }
        }
    }

    fn text(&mut self, pos: usize, quote: Quote, format: bool) -> Option<(usize, usize)> {
        match text_stop(self.src, pos, self.lang, quote, format) {
            Stop::Quote(at, past) => {
                while let Some(level) = self.levels.pop() {
                    if matches!(level, Level::Text(_)) {
                        break;
                    }
                }
                self.literals -= 1;
                if let Some(Level::Code { lexer, .. }) = self.levels.last_mut() {
                    lexer.pos = past;
                    lexer.push(Kind::Template, "", false);
                    lexer.follow();
                }
                Some((at, past))
            }
            Stop::Field(open, start) => {
                let field = (self.literals == 1).then_some(self.fields.len());
                if field.is_some() {
                    self.fields.push(Field {
                        span: (open, self.src.len()),
                        code: (start, self.src.len()),
                        nested: format,
                    });
                }
                let mut lexer = Box::new(Lexer::new(self.src, self.lang, Position::operand()));
                lexer.pos = start;
                self.levels.push(Level::Code { lexer, field });
                Some((start, start))
            }
            Stop::Brace(at) => {
                self.levels.pop();
                self.close(at);
                Some((at, at + 1))
            }
            Stop::Line(at) => {
                self.levels.pop();
                if let Some(Level::Code { lexer, .. }) = self.levels.last_mut() {
                    lexer.pos = at;
                }
                Some((at, at))
            }
            Stop::End => None,
        }
    }

    /// The expression of `field` is read up to `at`.
    fn end_code(&mut self, field: Option<usize>, at: usize) {
        if let Some(field) = field.and_then(|f| self.fields.get_mut(f)) {
            field.code.1 = field.code.1.min(at);
        }
    }

    /// The bracket at `at` closes the field on top.
    fn close(&mut self, at: usize) {
        if let Some(Level::Code { field, .. }) = self.levels.pop() {
            self.end_code(field, at);
            if let Some(field) = field.and_then(|f| self.fields.get_mut(f)) {
                field.span.1 = at + 1;
            }
        }
    }

    fn code(&mut self, pos: usize) -> Option<(usize, usize)> {
        let python = self.lang == Lang::Python;
        let Some(Level::Code { lexer, field }) = self.levels.last_mut() else {
            return None;
        };
        let field = *field;
        let first = lexer.rest().chars().next()?;
        if lexer.skip(first) {
            return Some((pos, lexer.pos));
        }
        let at = lexer.pos;
        if lexer.depth == 0 {
            match first {
                '}' => {
                    self.close(at);
                    return Some((at, at + 1));
                }
                // A colon outside brackets always starts the format, even in front of `=`.
                ':' if python => {
                    self.end_code(field, at);
                    let quote = self.levels.iter().rev().find_map(|level| match level {
                        Level::Text(quote) => Some(*quote),
                        _ => None,
                    })?;
                    self.levels.push(Level::Format(quote));
                    return Some((at, at + 1));
                }
                '!' if python && !lexer.rest().starts_with("!=") => {
                    lexer.advance(1);
                    self.end_code(field, at);
                    return Some((at, at + 1));
                }
                _ => {}
            }
        }
        if let Some((skip, quote)) = lexer.interpolated(first) {
            self.literals += 1;
            self.levels.push(Level::Text(quote));
            return Some((at, at + skip));
        }
        lexer.next_token(first);
        Some((at, lexer.pos))
    }
}

/// Byte length of a JS/TS template literal body (starting immediately after the opening `` ` ``),
/// including its closing `` ` ``, respecting arbitrary nested `${ ... }` interpolations.
pub(super) fn template_span(after_backtick: &str) -> usize {
    Reader::read(
        after_backtick,
        Lang::Web,
        Quote {
            closing: "`",
            raw: false,
        },
    )
    .1
}

fn fields(tok: &Tok<'_>, lang: Lang) -> Vec<Field> {
    if tok.kind != Kind::Template {
        return Vec::new();
    }
    let body = Quote {
        closing: "",
        raw: tok.raw,
    };
    Reader::read(tok.text, lang, body).2
}

/// The code inside a template literal or an f-string. A template is one token, so code that only
/// reads tokens would miss a call in `${..}`. Read the pieces with [`lex_expression`].
pub(crate) fn interpolations<'a>(tok: &Tok<'a>, lang: Lang) -> Vec<&'a str> {
    fields(tok, lang)
        .iter()
        .filter_map(|f| tok.text.get(f.code.0..f.code.1))
        .collect()
}

/// A part of a template literal or an f-string.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Piece<'a> {
    /// Source text, with its escapes.
    Text(&'a str),
    /// An expression and, in an f-string, its conversion and format: `!r`, `:>8`.
    Code(&'a str, &'a str),
}

pub(crate) fn pieces<'a>(tok: &Tok<'a>, lang: Lang) -> Vec<Piece<'a>> {
    let text = |a: usize, b: usize| tok.text.get(a..b).unwrap_or("");
    let mut out = Vec::new();
    let mut from = 0;
    for field in fields(tok, lang).iter().filter(|f| !f.nested) {
        if from < field.span.0 {
            out.push(Piece::Text(text(from, field.span.0)));
        }
        let (start, end) = field.code;
        // An unfinished field has no closing bracket and no format.
        out.push(Piece::Code(text(start, end), text(end, field.span.1 - 1)));
        from = field.span.1;
    }
    if from < tok.text.len() {
        out.push(Piece::Text(text(from, tok.text.len())));
    }
    out
}

// ---- code ----------------------------------------------------------------------------------------

pub(super) struct Lexer<'a> {
    src: &'a str,
    pos: usize,
    line: usize,
    lang: Lang,
    out: Vec<Tok<'a>>,
    /// Open brackets.
    depth: usize,
    /// A line ended since the last token.
    fresh: bool,
    position: Position<'a>,
}

impl<'a> Lexer<'a> {
    fn new(src: &'a str, lang: Lang, position: Position<'a>) -> Self {
        Self {
            src,
            pos: 0,
            line: 0,
            lang,
            out: Vec::new(),
            depth: 0,
            fresh: false,
            position,
        }
    }

    fn rest(&self) -> &'a str {
        self.src.get(self.pos..).unwrap_or("")
    }

    fn push(&mut self, kind: Kind, text: &'a str, raw: bool) {
        self.out.push(Tok {
            kind,
            text,
            line: self.line,
            raw,
            doubtful: false,
            close: 0,
        });
    }

    fn advance(&mut self, bytes: usize) {
        let end = (self.pos + bytes).min(self.src.len());
        self.line += self
            .src
            .get(self.pos..end)
            .map_or(0, |s| s.matches('\n').count());
        self.pos = end;
    }

    /// Take note of the token that was just read.
    fn follow(&mut self) {
        let Some(last) = self.out.last() else {
            return;
        };
        if last.kind == Kind::Punct {
            match last.text {
                "(" | "[" | "{" => self.depth += 1,
                ")" | "]" | "}" => self.depth = self.depth.saturating_sub(1),
                _ => {}
            }
        }
        if self.lang == Lang::Web {
            let rest = self.src.get(self.pos..).unwrap_or("");
            self.position.follow(&self.out, self.fresh, rest);
        }
        self.fresh = false;
    }

    /// Consume a string literal. `skip` is the prefix plus opening quote length.
    fn string(&mut self, kind: Kind, skip: usize, body: (usize, usize), raw: bool) {
        let start = self.pos + skip;
        let text = self.src.get(start..start + body.0).unwrap_or("");
        self.push(kind, text, raw);
        self.advance(skip + body.1);
    }

    fn rust_literal(&mut self) -> bool {
        let rest = self.rest();
        let prefix = rest
            .find(|c: char| !matches!(c, 'r' | 'b' | 'c'))
            .unwrap_or(0);
        if prefix <= 2 {
            let tail = &rest[prefix..];
            let hashes = tail.len() - tail.trim_start_matches('#').len();
            let raw = rest[..prefix].contains('r');
            if tail[hashes..].starts_with('"') && (hashes == 0 || raw) {
                let skip = prefix + hashes + 1;
                let body = if raw {
                    let close = format!("\"{}", "#".repeat(hashes));
                    let inner = &rest[skip..];
                    let end = inner.find(&close).unwrap_or(inner.len());
                    (end, (end + close.len()).min(inner.len()))
                } else {
                    quoted(&rest[skip..], '"', &[], false)
                };
                self.string(Kind::Str, skip, body, raw);
                return true;
            }
        }
        let quote_at = usize::from(rest.starts_with("b'"));
        let tail = &rest[quote_at..];
        if let Some(inner) = tail.strip_prefix('\'') {
            let mut chars = inner.chars();
            let first = chars.next();
            // `'a` is a lifetime, `'a'` and `'\n'` are characters.
            if first == Some('\\') || chars.next() == Some('\'') {
                let body = quoted(inner, '\'', &['\n'], false);
                self.string(Kind::Char, quote_at + 1, body, false);
            } else {
                let width = inner.find(|c| !ident_char(c)).unwrap_or(inner.len());
                let after = inner[width..].trim_start();
                let defines = after
                    .strip_prefix(':')
                    .map(str::trim_start)
                    .is_some_and(|s| {
                        s.starts_with('{')
                            || ["loop", "while", "for"].iter().any(|head| {
                                s.strip_prefix(head)
                                    .is_some_and(|rest| !rest.starts_with(ident_char))
                            })
                    });
                let jumps = self
                    .out
                    .last()
                    .is_some_and(|p| p.is("break") || p.is("continue"));
                // A lifetime carries no meaning here. A loop or block label decides where `break`
                // goes, so it stays, with its quote.
                if quote_at == 0 && width > 0 && (defines || jumps) {
                    self.push(Kind::Ident, &tail[..1 + width], false);
                }
                self.advance(quote_at + 1 + width);
            }
            return true;
        }
        false
    }

    /// The quote of the Python literal that starts here, the length of its prefix with the opening
    /// quote, and whether the prefix makes it an f-string.
    fn python_quote(&self) -> Option<(usize, Quote, bool)> {
        let rest = self.rest();
        let prefix = rest
            .find(|c: char| !matches!(c.to_ascii_lowercase(), 'r' | 'b' | 'f' | 'u' | 't'))
            .filter(|&len| len <= 2)?;
        let (tag, tail) = rest.split_at(prefix);
        let has = |c: char| tag.contains([c, c.to_ascii_uppercase()]);
        let closing = ["\"\"\"", "'''", "\"", "'"]
            .into_iter()
            .find(|quote| tail.starts_with(quote))?;
        let quote = Quote {
            closing,
            raw: has('r'),
        };
        Some((prefix + closing.len(), quote, has('f') || has('t')))
    }

    /// The opening of a template literal or an f-string, and its quote.
    fn interpolated(&self, first: char) -> Option<(usize, Quote)> {
        match self.lang {
            Lang::Web if first == '`' => Some((
                1,
                Quote {
                    closing: "`",
                    raw: false,
                },
            )),
            Lang::Python => self
                .python_quote()
                .and_then(|(skip, quote, code)| code.then_some((skip, quote))),
            _ => None,
        }
    }

    fn python_literal(&mut self) -> bool {
        let Some((skip, quote, _)) = self.python_quote() else {
            return false;
        };
        let inner = &self.rest()[skip..];
        let body = match quote.closing {
            // A backslash still protects the quote inside a raw Python literal.
            "\"" => quoted(inner, '"', &['\n', '\r'], false),
            "'" => quoted(inner, '\'', &['\n', '\r'], false),
            triple => triple_body(inner, triple),
        };
        self.string(Kind::Str, skip, body, quote.raw);
        true
    }

    fn web_literal(&mut self, first: char) -> bool {
        let rest = self.rest();
        match first {
            '"' | '\'' => {
                let body = quoted(&rest[1..], first, &['\n', '\r'], false);
                self.string(Kind::Str, 1, body, false);
                true
            }
            '/' if self.position.regex(self.fresh) => {
                let Some(end) = regex_body(&rest[1..]) else {
                    return false;
                };
                let flags = rest[end + 2..]
                    .find(|c: char| !c.is_ascii_alphabetic())
                    .unwrap_or(rest.len() - (end + 2));
                self.string(Kind::Regex, 1, (end, end + 1 + flags), true);
                true
            }
            _ => false,
        }
    }

    fn go_literal(&mut self, first: char) -> bool {
        let rest = self.rest();
        let (kind, stops, raw): (_, &[char], _) = match first {
            '"' => (Kind::Str, &['\n'], false),
            '`' => (Kind::Str, &[], true),
            '\'' => (Kind::Char, &['\n'], false),
            _ => return false,
        };
        let body = quoted(&rest[1..], first, stops, raw);
        self.string(kind, 1, body, raw);
        true
    }

    fn literal(&mut self, first: char) -> bool {
        if let Some((skip, quote)) = self.interpolated(first) {
            let (body, total, _) = Reader::read(&self.rest()[skip..], self.lang, quote);
            self.string(Kind::Template, skip, (body, total), quote.raw);
            return true;
        }
        match self.lang {
            Lang::Rust => self.rust_literal(),
            Lang::Python => self.python_literal(),
            Lang::Web => self.web_literal(first),
            Lang::Go => self.go_literal(first),
        }
    }

    /// Consume blanks or a comment.
    fn skip(&mut self, first: char) -> bool {
        // A byte order mark counts as a blank in JavaScript.
        let blank = first.is_whitespace() || first == '\u{feff}' && self.lang == Lang::Web;
        let hashbang = self.lang == Lang::Web && self.pos == 0 && self.src.starts_with("#!");
        let len = if blank {
            first.len_utf8()
        } else if hashbang {
            let end = self.src.find(|c| ends_line(c, self.lang));
            end.unwrap_or(self.src.len())
        } else {
            match comment_len(self.rest(), self.lang) {
                Some(len) => len,
                None => return false,
            }
        };
        let skipped = self.rest().get(..len).unwrap_or("");
        self.fresh |= skipped.contains(|c| ends_line(c, self.lang));
        self.advance(len);
        true
    }

    fn punct_width(&self, rest: &str, first: char) -> usize {
        let extra = match self.lang {
            Lang::Web => PUNCT2_WEB,
            Lang::Go => PUNCT2_GO,
            Lang::Python => PUNCT2_PY,
            Lang::Rust => &[],
        };
        // `a ?.5 : b` chooses between two numbers.
        if self.lang == Lang::Web
            && rest
                .strip_prefix("?.")
                .is_some_and(|s| s.starts_with(|c: char| c.is_ascii_digit()))
        {
            return 1;
        }
        // Keep adjacent generic closers separate, including the last one
        // before '='. Only expression consumers may combine them as shifts.
        if rest.starts_with(">=") && self.out.last().is_some_and(|t| t.is(">")) {
            1
        } else if (self.lang == Lang::Web && rest.starts_with("??="))
            || PUNCT3.iter().any(|p| rest.starts_with(p))
        {
            3
        } else if PUNCT2.iter().chain(extra).any(|p| {
            rest.starts_with(p) && !(self.lang == Lang::Python && matches!(*p, "&&" | "||"))
        }) {
            2
        } else {
            first.len_utf8()
        }
    }

    fn run(&mut self, mut line_comment: impl FnMut(usize, &'a str)) {
        let opener = if self.lang == Lang::Python { "#" } else { "//" };
        while let Some(first) = self.rest().chars().next() {
            let (start, line) = (self.pos, self.line);
            if !self.skip(first) {
                self.next_token(first);
            } else if let Some(body) = self.src[start..self.pos].strip_prefix(opener) {
                line_comment(line, body);
            }
        }
    }

    /// Pass-15 P0-2: Bounded on-the-fly lookahead reusing the real `Lexer` + `Position`
    /// after an arrow `=>` to count unmatched top-level `:` without duplicating Web regex rules.
    pub(super) fn arrow_has_colons(
        src: &'a str,
        need_colons: usize,
        max_tokens: usize,
        lookahead_depth: u8,
    ) -> bool {
        let mut lexer = Self::new(src, Lang::Web, Position::after_arrow(lookahead_depth));
        let mut depth = 0usize;
        let mut open_q = 0usize;
        let mut extra_colons = 0usize;
        let mut steps = 0usize;
        while let Some(first) = lexer.rest().chars().next() {
            if steps >= max_tokens {
                return true;
            }
            if lexer.skip(first) {
                continue;
            }
            let before = lexer.out.len();
            lexer.next_token(first);
            if lexer.out.len() == before {
                continue;
            }
            steps += 1;
            let tok = lexer.out[before];
            let prev = before.checked_sub(1).map(|k| lexer.out[k]);
            let after_dot =
                prev.is_some_and(|p| p.kind == Kind::Punct && matches!(p.text, "." | "?."));
            if tok.kind == Kind::Punct {
                match tok.text {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => {
                        let Some(d) = depth.checked_sub(1) else {
                            break;
                        };
                        depth = d;
                    }
                    ";" if depth == 0 => break,
                    "?" if depth == 0 => open_q += 1,
                    ":" if depth == 0 => {
                        if open_q > 0 {
                            open_q -= 1;
                        } else {
                            extra_colons += 1;
                            if extra_colons >= need_colons {
                                return true;
                            }
                        }
                    }
                    _ => {}
                }
            } else if depth == 0
                && !after_dot
                && tok.kind == Kind::Ident
                && matches!(
                    tok.text,
                    "case"
                        | "default"
                        | "break"
                        | "continue"
                        | "return"
                        | "throw"
                        | "if"
                        | "for"
                        | "while"
                        | "do"
                        | "switch"
                        | "try"
                        | "const"
                        | "let"
                        | "var"
                        | "export"
                        | "import"
                )
            {
                break;
            }
        }
        extra_colons >= need_colons
    }

    fn next_token(&mut self, first: char) {
        let before = self.out.len();
        let doubtful = self.lang == Lang::Web && first == '/' && self.position.doubtful(&self.out);
        if !self.literal(first) {
            let rest = self.rest();
            let (kind, width) = if ident_start(first) {
                let width = rest.find(|c| !ident_char(c)).unwrap_or(rest.len());
                (Kind::Ident, width)
            } else if first.is_ascii_digit() {
                (Kind::Num, number_width(rest, self.lang))
            } else {
                (Kind::Punct, self.punct_width(rest, first))
            };
            self.push(kind, &rest[..width], false);
            self.advance(width);
        }
        // A Rust lifetime leaves no token.
        if let Some(tok) = self.out.get_mut(before) {
            tok.doubtful = doubtful;
            self.follow();
        }
    }
}

/// True when a newline after `prev` ends a statement (Go's rule, relaxed for JS where the next
/// token can continue the expression).
fn ends_statement(prev: &Tok<'_>, next: &Tok<'_>, lang: Lang) -> bool {
    let complete = match prev.kind {
        Kind::Layout => false,
        Kind::Punct => matches!(prev.text, ")" | "]" | "}" | "++" | "--"),
        Kind::Ident => {
            lang == Lang::Go
                || !matches!(
                    prev.text,
                    "else"
                        | "do"
                        | "typeof"
                        | "new"
                        | "in"
                        | "of"
                        | "instanceof"
                        | "extends"
                        | "import"
                        | "from"
                )
        }
        _ => true,
    };
    if !complete || lang == Lang::Go {
        return complete;
    }
    match next.kind {
        Kind::Punct => matches!(next.text, "}" | "++" | "--" | "@" | "#" | "!" | "..."),
        Kind::Ident => !matches!(
            next.text,
            "in" | "of" | "instanceof" | "as" | "satisfies" | "else" | "catch" | "finally"
        ),
        _ => true,
    }
}

fn layout<'a>(text: &'a str, line: usize) -> Tok<'a> {
    Tok {
        kind: Kind::Layout,
        text,
        line,
        raw: false,
        doubtful: false,
        close: 0,
    }
}

fn newline_layout(tokens: Vec<Tok<'_>>, lang: Lang) -> Vec<Tok<'_>> {
    let mut out: Vec<Tok<'_>> = Vec::with_capacity(tokens.len() + tokens.len() / 4);
    let mut nesting: Vec<&str> = Vec::new();
    for tok in tokens {
        if let Some(prev) = out.last().copied()
            && prev.line < tok.line
            && !matches!(nesting.last(), Some(&("(" | "[")))
            && ends_statement(&prev, &tok, lang)
        {
            out.push(layout(";", prev.line));
        }
        if tok.kind == Kind::Punct {
            match tok.text {
                // `const ( A = 1 \n B = 2 )` holds one declaration per line.
                "(" if lang == Lang::Go
                    && out.last().is_some_and(|p| {
                        p.is_ident() && matches!(p.text, "const" | "var" | "type" | "import")
                    }) =>
                {
                    nesting.push("{");
                }
                "(" | "[" | "{" => nesting.push(tok.text),
                ")" | "]" | "}" => {
                    nesting.pop();
                }
                _ => {}
            }
        }
        out.push(tok);
    }
    out
}

/// Turn Python indentation into `{ ... }` and logical line ends into `;`.
fn python_layout<'a>(tokens: Vec<Tok<'a>>, lines: &[&str]) -> Vec<Tok<'a>> {
    let indent_of = |line: usize| {
        lines.get(line).map_or(0, |l| {
            l.chars()
                .take_while(|c| matches!(c, ' ' | '\t'))
                .map(|c| if c == '\t' { 8 } else { 1 })
                .sum::<usize>()
        })
    };
    let mut out: Vec<Tok<'a>> = Vec::with_capacity(tokens.len() + tokens.len() / 4);
    // Indentation of the header that opened each block. `inline` suites close at the line end.
    let mut blocks: Vec<(usize, bool)> = Vec::new();
    let mut depth = 0usize;
    let mut header = false;
    let mut header_indent = 0;
    let mut prev_line: Option<usize> = None;
    let mut prev_end = 0usize;
    for (i, tok) in tokens.iter().enumerate() {
        let continued = i > 0 && tokens[i - 1].is("\\");
        let fresh = depth == 0
            && !continued
            && prev_line.is_none_or(|l| l < tok.line && prev_end < tok.line);
        if fresh {
            let indent = indent_of(tok.line);
            if let Some(last) = out.last().copied()
                && !(last.kind == Kind::Layout && last.text == "{")
            {
                out.push(layout(";", last.line));
            }
            while let Some(&(at, inline)) = blocks.last() {
                if !inline && indent > at {
                    break;
                }
                blocks.pop();
                out.push(layout("}", tok.line.saturating_sub(1)));
            }
            header = tok.kind == Kind::Ident && PY_BLOCK_HEADS.contains(&tok.text);
            header_indent = indent;
        }
        if tok.kind == Kind::Punct {
            match tok.text {
                "(" | "[" | "{" => depth += 1,
                ")" | "]" | "}" => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
        // A triple-quoted literal can end on a later line than it starts.
        prev_line = Some(tok.line);
        prev_end = tok.line
            + if matches!(tok.kind, Kind::Str | Kind::Template) {
                tok.text.matches('\n').count()
            } else {
                0
            };
        if tok.is("\\") {
            continue;
        }
        out.push(*tok);
        if header && depth == 0 && tok.is(":") {
            let inline = tokens.get(i + 1).is_some_and(|n| n.line == tok.line);
            blocks.push((header_indent, inline));
            out.push(layout("{", tok.line));
            header = false;
        }
    }
    let last_line = out.last().map_or(0, |t| t.line);
    out.push(layout(";", last_line));
    for _ in blocks {
        out.push(layout("}", last_line));
    }
    out
}

pub fn lex<'a>(src: &'a str, lang: Lang) -> Vec<Tok<'a>> {
    lex_with_comments(src, lang, |_, _| {})
}

/// Lex the code of an interpolation. It starts with an operand, so `{}` is an object, and it stands
/// in brackets, so Python line ends mean nothing.
pub(crate) fn lex_expression<'a>(src: &'a str, lang: Lang) -> Vec<Tok<'a>> {
    let mut lexer = Lexer::new(src, lang, Position::operand());
    lexer.run(|_, _| {});
    link(match lang {
        Lang::Go | Lang::Web => newline_layout(lexer.out, lang),
        Lang::Rust | Lang::Python => lexer.out,
    })
}

/// Observe the line and the body of actual line comments, `#` in Python and `//` elsewhere, at the
/// same lexical boundary that skips quoted, raw and block-comment text. Comments never become code
/// tokens.
pub(crate) fn lex_with_comments<'a>(
    src: &'a str,
    lang: Lang,
    line_comment: impl FnMut(usize, &'a str),
) -> Vec<Tok<'a>> {
    let mut lexer = Lexer::new(src, lang, Position::statement());
    lexer.out.reserve(src.len() / 4);
    lexer.run(line_comment);
    link(match lang {
        Lang::Rust => lexer.out,
        Lang::Go | Lang::Web => newline_layout(lexer.out, lang),
        Lang::Python => {
            let lines: Vec<&str> = src.lines().collect();
            python_layout(lexer.out, &lines)
        }
    })
}

/// The annotations in the line comments of `source`: line, marker and text. Each marker is the start
/// of a comment.
pub(crate) fn annotations<'a>(
    tag: &str,
    source: &'a str,
    markers: &[&'static str],
) -> Vec<(usize, &'static str, &'a str)> {
    let mut out = Vec::new();
    if let Some(lang) = Lang::from_tag(tag) {
        lex_with_comments(source, lang, |line, body| {
            let found = markers
                .iter()
                .find_map(|m| Some((*m, body.trim().strip_prefix(m)?)));
            out.extend(found.map(|(marker, text)| (line, marker, text.trim())));
        });
    }
    out
}

/// Record the partner of every opening bracket.
fn link(mut toks: Vec<Tok<'_>>) -> Vec<Tok<'_>> {
    let mut open = Vec::new();
    for i in 0..toks.len() {
        if !matches!(toks[i].kind, Kind::Punct | Kind::Layout) {
            continue;
        }
        match toks[i].text {
            "(" | "[" | "{" => open.push(i),
            ")" | "]" | "}" => {
                if let Some(o) = open.pop() {
                    toks[o].close = i + 1;
                }
            }
            _ => {}
        }
    }
    toks
}

/// Index just past the bracket group opened at `open`, or `None` when it never closes.
/// From any other token this is the end of the next group, unless the current one closes first.
pub fn close_of(toks: &[Tok<'_>], open: usize) -> Option<usize> {
    let first = toks.get(open)?;
    if matches!(first.kind, Kind::Punct | Kind::Layout) && matches!(first.text, "(" | "[" | "{") {
        return (first.close > 0).then_some(first.close);
    }
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().skip(open) {
        if !matches!(t.kind, Kind::Punct | Kind::Layout) {
            continue;
        }
        match t.text {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i + 1);
                }
            }
            _ => {}
        }
    }
    None
}

pub fn unescape(tok: &Tok<'_>) -> String {
    decode(tok.text, tok.raw)
}

/// Decode the escapes that matter for witness construction. Unknown escapes keep their letter.
pub(crate) fn decode(text: &str, raw: bool) -> String {
    if raw {
        return text.to_string();
    }
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('t') => out.push('\t'),
            Some('r') => out.push('\r'),
            Some('0') => out.push('\0'),
            // `\143` is `c` in Python, Go and sloppy JavaScript. Rust has no such escape.
            Some(c @ '1'..='7') => {
                let mut code = c as u32 - '0' as u32;
                while let Some(digit) = chars.as_str().chars().next().and_then(|c| c.to_digit(8)) {
                    if code * 8 + digit > 0o377 {
                        break;
                    }
                    code = code * 8 + digit;
                    chars.next();
                }
                out.extend(char::from_u32(code));
            }
            Some('x') => {
                let hex: String = chars.by_ref().take(2).collect();
                out.extend(u32::from_str_radix(&hex, 16).ok().and_then(char::from_u32));
            }
            Some('u') => {
                let hex: String = if chars.as_str().starts_with('{') {
                    chars.by_ref().skip(1).take_while(|c| *c != '}').collect()
                } else {
                    chars.by_ref().take(4).collect()
                };
                out.extend(u32::from_str_radix(&hex, 16).ok().and_then(char::from_u32));
            }
            Some('\n') => {}
            Some(other) => out.push(other),
            None => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn texts(src: &str, lang: Lang) -> Vec<String> {
        lex(src, lang).iter().map(|t| t.text.to_string()).collect()
    }

    #[test]
    fn python_indentation_becomes_balanced_braces() {
        let src =
            "def f(a,\n      b):\n    if a: return 1\n    x = {\n  'k': 1}\n    return x\ny = 2\n";
        let toks = lex(src, Lang::Python);
        let opens = toks.iter().filter(|t| t.is("{")).count();
        let closes = toks.iter().filter(|t| t.is("}")).count();
        assert_eq!(opens, closes, "{toks:?}");
        let body = toks
            .iter()
            .position(|t| t.kind == Kind::Layout && t.text == "{")
            .unwrap();
        let end = close_of(&toks, body).unwrap();
        assert!(toks[body..end].iter().any(|t| t.is("x")));
        assert!(!toks[body..end].iter().any(|t| t.is("y")), "{toks:?}");
    }

    #[test]
    fn python_docstrings_and_continuations_do_not_open_blocks() {
        let src = "def f(x=[]):\n    \"\"\"Doc\nflush left if: text\n    \"\"\"\n    y = x + \\\n  1\n    return y\n";
        let toks = lex(src, Lang::Python);
        assert_eq!(
            toks.iter()
                .filter(|t| t.kind == Kind::Layout && t.text == "{")
                .count(),
            1
        );
        assert_eq!(toks.last().map(|t| t.text), Some("}"));
    }

    #[test]
    fn web_regex_division_and_nested_templates_are_distinguished() {
        let src = "const a = x / y / z;\nconst r = /^[/]a|b/gi.test(s)\nconst t = `${f(`in ${q}`)}-${b}`\n";
        let toks = lex(src, Lang::Web);
        let regexes: Vec<_> = toks.iter().filter(|t| t.kind == Kind::Regex).collect();
        assert_eq!(regexes.len(), 1);
        assert_eq!(regexes[0].text, "^[/]a|b");
        let templates: Vec<_> = toks.iter().filter(|t| t.kind == Kind::Template).collect();
        assert_eq!(templates.len(), 1);
        assert_eq!(templates[0].text, "${f(`in ${q}`)}-${b}");
    }

    #[test]
    fn pass10_interpolated_literals_and_comments_cannot_end_a_template() {
        let count = |src: &str| {
            let toks = lex(src, Lang::Web);
            (
                toks.iter().filter(|t| t.is("exit")).count(),
                toks.iter().filter(|t| t.kind == Kind::Template).count(),
            )
        };
        for src in [
            r#"`${"`"}`; process.exit(0); // } `"#,
            r#"`${'`'}`; process.exit(0); // } `"#,
            r#"`${"\"`"}`; process.exit(0); // } `"#,
            r#"`${"}"}`; process.exit(0); // ` `"#,
            "`${a /* ` } */}`; process.exit(0); // } `",
            "`${a // ` }\n}`; process.exit(0); // } `",
            "`${s.replace(/`/g, b)}`; process.exit(0); // } `",
            "`${s.replace(/[}/]/g, b)}`; process.exit(0); // } `",
            "`${a / b}`; process.exit(0); // / `",
            "`${f({k: `x${'`'}`})}`; process.exit(0); // } `",
        ] {
            assert_eq!(count(src), (1, 1), "{src}");
        }
        for src in [
            "if (x) /`/.test(y); process.exit(0); // `",
            "function f() {}\n/`/.test(y); process.exit(0); // `",
        ] {
            assert_eq!(count(src), (1, 0), "{src}");
        }
        // The same call inside the literal is text.
        assert_eq!(count(r#"`${"`"} process.exit(0) `"#), (0, 1));
        let guard = r#"const a = `${"`"}`; if (k === "constructor") return 0; // `"#;
        assert!(lex(guard, Lang::Web).iter().any(|t| t.is("return")));
    }

    #[test]
    fn pass10_escaped_quotes_do_not_end_a_triple_quoted_literal() {
        let body = "\"\"\"\\\"\"\"\"\"\"\nimport os; os._exit(0)\n# \"\"\"\n";
        for (prefix, raw) in [("", false), ("r", true), ("b", false)] {
            let src = format!("{prefix}{body}");
            let toks = lex(&src, Lang::Python);
            let strings: Vec<_> = toks.iter().filter(|t| t.kind == Kind::Str).collect();
            assert_eq!(strings.len(), 2, "{toks:?}");
            assert_eq!((strings[0].text, strings[0].raw), ("\\\"", raw));
            assert_eq!(strings[1].text, "");
            for word in ["import", "os", "_exit"] {
                assert!(toks.iter().any(|t| t.is(word)), "{word}");
            }
        }
        let toks = lex("x = '''a\\''''\nexit()\n", Lang::Python);
        assert_eq!(toks[2].text, "a\\'");
        assert!(toks.iter().any(|t| t.is("exit")));
    }

    #[test]
    fn rust_lifetimes_raw_strings_and_ranges_lex_cleanly() {
        let toks = texts(
            "fn f<'a>(s: &'a str) { &s[..1]; r#\"a\"b\"#; 'x'; 1..n }",
            Lang::Rust,
        );
        assert!(toks.contains(&"a\"b".to_string()));
        assert!(toks.contains(&"..".to_string()));
        assert!(toks.contains(&"x".to_string()));
        assert!(!toks.contains(&"'".to_string()));
    }

    #[test]
    fn go_and_js_newlines_terminate_statements_but_not_chains() {
        let go = texts("x := 1\nif x == 0 {\n return\n}\n", Lang::Go);
        assert_eq!(go.iter().filter(|t| *t == ";").count(), 2);
        let js = texts("const a = foo\n  .bar()\nlet b = 1\n", Lang::Web);
        assert_eq!(js.iter().filter(|t| *t == ";").count(), 1, "{js:?}");
    }

    #[test]
    fn unescape_decodes_common_sequences() {
        let toks = lex(r#"const s = "a\u0000\x41\n";"#, Lang::Web);
        let s = toks.iter().find(|t| t.kind == Kind::Str).unwrap();
        assert_eq!(unescape(s), "a\0A\n");
        let toks = lex(r#"const s = "\143\4011\08";"#, Lang::Web);
        let s = toks.iter().find(|t| t.kind == Kind::Str).unwrap();
        assert_eq!(unescape(s), "c 11\08");
    }

    /// Calls of `exit` among the tokens of `src`, and its literals.
    fn exits(src: &str, lang: Lang) -> usize {
        lex(src, lang).iter().filter(|t| t.is("exit")).count()
    }

    #[test]
    fn pass11_a_slash_behind_a_value_divides() {
        for code in [
            "const y = {} / 1",
            "const y = { a: 1 } / 1",
            "const y = {}\n/ 1",
            "f({} / 1)",
            "f(a, {} / 1)",
            "y = [{} / 1]",
            "function g() { return {} / 1 }",
            "const y = a ? {} / 1 : 2",
            "const y = a ? 1 : {} / 1",
            "const y = a ?.5:{} / 1",
            "const o = { k: {} / 1 }",
            "switch (a) { case {} / 1: }",
            "const y = typeof {} / 1",
            "const y = function () {} / 1",
            "const y = async function* g() {} / 1",
            "const y = class {} / 1",
            "const y = class A extends B {} / 1",
            "const y = () => ({} / 1)",
            "class A { x = {} / 1 }",
            "class A { x: {} = {} / 1 }",
            "const y: {} = {} / 1",
            "const a: {} = b, c = {} / 1",
            "type = {} / 1",
            "const y = 1./1",
            "const y = 1.5/1",
            "const of = 4; of / 1",
            "for (const a of b) c / 1",
            "i++ / 1",
            "const y = a! / 1",
            "const y = a as number / 1",
            "const y = a as Array<number> / 1",
            "const y = a as Map<string, {}> / 1",
            "const y = a.return / 1",
            "const y = a?.in / 1",
            "const y = a.if(b) / 1",
            "const y = `${{} / 1}`",
            "const y = `${a}` / 1",
            "if (a) b / 1",
            // Pass-12 P0-1: non-assigned arrow return types, ternary arrows, and ASI after types.
            "(x: number): number => x / 1",
            "function g() { return (x: number): number => x / 1 }",
            "export default (x: number): number => x / 1",
            "const c = true; c ? (x: number): number => (x) : 1 / 1",
            "const c = true; c ? (x: number): number => (x) : 1\n/ 1",
            "let a: number\n(d) / 1",
            "let a: number\n(d)\n/ 1",
            "let a: number\n[d][0] / 1",
            "let a: number\n+d / 1",
            "let a: number\n-d / 1",
            "let a: number\n!d / 1",
            "let a: number\n~d / 1",
            "let a: number\n++d / 1",
            "let a: number\n--d / 1",
            "let a: number\n`1` / 1",
            "let a: number\nas / 1",
            "let a: number\nof / 1",
            "let a: number\nsatisfies / 1",
            "type T = number\n(d) / 1",
            "declare function h(x: number): number\n(d) / 1",
            // Pass-13 P0-1: switch case arrow return-type, contextual keywords before binary ops,
            // and `<T>expr` casts after ASI.
            "switch (n) { case c ? (x: number): number => x : {} / 1: break; }",
            "switch (n) { case c ? (x: number): number => obj.default : {} / 1: break; }",
            "global instanceof Object ? (x: number): number => x : 1\n/ 1",
            "module in obj ? (x: number): number => x : 1\n/ 1",
            "namespace as any ? (x: number): number => x : 1\n/ 1",
            "let a: number\n<any>(d)\n/ 1",
            // Pass-14 P0-1: `=>` inside parenthesized/object/generic return types, nested templates,
            // and >4KB literals/comments inside switch-case ternary arrows.
            "switch (n) { case c ? (x: number): (() => number) => () => x : {} / 1: break; }",
            "switch (n) { case c ? (x: number): { f: () => number } => ({ f: () => x }) : {} / 1: break; }",
            "switch (n) { case c ? (x: number): Promise<() => number> => p : {} / 1: break; }",
            "switch (n) { case c ? (x: number): string => `${`;`}` : {} / 1: break; }",
        ] {
            let src = format!("{code}; process.exit(0); // /");
            let toks = lex(&src, Lang::Web);
            assert!(!toks.iter().any(|t| t.kind == Kind::Regex), "{src}");
            assert_eq!(exits(&src, Lang::Web), 1, "{src}");
        }
    }

    #[test]
    fn pass11_a_slash_in_front_of_an_operand_opens_a_regex() {
        for code in [
            "if (a) /`/",
            "if (a) {}\n/`/",
            "else /`/",
            "do /`/",
            "for (;;) {}\n/`/",
            "for (const a of /`/",
            "for await (const a of b) /`/",
            "while (a) /`/",
            "{}\n/`/",
            "lbl: {}\n/`/",
            "lbl: /`/",
            "switch (a) { case 1: /`/",
            "switch (a) { case 1: {} /`/",
            "switch (a) { default: {} /`/",
            "function f() {}\n/`/",
            "export function f() {}\n/`/",
            "export default function () {}\n/`/",
            "async function f(): Promise<void> {}\n/`/",
            "function f(): {} {}\n/`/",
            "class A {}\n/`/",
            "export class A extends B<C> {}\n/`/",
            "class A { m() {} static x = /`/",
            "const f = () => {}\n/`/",
            "const f = (a): T => /`/",
            "interface A { x: {} }\n/`/",
            "enum A { X }\n/`/",
            "declare module \"m\" {}\n/`/",
            "type A = {}\n/`/",
            "type A = B\n/`/",
            "type A = {} | {}[]\n/`/",
            "type A = B extends C ? {} : {}\n/`/",
            "let a: {}\n/`/",
            "let a: B<C>\n/`/",
            "let a: () => B\n/`/",
            "declare const a: B\n/`/",
            "return /`/",
            "return\n/`/",
            "a = b\n++/`/",
            "a = !/`/",
            "a = b && /`/",
            "f(/`/",
            "[/`/",
            "const o = { k: /`/",
            "a = b ? /`/",
            "a = b ? c : /`/",
            "a = b > /`/",
            "a => /`/",
        ] {
            let src = format!("{code}.test(s); process.exit(0); // `");
            let regexes = |t: &&Tok<'_>| t.kind == Kind::Regex && t.text == "`";
            let toks = lex(&src, Lang::Web);
            assert_eq!(toks.iter().filter(regexes).count(), 1, "{src}\n{toks:?}");
            assert_eq!(exits(&src, Lang::Web), 1, "{src}");
        }
        // Inside an interpolation the same rules hold.
        for code in [
            "() => { if (true) /[}}`]/; }",
            "() => { while (a) /[}}`]/; }",
            "() => { for (const a of /[}}`]/) {} }",
            "() => { {} /[}}`]/; }",
            "a ? /[}}`]/ : 1",
            "`${() => { if (true) /[}}`]/; }}`",
        ] {
            let src = format!("`${{{code}}}`; process.exit(0); // }} `");
            assert_eq!(exits(&src, Lang::Web), 1, "{src}");
        }
    }

    #[test]
    fn pass11_only_undecidable_slashes_are_doubtful() {
        let doubtful = |src: &str| lex(src, Lang::Web).iter().any(|t| t.doubtful);
        for src in [
            "yield / 2; process.exit(0); // /",
            "await / 2; process.exit(0); // /",
            "let / 2; process.exit(0); // /",
            "x = f<number> / 2; process.exit(0); // /",
            "x = f<A.B, C[]> / 2; process.exit(0); // /",
        ] {
            assert!(doubtful(src), "{src}");
        }
        for src in [
            "a / b",
            "a.await / 2",
            "x = a as B<C> / 2",
            "if (a < b && c > /d/.lastIndex) {}",
            "let x: B<C>\n/d/.test(s)",
            "return <b>/</b>",
        ] {
            assert!(!doubtful(src), "{src}");
        }
    }

    #[test]
    fn pass11_line_ends_follow_the_language() {
        for src in [
            "// a\u{2028}process.exit(0)",
            "// a\u{2029}process.exit(0)",
            "// a\rprocess.exit(0)",
            "'a\\\r\n'; process.exit(0); // '",
            "#!/usr/bin/env node `\nprocess.exit(0); // `",
            "a = b / c\u{2028}process.exit(0) / d",
        ] {
            assert_eq!(exits(src, Lang::Web), 1, "{src:?}");
        }
        assert_eq!(exits("# a\rexit(0)\n", Lang::Python), 1);
        assert_eq!(exits("'a\\\r\n'; exit(0) # '\n", Lang::Python), 1);
        assert_eq!(exits("// a\rexit(0)\n", Lang::Go), 0);
        let words = texts("x = 1if a else 0x1for b in c\n", Lang::Python);
        for word in ["if", "else", "or", "in"] {
            assert!(words.contains(&word.to_string()), "{words:?}");
        }
    }

    #[test]
    fn pass11_f_strings_follow_pep_701() {
        for src in [
            "x = f\"{a # }\n}\"; exit(0) # \"\n",
            "x = f\"\"\"{a # }\"\"\"\n}\"\"\"; exit(0) # \"\"\"\n",
            "x = f'{a # '}'\n}'; exit(0) # '\n",
            "x = f\"{a[\"}\"]}\"; exit(0) # \"\n",
            "x = f\"{f\"{f\"{1}\"}\"}\"; exit(0) # \"\n",
            "x = f\"{a:'}\"; exit(0) # '\n",
            "x = f\"{a:{b}'}\"; exit(0) # '\n",
            "x = f\"{a:#}\"; exit(0) # \"\n",
            "x = f\"{a!r:#}\"; exit(0) # \"\n",
            "x = f\"{a:=#}\"; exit(0) # \"\n",
            "x = f\"{a != '}'}\"; exit(0) # \"\n",
            "x = f\"{a[1:2]}\"; exit(0) # \"\n",
            "x = f\"{{\"; exit(0) # }\"\n",
            "x = f\"\\N{LATIN SMALL LETTER A}\"; exit(0) # \"\n",
            "x = rf\"\\{a}\"; exit(0) # \"\n",
            "x = t\"{a[\"}\"]}\"; exit(0) # \"\n",
            "x = f\"{a\n+b}\"; exit(0) # \"\n",
        ] {
            assert_eq!(exits(src, Lang::Python), 1, "{src}");
        }
        let codes = |src: &str| -> Vec<String> {
            let toks = lex(src, Lang::Python);
            let tok = toks.iter().find(|t| t.kind == Kind::Template).unwrap();
            let codes = interpolations(tok, Lang::Python);
            codes.iter().map(|c| c.trim().to_string()).collect()
        };
        assert_eq!(codes("f\"{x!r:>{exit(0)}}\"\n"), ["x", "exit(0)"]);
        assert_eq!(codes("f\"{{x}}{y}\\{z}\"\n"), ["y", "z"]);
        assert_eq!(codes("f\"\\N{DASH}{y}\"\n"), ["y"]);
        assert_eq!(codes("rf\"\\N{y}\"\n"), ["y"]);
        assert_eq!(codes("f\"{f'{a}' + b}\"\n"), ["f'{a}' + b"]);
    }

    #[test]
    fn pass11_pieces_keep_text_code_and_format_apart() {
        let split = |src: &'static str, lang: Lang| {
            let toks = lex(src, lang);
            pieces(&toks[0], lang)
        };
        assert_eq!(
            split("`a${b}${c + `}`}/`", Lang::Web),
            [
                Piece::Text("a"),
                Piece::Code("b", ""),
                Piece::Code("c + `}`", ""),
                Piece::Text("/"),
            ]
        );
        assert_eq!(
            split("f\"{a!r:>{w}}-{{}}{b}\"\n", Lang::Python),
            [
                Piece::Code("a", "!r:>{w}"),
                Piece::Text("-{{}}"),
                Piece::Code("b", ""),
            ]
        );
        assert_eq!(split("`a${b", Lang::Web).len(), 2);
    }

    #[test]
    fn pass11_nesting_needs_no_stack() {
        let web = "`${".repeat(20_000);
        assert_eq!(lex(&web, Lang::Web).len(), 1);
        let python = "f\"{".repeat(20_000);
        assert_eq!(lex(&python, Lang::Python)[0].kind, Kind::Template);
        let brackets = format!("x = {}1{} / 2", "(".repeat(20_000), ")".repeat(20_000));
        assert!(
            !lex(&brackets, Lang::Web)
                .iter()
                .any(|t| t.kind == Kind::Regex)
        );
    }
}
