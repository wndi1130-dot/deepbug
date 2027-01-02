//! One lexer for Rust, Python, TypeScript/JavaScript and Go that keeps literal bodies.
//!
//! `slicer::tokenize` drops strings because it only needs call names. The proof engine needs the
//! opposite: regex, template and string bodies are the evidence. Python indentation and Go/JS
//! newlines are turned into explicit `{`, `}` and `;` layout tokens, so every later analysis works
//! on a single brace grammar instead of four.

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
const PUNCT2_PY: &[&str] = &[":=", "**", "//"];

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

/// Byte length of `rest` up to and including the unescaped `quote`, or up to the line end when a
/// single-line literal is not terminated. Returns `(body_len, total_len)`.
fn quoted(rest: &str, quote: char, multiline: bool, raw: bool) -> (usize, usize) {
    let mut escaped = false;
    for (i, c) in rest.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if c == '\\' && !raw {
            escaped = true;
        } else if c == quote {
            return (i, i + c.len_utf8());
        } else if c == '\n' && !multiline {
            return (i, i);
        }
    }
    (rest.len(), rest.len())
}

/// JS template body, honouring nested `${ `...` }` expressions iteratively.
fn template_body(rest: &str) -> (usize, usize) {
    let bytes = rest.as_bytes();
    let mut i = 0;
    let mut in_template = true;
    let mut expr_depths: Vec<usize> = Vec::new();
    while i < bytes.len() {
        if in_template {
            match bytes[i] {
                b'\\' => i += 2,
                b'`' => {
                    if expr_depths.is_empty() {
                        return (i, i + 1);
                    }
                    in_template = false;
                    i += 1;
                }
                b'$' if bytes.get(i + 1) == Some(&b'{') => {
                    expr_depths.push(1);
                    in_template = false;
                    i += 2;
                }
                _ => i += 1,
            }
        } else {
            match bytes[i] {
                b'{' => {
                    if let Some(depth) = expr_depths.last_mut() {
                        *depth += 1;
                    }
                    i += 1;
                }
                b'}' => {
                    if let Some(depth) = expr_depths.last_mut() {
                        *depth -= 1;
                        if *depth == 0 {
                            expr_depths.pop();
                            in_template = true;
                        }
                    }
                    i += 1;
                }
                b'`' => {
                    in_template = true;
                    i += 1;
                }
                _ => i += 1,
            }
        }
    }
    (rest.len(), rest.len())
}

fn regex_body(rest: &str) -> Option<usize> {
    let mut escaped = false;
    let mut in_class = false;
    for (i, c) in rest.char_indices() {
        if c == '\n' {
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

fn regex_can_start(prev: Option<&Tok<'_>>) -> bool {
    let Some(p) = prev else {
        return true;
    };
    match p.kind {
        Kind::Ident => matches!(
            p.text,
            "return"
                | "typeof"
                | "case"
                | "in"
                | "of"
                | "void"
                | "throw"
                | "else"
                | "do"
                | "delete"
        ),
        Kind::Punct => !matches!(p.text, ")" | "]" | "}" | "++" | "--"),
        Kind::Layout => true,
        _ => false,
    }
}

struct Lexer<'a> {
    src: &'a str,
    pos: usize,
    line: usize,
    lang: Lang,
    out: Vec<Tok<'a>>,
}

impl<'a> Lexer<'a> {
    fn rest(&self) -> &'a str {
        self.src.get(self.pos..).unwrap_or("")
    }

    fn push(&mut self, kind: Kind, text: &'a str, raw: bool) {
        self.out.push(Tok {
            kind,
            text,
            line: self.line,
            raw,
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
                    quoted(&rest[skip..], '"', true, false)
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
                let body = quoted(inner, '\'', false, false);
                self.string(Kind::Char, quote_at + 1, body, false);
            } else {
                let width = inner.find(|c| !ident_char(c)).unwrap_or(inner.len());
                self.advance(quote_at + 1 + width);
            }
            return true;
        }
        false
    }

    fn python_literal(&mut self) -> bool {
        let rest = self.rest();
        let prefix = rest
            .find(|c: char| !matches!(c.to_ascii_lowercase(), 'r' | 'b' | 'f' | 'u'))
            .unwrap_or(rest.len());
        let tail = &rest[prefix..];
        let Some(quote) = tail.chars().next().filter(|c| matches!(c, '"' | '\'')) else {
            return false;
        };
        if prefix > 2 {
            return false;
        }
        let tag = rest[..prefix].to_ascii_lowercase();
        let raw = tag.contains('r');
        let kind = if tag.contains('f') {
            Kind::Template
        } else {
            Kind::Str
        };
        let triple = if quote == '"' { "\"\"\"" } else { "'''" };
        if let Some(inner) = tail.strip_prefix(triple) {
            let end = inner.find(triple).unwrap_or(inner.len());
            self.string(kind, prefix + 3, (end, (end + 3).min(inner.len())), raw);
        } else {
            // A backslash still protects the quote inside a raw Python literal.
            let body = quoted(&tail[1..], quote, false, false);
            self.string(kind, prefix + 1, body, raw);
        }
        true
    }

    fn web_literal(&mut self, first: char) -> bool {
        let rest = self.rest();
        match first {
            '"' | '\'' => {
                let body = quoted(&rest[1..], first, false, false);
                self.string(Kind::Str, 1, body, false);
                true
            }
            '`' => {
                let body = template_body(&rest[1..]);
                self.string(Kind::Template, 1, body, false);
                true
            }
            '/' if regex_can_start(self.out.last()) => {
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
        let (kind, multiline, raw) = match first {
            '"' => (Kind::Str, false, false),
            '`' => (Kind::Str, true, true),
            '\'' => (Kind::Char, false, false),
            _ => return false,
        };
        let body = quoted(&rest[1..], first, multiline, raw);
        self.string(kind, 1, body, raw);
        true
    }

    fn literal(&mut self, first: char) -> bool {
        match self.lang {
            Lang::Rust => self.rust_literal(),
            Lang::Python => self.python_literal(),
            Lang::Web => self.web_literal(first),
            Lang::Go => self.go_literal(first),
        }
    }

    fn comment(&mut self) -> bool {
        let rest = self.rest();
        let line_end = rest.find('\n').unwrap_or(rest.len());
        if self.lang == Lang::Python {
            if rest.starts_with('#') {
                self.advance(line_end);
                return true;
            }
            return false;
        }
        if rest.starts_with("//") {
            self.advance(line_end);
            return true;
        }
        if !rest.starts_with("/*") {
            return false;
        }
        let mut depth = 0usize;
        let mut i = 0;
        let bytes = rest.as_bytes();
        while i < bytes.len() {
            if bytes[i..].starts_with(b"/*") && (depth == 0 || self.lang == Lang::Rust) {
                depth += 1;
                i += 2;
            } else if bytes[i..].starts_with(b"*/") {
                depth = depth.saturating_sub(1);
                i += 2;
                if depth == 0 {
                    break;
                }
            } else {
                i += 1;
            }
        }
        self.advance(i);
        true
    }

    fn punct_width(&self, rest: &str, first: char) -> usize {
        let extra = match self.lang {
            Lang::Web => PUNCT2_WEB,
            Lang::Go => PUNCT2_GO,
            Lang::Python => PUNCT2_PY,
            Lang::Rust => &[],
        };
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

    fn next_token(&mut self, first: char) {
        if self.literal(first) {
            return;
        }
        let rest = self.rest();
        if ident_start(first) {
            let width = rest.find(|c| !ident_char(c)).unwrap_or(rest.len());
            self.push(Kind::Ident, &rest[..width], false);
            self.advance(width);
        } else if first.is_ascii_digit() {
            let bytes = rest.as_bytes();
            let base_prefix = bytes.len() >= 2
                && bytes[0] == b'0'
                && matches!(bytes[1], b'x' | b'X' | b'b' | b'B' | b'o' | b'O');
            let mut width = 1;
            while width < bytes.len()
                && (bytes[width].is_ascii_alphanumeric()
                    || bytes[width] == b'_'
                    || (!base_prefix
                        && bytes[width] == b'.'
                        && bytes.get(width + 1).is_some_and(u8::is_ascii_digit)
                        && !rest[..width].contains('.'))
                    || (!base_prefix
                        && matches!(bytes[width], b'+' | b'-')
                        && matches!(bytes[width - 1], b'e' | b'E')
                        && bytes.get(width + 1).is_some_and(u8::is_ascii_digit)))
            {
                width += 1;
            }
            self.push(Kind::Num, &rest[..width], false);
            self.advance(width);
        } else {
            let width = self.punct_width(rest, first);
            self.push(Kind::Punct, &rest[..width], false);
            self.advance(width);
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
                    "else" | "do" | "typeof" | "new" | "in" | "of" | "instanceof" | "extends"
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
    lex_with_comments(src, lang, |_| {})
}

/// Observe actual line comments at the same lexical boundary that skips
/// quoted, raw and block-comment text. Comments never become code tokens.
pub(crate) fn lex_with_comments<'a>(
    src: &'a str,
    lang: Lang,
    mut line_comment: impl FnMut(&'a str),
) -> Vec<Tok<'a>> {
    let mut lexer = Lexer {
        src,
        pos: 0,
        line: 0,
        lang,
        out: Vec::with_capacity(src.len() / 4),
    };
    while let Some(first) = lexer.rest().chars().next() {
        let start = lexer.pos;
        if first.is_whitespace() {
            lexer.advance(first.len_utf8());
        } else if !lexer.comment() {
            lexer.next_token(first);
        } else if let Some(body) = src[start..lexer.pos].strip_prefix("//") {
            line_comment(body);
        }
    }
    link(match lang {
        Lang::Rust => lexer.out,
        Lang::Go | Lang::Web => newline_layout(lexer.out, lang),
        Lang::Python => {
            let lines: Vec<&str> = src.lines().collect();
            python_layout(lexer.out, &lines)
        }
    })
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

/// Decode the escapes that matter for witness construction. Unknown escapes keep their letter.
pub fn unescape(tok: &Tok<'_>) -> String {
    if tok.raw {
        return tok.text.to_string();
    }
    let mut out = String::with_capacity(tok.text.len());
    let mut chars = tok.text.chars();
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
    }
}
