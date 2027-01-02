//! What can stand at the current place of JavaScript or TypeScript code.
//!
//! `/` divides behind an operand and opens a regular expression everywhere else, and a wrong guess
//! hides the code behind it. The token in front of the slash does not decide this: `}` ends a block
//! or an object, `)` ends a condition or a call. [`Position`] therefore follows the brackets and
//! remembers what each of them belongs to.

use crate::symbolic::lex::{Kind, Lexer, Tok, template_span};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Expect {
    Statement,
    Operand,
    Operator,
}

/// What stands between two brackets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Holds {
    Statements,
    Properties,
    /// Arguments, conditions, elements, or the code of an interpolation.
    Operands,
}

#[derive(Clone, Debug)]
struct Group<'a> {
    holds: Holds,
    /// A statement follows the closing bracket. Otherwise the group is an operand.
    ends_statement: bool,
    /// The head of a `for`, where `of` is an operator.
    loops: bool,
    /// The first word of the current statement, and its token.
    first: (&'a str, usize),
    /// A function or class without its body yet: `(statement follows body, class/interface members)`.
    body: Option<(bool, bool)>,
    /// `?` without its `:`.
    conditionals: usize,
    /// The current statement has an `=`.
    assigned: bool,
    /// The type of a declaration is being read. Nothing divides a type.
    typed: bool,
    /// The body of a `class` or `interface`, where bare `name: T` declares a member.
    members: bool,
    /// The type behind `as` is being read.
    cast: bool,
    /// Generic brackets open in the type.
    angles: usize,
}

impl Group<'_> {
    fn new(holds: Holds, ends_statement: bool) -> Self {
        Self {
            holds,
            ends_statement,
            loops: false,
            first: ("", usize::MAX),
            body: None,
            conditionals: 0,
            assigned: false,
            typed: false,
            members: false,
            cast: false,
            angles: 0,
        }
    }
}

pub(super) struct Position<'a> {
    expect: Expect,
    /// Open brackets, below them the code around all of them.
    groups: Vec<Group<'a>>,
    /// True right after `=>` in bounded lookahead so an initial `{` opens an expression-valued block.
    pending_arrow_brace: bool,
    /// Nesting bound for `arrow_return` Phase-2 lookahead.
    lookahead_depth: u8,
}

/// The first character behind blanks, as long as the line goes on.
fn next_char(rest: &str) -> Option<char> {
    rest.chars().find(|c| !matches!(c, ' ' | '\t'))
}

/// The first identifier word behind blanks on the current line.
fn next_word(rest: &str) -> Option<&str> {
    let s = rest.trim_start_matches([' ', '\t']);
    let first = s.chars().next()?;
    if !(first.is_alphabetic() || matches!(first, '_' | '$')) {
        return None;
    }
    let len = s
        .find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '$')))
        .unwrap_or(s.len());
    Some(&s[..len])
}

fn names(rest: &str) -> bool {
    next_word(rest).is_some_and(|w| !matches!(w, "in" | "instanceof" | "as" | "satisfies"))
}

/// True when `:` (standing right after `)`) opens an arrow return-type annotation (`(...): T =>`)
/// rather than closing an enclosing ternary (`? ... :`), confirmed by seeing `=>` at balanced
/// bracket depth followed by at least `need_colons` unmatched top-level `:` tokens before the
/// expression or statement ends.
fn arrow_return(rest: &str, need_colons: usize, lookahead_depth: u8) -> bool {
    const MAX_STEPS: usize = 4096;
    const MAX_LOOKAHEAD_DEPTH: u8 = 4;
    if lookahead_depth >= MAX_LOOKAHEAD_DEPTH {
        return true;
    }
    let bytes = rest.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut depth = 0usize;
    let mut angles = 0usize;
    let mut type_q = 0usize;

    let skip_lit_or_comment = |i: &mut usize| -> bool {
        let b = bytes[*i];
        if b == b'/' && *i + 1 < len {
            if bytes[*i + 1] == b'/' {
                *i += 2;
                while *i < len && !matches!(bytes[*i], b'\n' | b'\r') {
                    *i += 1;
                }
                return true;
            }
            if bytes[*i + 1] == b'*' {
                *i += 2;
                while *i + 1 < len && !(bytes[*i] == b'*' && bytes[*i + 1] == b'/') {
                    *i += 1;
                }
                *i = (*i + 2).min(len);
                return true;
            }
        }
        if b == b'`' {
            *i += 1 + template_span(&rest[*i + 1..]);
            return true;
        }
        if matches!(b, b'\'' | b'"') {
            let q = b;
            *i += 1;
            while *i < len {
                if bytes[*i] == b'\\' {
                    *i = (*i + 2).min(len);
                } else if bytes[*i] == q {
                    *i += 1;
                    break;
                } else {
                    *i += 1;
                }
            }
            return true;
        }
        false
    };

    // Phase 1: scan the putative return type up to top-level `=>`.
    let mut saw_arrow = false;
    let mut saw_extends = false;
    let mut steps = 0usize;
    while i < len {
        if steps >= MAX_STEPS {
            // Fail safe: preserve `group.conditionals` rather than switching to `Expect::Statement`.
            return true;
        }
        steps += 1;
        if skip_lit_or_comment(&mut i) {
            continue;
        }
        if depth == 0
            && angles == 0
            && (bytes[i].is_ascii_alphabetic() || matches!(bytes[i], b'_' | b'$'))
        {
            let start = i;
            i += 1;
            while i < len && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'$')) {
                i += 1;
            }
            if start == 0 || bytes[start - 1] != b'.' {
                match &rest[start..i] {
                    "extends" => saw_extends = true,
                    "return" | "throw" | "case" | "default" | "break" | "continue" | "if"
                    | "for" | "while" | "switch" | "try" | "const" | "let" | "var"
                    | "instanceof" => {
                        return false;
                    }
                    _ => {}
                }
            }
            continue;
        }
        // Check `=>` BEFORE `>` so inner function types `(() => T)` / `Promise<() => T>`
        // never decrement `depth` or `angles`.
        if bytes[i] == b'=' && i + 1 < len && bytes[i + 1] == b'>' {
            i += 2;
            if depth == 0 && angles == 0 {
                saw_arrow = true;
                break;
            }
            continue;
        }
        match bytes[i] {
            b'(' | b'[' | b'{' => {
                depth += 1;
                i += 1;
            }
            b')' | b']' | b'}' => {
                if depth == 0 {
                    return false;
                }
                depth -= 1;
                i += 1;
            }
            b'<' => {
                angles += 1;
                i += 1;
            }
            b'>' => {
                if angles > 0 {
                    angles -= 1;
                    i += 1;
                } else if depth == 0 {
                    return false;
                } else {
                    i += 1;
                }
            }
            b';' | b'=' | b'+' | b'*' | b'/' | b'%' | b'!' | b'^' | b'~'
                if depth == 0 && angles == 0 =>
            {
                return false;
            }
            b'?' if depth == 0 && angles == 0 => {
                if !saw_extends {
                    return false;
                }
                saw_extends = false;
                type_q += 1;
                i += 1;
            }
            b':' if depth == 0 && angles == 0 => {
                if type_q > 0 {
                    type_q -= 1;
                    i += 1;
                } else {
                    return false;
                }
            }
            _ => i += 1,
        }
    }
    if !saw_arrow {
        return false;
    }

    // Phase 2 (Pass-15 P0-2): Reuse the real `Lexer` + `Position` on `&rest[i..]` so
    // `function g() {} /}/`, `class A {} /}/`, `try {} catch (e) {} /}/`, `if (a) /}/;`,
    // and templates never desync from the main lexer.
    Lexer::arrow_has_colons(&rest[i..], need_colons, MAX_STEPS, lookahead_depth + 1)
}

fn is(tok: Option<&Tok<'_>>, words: &[&str]) -> bool {
    tok.is_some_and(|t| matches!(t.kind, Kind::Punct | Kind::Ident) && words.contains(&t.text))
}

impl<'a> Position<'a> {
    pub fn statement() -> Self {
        Self {
            expect: Expect::Statement,
            groups: vec![Group::new(Holds::Statements, true)],
            pending_arrow_brace: false,
            lookahead_depth: 0,
        }
    }

    pub fn operand() -> Self {
        Self {
            expect: Expect::Operand,
            groups: vec![Group::new(Holds::Operands, false)],
            pending_arrow_brace: false,
            lookahead_depth: 0,
        }
    }

    pub(super) fn after_arrow(lookahead_depth: u8) -> Self {
        Self {
            expect: Expect::Operand,
            groups: vec![Group::new(Holds::Operands, false)],
            pending_arrow_brace: true,
            lookahead_depth,
        }
    }

    /// A `/` opens a regular expression here. Inside a TypeScript type annotation, ASI on a new
    /// line can end the declaration before a regex statement, whereas a same-line `/` never opens
    /// a regex behind a completed type.
    pub fn regex(&self, newline: bool) -> bool {
        self.expect != Expect::Operator || newline && self.groups.last().is_some_and(|g| g.typed)
    }

    /// The reading of a `/` behind `out` depends on what only the parser of the right dialect knows:
    /// `yield`, `await` and `let` can be variables, and `f<T> / 2` is a comparison in JavaScript.
    pub fn doubtful(&self, out: &[Tok<'_>]) -> bool {
        let in_type = self.groups.last().is_some_and(|g| g.typed || g.cast);
        let Some(last) = out.last() else {
            return false;
        };
        let member = out.len() > 1 && is(out.get(out.len() - 2), &[".", "?."]);
        if last.is_ident() {
            return !member && matches!(last.text, "yield" | "await" | "let");
        }
        if in_type || !last.is(">") {
            return false;
        }
        let mut depth = 0usize;
        for (i, t) in out.iter().enumerate().rev().take(64) {
            match t.text {
                ">" => depth += 1,
                "<" => depth = depth.saturating_sub(1),
                "," | "." | "|" | "&" | "[" | "]" => {}
                _ if t.is_ident() => {}
                _ => return false,
            }
            if depth == 0 {
                let before = i.checked_sub(1).and_then(|k| out.get(k));
                return before.is_some_and(|b| {
                    b.is(")")
                        || b.is("]")
                        || b.is_ident() && !matches!(b.text, "return" | "extends")
                });
            }
        }
        false
    }

    /// Follow the last token of `out`. `newline` tells whether it starts a line, and `rest` is the
    /// source behind it.
    pub fn follow(&mut self, out: &[Tok<'a>], newline: bool, rest: &str) {
        let Some((tok, before)) = out.split_last() else {
            return;
        };
        let prev = before.last();
        let in_type = self.groups.last().is_some_and(|g| g.typed);
        let operand = matches!(tok.kind, Kind::Str | Kind::Num | Kind::Regex)
            || tok.is_ident()
                && !matches!(tok.text, "in" | "instanceof" | "of" | "as" | "satisfies");
        // A value does not continue with a word on the next line, and nothing divides a type.
        // After a completed type, a new line starting with an expression starter (including `(`,
        // `[`, unary signs, templates, or contextual keywords like `as`/`of`/`satisfies`) ends
        // the type declaration via ASI. `return` takes only what stands on its own line.
        let type_break = in_type
            && newline
            && (operand
                || tok.kind == Kind::Template
                || tok.is_ident() && tok.text != "extends"
                || tok.kind == Kind::Punct
                    && matches!(
                        tok.text,
                        "(" | "[" | "<" | "+" | "-" | "!" | "~" | "++" | "--" | "#" | "@"
                    ));
        let ended = match self.expect {
            Expect::Statement => false,
            Expect::Operator => operand && (newline || tok.kind == Kind::Regex) || type_break,
            Expect::Operand => newline && is(prev, &["return"]),
        };
        if ended
            && self
                .groups
                .last()
                .is_some_and(|g| g.holds == Holds::Statements)
        {
            self.expect = Expect::Statement;
        }
        let infix = tok.kind == Kind::Punct
            && !matches!(
                tok.text,
                "(" | "[" | "{" | "<" | "+" | "-" | "!" | "~" | "++" | "--" | "@" | "#" | ";"
            );
        if self.expect == Expect::Statement && !infix {
            self.begin((tok.text, out.len() - 1));
        }
        self.expect = match tok.kind {
            Kind::Ident if is(prev, &[".", "?."]) => Expect::Operator,
            Kind::Ident => self.word(tok.text, before, newline, rest),
            Kind::Punct => self.punct(tok.text, before, newline, rest),
            _ => Expect::Operator,
        };
        self.pending_arrow_brace = false;
    }

    fn begin(&mut self, first: (&'a str, usize)) {
        if let Some(group) = self.groups.last_mut() {
            group.first = first;
            group.body = None;
            group.conditionals = 0;
            group.assigned = false;
            group.typed = false;
            group.cast = false;
            group.angles = 0;
        }
    }

    fn word(&mut self, word: &str, before: &[Tok<'a>], newline: bool, rest: &str) -> Expect {
        let was = self.expect;
        let Some(group) = self.groups.last_mut() else {
            return Expect::Operator;
        };
        match word {
            "return" | "throw" | "typeof" | "void" | "delete" | "new" | "case" | "in"
            | "instanceof" | "extends" | "default" | "await" | "yield" | "let" | "const"
            | "var" => Expect::Operand,
            "else" | "do" | "break" | "continue" | "debugger" => Expect::Statement,
            // A modifier leaves open what the next word starts.
            "export" | "declare" | "abstract" if was == Expect::Statement => {
                if word == "export" || names(rest) {
                    Expect::Statement
                } else {
                    Expect::Operator
                }
            }
            "async" if rest.trim_start_matches([' ', '\t']).starts_with("function") => was,
            "function" => {
                group.body = Some((
                    was != Expect::Operand || is(before.last(), &["default"]),
                    false,
                ));
                Expect::Operator
            }
            "class" => {
                group.body = Some((
                    was != Expect::Operand || is(before.last(), &["default"]),
                    true,
                ));
                Expect::Operator
            }
            "interface" | "enum" | "namespace" => {
                if was == Expect::Statement && names(rest) {
                    group.body = Some((true, word == "interface"));
                }
                Expect::Operator
            }
            "module" => {
                if was == Expect::Statement
                    && (names(rest) || next_char(rest).is_some_and(|c| matches!(c, '"' | '\'')))
                {
                    group.body = Some((true, false));
                }
                Expect::Operator
            }
            "global" => {
                if was == Expect::Statement && next_char(rest) == Some('{') {
                    group.body = Some((true, false));
                }
                Expect::Operator
            }
            "of" if group.loops && was == Expect::Operator => Expect::Operand,
            "as" | "satisfies" if was == Expect::Operator && !newline => {
                group.cast = true;
                group.angles = 0;
                Expect::Operand
            }
            _ => Expect::Operator,
        }
    }

    fn punct(&mut self, op: &str, before: &[Tok<'a>], newline: bool, rest: &str) -> Expect {
        let was = self.expect;
        let prev = before.last();
        let Some(group) = self.groups.last_mut() else {
            return Expect::Operand;
        };
        let postfix = was == Expect::Operator && !newline;
        let in_type = group.typed || group.cast;
        match op {
            "(" => {
                let at = before.len();
                let word = |k: usize, words: &[&str]| {
                    at >= k
                        && is(before.get(at - k), words)
                        && !(at > k && is(before.get(at - k - 1), &[".", "?."]))
                };
                let loops = word(1, &["for"]) || word(1, &["await"]) && word(2, &["for"]);
                let mut inner =
                    Group::new(Holds::Operands, loops || word(1, &["if", "while", "with"]));
                inner.loops = loops;
                self.groups.push(inner);
                Expect::Operand
            }
            "[" => {
                self.groups.push(Group::new(Holds::Operands, false));
                Expect::Operand
            }
            "{" => {
                // `class A extends B<C> {`: the bracket ends a type, it compares nothing.
                let body = group
                    .body
                    .filter(|_| was != Expect::Operand || is(prev, &[">"]));
                let after_arrow = is(prev, &["=>"]) || self.pending_arrow_brace;
                let object = body.is_none() && was == Expect::Operand && !after_arrow;
                if body.is_some() || !object {
                    group.body = None;
                    group.typed = false;
                }
                let inner = if object {
                    Group::new(Holds::Properties, false)
                } else {
                    let (ends, members) = if self.pending_arrow_brace {
                        (false, false)
                    } else {
                        body.unwrap_or((true, false))
                    };
                    let mut inner = Group::new(Holds::Statements, ends);
                    inner.members = members;
                    inner
                };
                self.groups.push(inner);
                if object {
                    Expect::Operand
                } else {
                    Expect::Statement
                }
            }
            ")" | "]" | "}" => {
                // The outermost group stays, whatever the brackets do.
                let closed = (self.groups.len() > 1).then(|| self.groups.pop()).flatten();
                if closed.is_none_or(|g| g.ends_statement) {
                    Expect::Statement
                } else {
                    Expect::Operator
                }
            }
            ";" => Expect::Statement,
            "++" | "--" | "!" if postfix => Expect::Operator,
            "?" => {
                // `x?: T` marks an optional name.
                if next_char(rest).is_some_and(|c| matches!(c, ':' | ')' | ',' | ';' | '=')) {
                    return Expect::Operator;
                }
                group.conditionals += 1;
                Expect::Operand
            }
            ":" if group.conditionals > 0 => {
                let need = group.conditionals
                    + usize::from(
                        group.holds == Holds::Statements
                            && matches!(group.first.0, "case" | "default"),
                    );
                if !(is(prev, &[")"]) && arrow_return(rest, need, self.lookahead_depth)) {
                    group.conditionals -= 1;
                }
                Expect::Operand
            }
            ":" if group.holds == Holds::Statements => {
                let label = group.first.1.checked_add(1) == Some(before.len());
                if label || matches!(group.first.0, "case" | "default") {
                    return Expect::Statement;
                }
                // Only declarations (`let`/`const`/`var`/`using`), function headers, and
                // class/interface members can leave a type open for ASI without `=>`. Arrow return
                // types always end at `=>`, so leaving `typed` off prevents leaking into bodies
                // or ternary expressions.
                let decl = !group.assigned
                    && (matches!(group.first.0, "let" | "const" | "var" | "using")
                        || group.first.0 == "await"
                            && before.get(group.first.1 + 1).is_some_and(|t| t.is("using"))
                        || group.body.is_some()
                        || group.members);
                if decl {
                    group.typed = true;
                    group.angles = 0;
                }
                Expect::Operand
            }
            "=" => {
                let (word, at) = group.first;
                // `type A = ..` is followed by a type, `type = ..` by a value.
                group.typed = word == "type" && before.get(at + 1).is_some_and(Tok::is_ident);
                group.assigned = true;
                group.cast = false;
                Expect::Operand
            }
            "," if group.angles == 0 => {
                group.typed = false;
                group.assigned = false;
                group.cast = false;
                Expect::Operand
            }
            // `const f = (x): T => ..` has read its type, `let f: () => T` is still inside it.
            "=>" => {
                group.typed &= !group.assigned || group.first.0 == "type";
                Expect::Operand
            }
            "<" if in_type => {
                group.angles += 1;
                Expect::Operand
            }
            ">" if in_type && group.angles > 0 => {
                group.angles -= 1;
                Expect::Operator
            }
            "." | "?." | "|" | "&" | "," => Expect::Operand,
            _ => {
                group.cast = false;
                Expect::Operand
            }
        }
    }
}
