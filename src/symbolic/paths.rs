//! What the code says about file system paths: whether a prefix ends with a separator, and whether
//! a Rust value is a `Path` or the text of one.

use crate::symbolic::Program;
use crate::symbolic::concat::{Part, built_at};
use crate::symbolic::facts::{Binder, Facts, binders};
use crate::symbolic::lex::{Kind, Lang, Piece, Tok, close_of, lex_expression, pieces, unescape};
use crate::symbolic::module::{Func, Module, split_commas};
use crate::symbolic::scan::{Range, top_level};
use crate::symbolic::term::{Root, referent, root};

/// Definitions followed to the end of one prefix.
const MAX_DEPTH: usize = 8;

// ---- separators ----------------------------------------------------------------------------------

pub fn is_separator(word: &str) -> bool {
    matches!(
        word,
        "sep" | "Separator" | "PathSeparator" | "MAIN_SEPARATOR" | "MAIN_SEPARATOR_STR"
    )
}

/// Modules with a separator under one of the names above.
fn is_path_module(name: &str) -> bool {
    matches!(
        name.strip_prefix("node:").unwrap_or(name),
        "path"
            | "path/posix"
            | "path/win32"
            | "os"
            | "os.path"
            | "posixpath"
            | "ntpath"
            | "filepath"
            | "path/filepath"
            | "std::path"
    )
}

/// The module imports `name` from a path module, or binds it to one: `import { sep } from "path"`,
/// `const path = require("path")`, `from os import sep`, `import os.path as p`.
fn imported(m: &Module<'_>, name: &str) -> bool {
    m.occurrences(name, (0, m.toks.len())).iter().any(|&k| {
        let boundary = |t: &&usize| m.text(**t) == ";";
        let span: Vec<usize> = (k.saturating_sub(40)..(k + 40).min(m.toks.len())).collect();
        let lo = span.iter().filter(|&&j| j < k).rev().find(boundary);
        let hi = span.iter().filter(|&&j| j > k).find(boundary);
        let lo = lo.map_or(span[0], |&j| j + 1);
        let hi = hi.map_or(m.toks.len().min(k + 40), |&j| j);
        let head = lo + usize::from(matches!(m.text(lo), "export" | "pub"));
        match (m.lang, m.text(head)) {
            (Lang::Web, "import") | (Lang::Web, "const" | "let" | "var") => {
                let required = m.text(head) == "import"
                    || (head..hi).any(|j| m.text(j) == "require" && m.text(j + 1) == "(");
                required
                    && (head..hi).any(|j| {
                        m.toks[j].kind == Kind::Str && is_path_module(&unescape(&m.toks[j]))
                    })
            }
            (Lang::Python, "import" | "from") => (head..hi).any(|j| {
                matches!(m.text(j), "os" | "posixpath" | "ntpath")
                    && !(j..k).any(|c| m.text(c) == ",")
                    || m.text(head) == "from" && is_path_module(m.text(j))
            }),
            (Lang::Rust, "use") => (head..hi).any(|j| m.text(j) == "path"),
            _ => false,
        }
    })
}

/// `name` in the code of `facts` is a module, or a constant taken from one.
fn global(facts: Option<&Facts<'_, '_>>, m: &Module<'_>, name: &str) -> bool {
    facts.is_none_or(|f| !f.local(name))
        && m.funcs.iter().all(|f| f.name != name)
        && !m.consts.contains_key(name)
}

/// The tokens name the separator of a path module: `path.sep`, `os.sep`, `MAIN_SEPARATOR`.
fn names_separator(facts: Option<&Facts<'_, '_>>, m: &Module<'_>, toks: &[Tok<'_>]) -> bool {
    let words: Vec<&str> = toks.iter().step_by(2).map(|t| t.text).collect();
    let chained = toks.len() % 2 == 1
        && toks.iter().enumerate().all(|(i, t)| {
            if i % 2 == 0 {
                t.is_ident()
            } else {
                matches!(t.text, "." | "::")
            }
        });
    let (Some((last, owner)), true) = (words.split_last(), chained) else {
        return false;
    };
    if !is_separator(last) {
        return false;
    }
    let first = words[0];
    if !global(facts, m, first) {
        return false;
    }
    match owner {
        [] => last.starts_with("MAIN_SEPARATOR") || imported(m, last),
        [module, rest @ ..] => {
            let known = is_path_module(module)
                || matches!(
                    (m.lang, *module),
                    (Lang::Rust, "std") | (Lang::Web, "posix" | "win32")
                )
                || imported(m, module);
            known
                && rest
                    .iter()
                    .all(|w| matches!(*w, "path" | "posix" | "win32"))
        }
    }
}

fn ends_open(text: &str) -> bool {
    text.ends_with(['/', '\\'])
}

/// The string built by the expression `r` certainly ends with a path separator.
pub fn ends_with_separator(facts: Option<&Facts<'_, '_>>, m: &Module<'_>, r: Range) -> bool {
    ends(facts, m, r, &mut Vec::new())
}

/// `seen` holds the expressions on the way to this one. A definition that leads back to one of them
/// has no end.
fn ends(facts: Option<&Facts<'_, '_>>, m: &Module<'_>, r: Range, seen: &mut Vec<Range>) -> bool {
    let r = referent(m, facts.map_or(r, |f| f.definition(r)));
    if r.0 >= r.1 || seen.len() >= MAX_DEPTH || seen.contains(&r) {
        return false;
    }
    seen.push(r);
    match root(m, r) {
        // Only the last operand decides. A conditional is no sum and has two ends.
        Root::Binary { op: "+", right, .. } => ends(facts, m, right, seen),
        Root::Chain => chain_ends(facts, m, r, seen),
        _ => false,
    }
}

fn chain_ends(
    facts: Option<&Facts<'_, '_>>,
    m: &Module<'_>,
    (lo, hi): Range,
    seen: &mut Vec<Range>,
) -> bool {
    let first = &m.toks[lo];
    if hi == lo + 1 {
        match first.kind {
            Kind::Str | Kind::Char => return ends_open(&unescape(first)),
            Kind::Template => {
                return match pieces(first, m.lang).last() {
                    Some(Piece::Text(text)) => ends_open(text),
                    // A format can add characters behind the value.
                    Some(Piece::Code(code, format)) => {
                        let toks = lex_expression(code, m.lang);
                        format.trim().is_empty() && names_separator(facts, m, &toks)
                    }
                    None => false,
                };
            }
            _ => {}
        }
    }
    if names_separator(facts, m, &m.toks[lo..hi]) {
        return true;
    }
    // `format!("{root}/")`, `fmt.Sprintf("%s/", root)`.
    let format = (lo..hi.min(lo + 6)).find(|&k| m.toks[k].kind == Kind::Str);
    if let Some(built) = format.and_then(|k| built_at(m, k))
        && matches!(m.lang, Lang::Rust | Lang::Go)
        && built.range == (lo, hi)
    {
        return match built.parts.last() {
            Some(Part::Lit(text)) => ends_open(text),
            Some(Part::Arg { text, verb }) => {
                verb.is_none() && names_separator(facts, m, &lex_expression(text, m.lang))
            }
            None => false,
        };
    }
    let Some(open) = top_level(m, (lo, hi), |t| t == "(") else {
        return false;
    };
    if close_of(&m.toks, open) != Some(hi) {
        return false;
    }
    let args = split_commas(&m.toks, open + 1, hi - 1, false);
    let callee: Vec<&str> = (lo..open).map(|k| m.text(k)).collect();
    match (m.lang, &callee[..], &args[..]) {
        // `string(filepath.Separator)`
        (Lang::Go, ["string"], [arg])
        | (Lang::Web, ["String"], [arg])
        | (Lang::Python, ["str"], [arg])
        | (Lang::Rust, ["String", "::", "from"], [arg]) => {
            global(facts, m, callee[0]) && ends(facts, m, *arg, seen)
        }
        (Lang::Rust, [.., ".", "to_string" | "to_owned" | "into"], []) => {
            ends(facts, m, (lo, open - 2), seen)
        }
        // `os.path.join(root, "")` ends with the separator, and so does a last part like "sub/". An
        // absolute last part would replace the root.
        (Lang::Python | Lang::Web, [module, .., ".", "join"], [_, .., last]) => {
            let python = m.lang == Lang::Python;
            let module = (is_path_module(module) || imported(m, module))
                && global(facts, m, module)
                && callee[1..callee.len() - 2]
                    .iter()
                    .all(|w| matches!(*w, "." | "path" | "posix" | "win32"));
            let part = (last.1 == last.0 + 1 && m.toks[last.0].kind == Kind::Str)
                .then(|| unescape(&m.toks[last.0]));
            module
                && part.is_some_and(|part| {
                    // G3-S06: Never discharge parent traversal (`"../"`, `"a/../"`) as safe containment!
                    let has_parent = part.split(['/', '\\']).any(|seg| seg == "..");
                    !has_parent
                        && (python && part.is_empty()
                            || ends_open(&part) && !part.starts_with(['/', '\\']))
                })
        }
        _ => false,
    }
}

// ---- the type of a Rust value ------------------------------------------------------------------

/// What `starts_with` compares: the components of a path, or the characters of a text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    Path,
    Text,
    Unknown,
}

/// The value behind references and wrappers such as `Option<&PathBuf>`.
fn of_type(ty: &str) -> Value {
    let mut ty = ty.trim();
    loop {
        let before = ty;
        ty = ty.trim_start_matches(['&', ' ', ',']);
        ty = ty.strip_prefix("mut ").unwrap_or(ty);
        ty = ty.strip_prefix("impl ").unwrap_or(ty);
        if let Some(after_target) = ty.strip_prefix("Target") {
            let trimmed = after_target.trim_start();
            if let Some(rhs) = trimmed.strip_prefix('=') {
                ty = rhs.trim_start();
            }
        }
        if let Some((outer, rest)) = ty.split_once('<') {
            let name = outer.rsplit("::").next().unwrap_or(outer);
            let wraps = matches!(
                name,
                "Option" | "Result" | "Box" | "Arc" | "Rc" | "Cow" | "AsRef" | "Borrow" | "Deref"
            );
            let Some(inner) = rest.strip_suffix('>').filter(|_| wraps) else {
                return Value::Unknown;
            };
            // The first argument is the value, the second one of `Result` its error.
            let inner = inner.trim_start_matches(',');
            let mut depth = 0usize;
            let end = inner.find(|c| {
                match c {
                    '<' | '(' | '[' => depth += 1,
                    '>' | ')' | ']' => depth = depth.saturating_sub(1),
                    _ => {}
                }
                c == ',' && depth == 0
            });
            ty = &inner[..end.unwrap_or(inner.len())];
        }
        if ty == before {
            break;
        }
    }
    match ty.rsplit("::").next().unwrap_or(ty) {
        "Path" | "PathBuf" => Value::Path,
        "str" | "String" => Value::Text,
        _ => Value::Unknown,
    }
}

/// The type text from `at` up to the first of `ends` outside brackets.
fn type_at(m: &Module<'_>, at: usize, hi: usize, ends: &[&str]) -> Value {
    let mut depth = 0i32;
    let mut text = String::new();
    for k in at..hi {
        let t = m.text(k);
        if depth == 0 && ends.contains(&t) {
            break;
        }
        match t {
            "<" | "(" | "[" => depth += 1,
            ">" | ")" | "]" => depth -= 1,
            _ => {}
        }
        text.push_str(t);
        if m.ident(k).is_some() && m.ident(k + 1).is_some() {
            text.push(' ');
        }
    }
    of_type(&text)
}

/// All values agree, and there is at least one.
fn agreed(mut values: impl Iterator<Item = Value>) -> Value {
    match values.next() {
        Some(first) if values.all(|v| v == first) => first,
        _ => Value::Unknown,
    }
}

struct Typing<'p, 'a> {
    p: &'p Program<'a>,
    m: &'p Module<'a>,
    /// The functions around the value, the innermost one first.
    scopes: Vec<&'p Func<'a>>,
}

/// The value of the expression `r` at token `site`.
pub fn value<'a>(p: &Program<'a>, mi: usize, site: usize, r: Range) -> Value {
    let m = &p.modules[mi];
    let mut scopes: Vec<&Func<'a>> = m.funcs.iter().filter(|f| f.contains(site)).collect();
    scopes.sort_by_key(|f| f.body.1 - f.body.0);
    Typing { p, m, scopes }.expression(r, MAX_DEPTH)
}

impl<'a> Typing<'_, 'a> {
    fn expression(&self, r: Range, depth: usize) -> Value {
        let Some(depth) = depth.checked_sub(1) else {
            return Value::Unknown;
        };
        let r = referent(self.m, r);
        if r.0 >= r.1 {
            return Value::Unknown;
        }
        match root(self.m, r) {
            // `String + &str`.
            Root::Binary { op: "+", left, .. } if self.expression(left, depth) == Value::Text => {
                Value::Text
            }
            Root::Chain => self.chain(r, depth),
            _ => Value::Unknown,
        }
    }

    fn chain(&self, (lo, hi): Range, depth: usize) -> Value {
        let m = self.m;
        let (mut value, mut i) = self.head((lo, hi), depth);
        while i < hi {
            match m.text(i) {
                "?" => i += 1,
                "." if m.text(i + 1) == "await" => i += 2,
                "." if m.text(i + 2) == "(" || m.text(i + 2) == "::" => {
                    value = self.method(value, m.text(i + 1));
                    let open = (i + 2..hi).find(|&k| m.text(k) == "(");
                    i = open.and_then(|o| close_of(&m.toks, o)).unwrap_or(hi);
                }
                "." => {
                    value = self.field((lo, i), m.text(i + 1));
                    i += 2;
                }
                "[" => {
                    // A slice of a text is a text. An element can be anything.
                    let end = close_of(&m.toks, i).unwrap_or(hi);
                    let slice = top_level(m, (i + 1, end - 1), |t| t.starts_with("..")).is_some();
                    if value != Value::Text || !slice {
                        value = Value::Unknown;
                    }
                    i = end;
                }
                _ => return Value::Unknown,
            }
        }
        value
    }

    fn method(&self, value: Value, name: &str) -> Value {
        // A method of the repository may share its name with one of the standard library.
        if self.p.defines(name) {
            return self.returned(name);
        }
        match (name, value) {
            ("to_string_lossy" | "to_str" | "display" | "to_string" | "to_lowercase", _) => {
                Value::Text
            }
            (
                "canonicalize" | "to_path_buf" | "as_path" | "with_extension" | "with_file_name",
                _,
            ) => Value::Path,
            (
                "unwrap" | "expect" | "unwrap_or_default" | "unwrap_or" | "unwrap_or_else" | "ok"
                | "ok_or" | "ok_or_else" | "map_err" | "context" | "with_context" | "clone"
                | "cloned" | "to_owned" | "into_owned" | "as_ref" | "as_deref" | "borrow",
                _,
            ) => value,
            ("join" | "parent" | "strip_prefix" | "read_link", Value::Path) => Value::Path,
            (
                "trim" | "trim_end" | "trim_start" | "trim_end_matches" | "trim_start_matches"
                | "replace" | "to_uppercase" | "to_ascii_lowercase" | "as_str" | "into_string"
                | "strip_prefix" | "strip_suffix",
                Value::Text,
            ) => Value::Text,
            _ => Value::Unknown,
        }
    }

    /// What every function of this name returns.
    fn returned(&self, name: &str) -> Value {
        let modules = self.p.modules.iter().filter(|m| m.lang == Lang::Rust);
        let found = modules.flat_map(|m| &m.funcs).filter(|f| f.name == name);
        agreed(found.map(|f| of_type(&f.ret)))
    }

    fn head(&self, (lo, hi): Range, depth: usize) -> (Value, usize) {
        let m = self.m;
        if m.text(lo) == "(" {
            let end = close_of(&m.toks, lo).unwrap_or(hi);
            return (self.expression((lo, end), depth), end);
        }
        if m.toks[lo].kind == Kind::Str {
            return (Value::Text, lo + 1);
        }
        let mut end = lo + 1;
        while end + 1 < hi && m.text(end) == "::" && m.ident(end + 1).is_some() {
            end += 2;
        }
        let name = m.text(end - 1);
        let owner = (end >= lo + 3).then(|| m.text(end - 3));
        if m.text(end) == "!" {
            let past = close_of(&m.toks, end + 1).unwrap_or(hi);
            let text = matches!(name, "format" | "concat" | "env" | "stringify");
            return (if text { Value::Text } else { Value::Unknown }, past);
        }
        if m.text(end) != "(" {
            let value = match owner {
                None => self.variable(name, lo, depth),
                Some(_) => Value::Unknown,
            };
            return (value, end);
        }
        let past = close_of(&m.toks, end).unwrap_or(hi);
        let value = match (owner, name) {
            (Some("Path" | "PathBuf"), "new" | "from") => Value::Path,
            (Some("String"), "from" | "new") | (Some("str"), "from_utf8") => Value::Text,
            (Some("fs" | "dunce"), "canonicalize" | "read_link")
            | (Some("env"), "current_dir" | "temp_dir" | "current_exe") => Value::Path,
            (Some("env"), "var") => Value::Text,
            (None, "Some" | "Ok") => self.expression((end + 1, past - 1), depth),
            _ if self.p.defines(name) => self.returned(name),
            _ => Value::Unknown,
        };
        (value, past)
    }

    /// The type of `name` where it is read at token `at`.
    fn variable(&self, name: &str, at: usize, depth: usize) -> Value {
        for f in &self.scopes {
            // The latest introduction whose scope reaches the read.
            let local = binders(self.m, f.body)
                .into_iter()
                .filter(|&((lo, _), _)| lo < at)
                .filter_map(|(r, kind)| {
                    let k = self.introduced(name, r, at)?;
                    Some((r.0, self.bound(k, r, kind, at, f, depth)?))
                })
                .max_by_key(|&(at, _)| at);
            if let Some((_, value)) = local {
                return value;
            }
            if let Some(param) = f.params.iter().find(|p| p.name == name) {
                return match of_type(&param.ty) {
                    Value::Unknown => self.bounded(f, &param.ty),
                    known => known,
                };
            }
        }
        Value::Unknown
    }

    fn introduced(&self, name: &str, (lo, hi): Range, at: usize) -> Option<usize> {
        let typed = top_level(self.m, (lo, hi), |t| t == ":").unwrap_or(hi);
        let places = self.m.occurrences(name, (lo, typed.min(at)));
        places.iter().copied().next()
    }

    /// The value the pattern `r` gives to the name at `k`, when its scope reaches `at`.
    fn bound(
        &self,
        k: usize,
        r: Range,
        kind: Binder,
        at: usize,
        f: &Func<'a>,
        depth: usize,
    ) -> Option<Value> {
        let m = self.m;
        let within = |(lo, hi): Range| lo <= at && at < hi;
        let wrapped = matches!(m.text(k.wrapping_sub(2)), "Some" | "Ok")
            && m.text(k - 1) == "("
            && m.text(k + 1) == ")";
        match kind {
            Binder::Arm(subject) => {
                let arrow = (r.1..f.body.1).find(|&j| m.text(j) == "=>")?;
                let end = match m.text(arrow + 1) {
                    "{" => close_of(&m.toks, arrow + 1)?,
                    _ => top_level(m, (arrow + 1, f.body.1), |t| matches!(t, "," | "}"))
                        .unwrap_or(f.body.1),
                };
                within((arrow + 1, end)).then(|| {
                    if wrapped {
                        self.expression(subject, depth)
                    } else {
                        Value::Unknown
                    }
                })
            }
            Binder::Declaration => {
                let conditional = (f.body.0..r.0)
                    .rev()
                    .find(|&j| matches!(m.text(j), ";" | "{" | "}" | "if" | "while"))
                    .is_some_and(|j| matches!(m.text(j), "if" | "while"));
                let stops: &[&str] = if conditional {
                    &["{", "&&"]
                } else {
                    &[";", "else"]
                };
                let end = top_level(m, (r.1, f.body.1), |t| stops.contains(&t)).unwrap_or(f.body.1);
                let scope = if conditional {
                    let open = (end..f.body.1).find(|&j| m.text(j) == "{")?;
                    (end, close_of(&m.toks, open)?)
                } else {
                    (end, self.block_end(r.0, f))
                };
                if !within(scope) {
                    return None;
                }
                let bare = (r.0..k).all(|j| m.text(j) == "mut");
                let typed = top_level(m, r, |t| t == ":");
                Some(match typed {
                    Some(colon) if bare => match type_at(m, colon + 1, r.1, &[]) {
                        Value::Unknown if m.text(r.1) == "=" => {
                            self.declared_as((colon + 1, r.1), (r.1 + 1, end), depth)
                        }
                        known => known,
                    },
                    None if (bare || wrapped) && m.text(r.1) == "=" => {
                        self.expression((r.1 + 1, end), depth)
                    }
                    _ => Value::Unknown,
                })
            }
            // A closure parameter or a loop variable. It ends with its block at the latest.
            Binder::Other => within((r.1, self.block_end(r.0, f))).then_some(Value::Unknown),
        }
    }

    /// `let x: _ = ..` leaves the type to the value.
    fn declared_as(&self, ty: Range, rhs: Range, depth: usize) -> Value {
        if ty.1 == ty.0 + 1 && self.m.text(ty.0) == "_" {
            self.expression(rhs, depth)
        } else {
            Value::Unknown
        }
    }

    /// End of the innermost block around token `at`.
    fn block_end(&self, at: usize, f: &Func<'a>) -> usize {
        let mut depth = 0usize;
        for k in at..f.body.1 {
            match self.m.text(k) {
                "{" => depth += 1,
                "}" if depth == 0 => return k,
                "}" => depth -= 1,
                _ => {}
            }
        }
        f.body.1
    }

    /// The bound of a generic parameter: `P: AsRef<Path>`.
    /// G3-S05: Inspect ALL `+`-separated sibling bounds (e.g. `P: AsRef<Path> + Deref<Target = str>`)
    /// so a conflicting `Deref<Target = str>` is never truncated away.
    fn bounded(&self, f: &Func<'a>, ty: &str) -> Value {
        let m = self.m;
        let name = ty.trim_start_matches('&').trim_start_matches("mut ");
        let places = m.occurrences(name, (f.sig, f.body.0)).iter();
        let mut found = Vec::new();
        for &k in places {
            if m.text(k + 1) != ":" || m.text(k.wrapping_sub(1)) == ":" {
                continue;
            }
            let mut pos = k + 2;
            let mut depth = 0i32;
            let mut bound_start = pos;
            while pos < f.body.0 {
                let tok = m.text(pos);
                if depth == 0 && matches!(tok, "," | ">" | "{" | "+" | "where") {
                    if bound_start < pos {
                        let v = type_at(m, bound_start, pos, &[]);
                        if v != Value::Unknown {
                            found.push(v);
                        }
                    }
                    if tok == "+" {
                        pos += 1;
                        bound_start = pos;
                        continue;
                    }
                    break;
                }
                match tok {
                    "<" | "(" | "[" => depth += 1,
                    ">" | ")" | "]" => depth -= 1,
                    _ => {}
                }
                pos += 1;
            }
            if bound_start < pos {
                let v = type_at(m, bound_start, pos, &[]);
                if v != Value::Unknown {
                    found.push(v);
                }
            }
        }
        agreed(found.into_iter())
    }

    /// The type of a field of `self` or of a parameter whose type the repository declares.
    fn field(&self, (lo, hi): Range, name: &str) -> Value {
        let m = self.m;
        let Some(owner) = m.ident(lo).filter(|_| hi == lo + 1) else {
            return Value::Unknown;
        };
        let Some(f) = self.scopes.first() else {
            return Value::Unknown;
        };
        let ty = if owner == "self" {
            f.owner
        } else {
            let declared = binders(m, f.body)
                .into_iter()
                .any(|(r, _)| !m.occurrences(owner, r).is_empty());
            let param = f.params.iter().find(|p| p.name == owner && !declared);
            param.map(|p| p.ty.trim_start_matches('&').trim_start_matches("mut "))
        };
        let Some(ty) = ty else {
            return Value::Unknown;
        };
        let modules = self.p.modules.iter().filter(|m| m.lang == Lang::Rust);
        agreed(modules.flat_map(|m| {
            m.occurrences("struct", (0, m.toks.len()))
                .iter()
                .filter(|&&k| m.text(k + 1) == ty)
                .map(|&k| {
                    let open = (k + 2..m.toks.len()).find(|&j| matches!(m.text(j), "{" | ";"));
                    let Some(end) = open.and_then(|o| close_of(&m.toks, o)) else {
                        return Value::Unknown;
                    };
                    (k + 2..end)
                        .find(|&j| m.text(j) == name && m.text(j + 1) == ":")
                        .map_or(Value::Unknown, |j| type_at(m, j + 2, end - 1, &[","]))
                })
                .collect::<Vec<_>>()
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn types_are_read_through_their_wrappers() {
        for (ty, want) in [
            ("&Path", Value::Path),
            ("&mut PathBuf", Value::Path),
            ("std::path::PathBuf", Value::Path),
            ("Option<&Path>", Value::Path),
            ("std::io::Result<PathBuf>", Value::Path),
            ("Result<PathBuf,String>", Value::Path),
            ("Result<String,PathError>", Value::Text),
            ("Cow<,Path>", Value::Path),
            ("Cow<,str>", Value::Text),
            ("impl AsRef<Path>", Value::Path),
            ("&str", Value::Text),
            ("Vec<PathBuf>", Value::Unknown),
            ("HashMap<PathBuf,String>", Value::Unknown),
            ("MyPath", Value::Unknown),
            ("(PathBuf,PathBuf)", Value::Unknown),
        ] {
            assert_eq!(of_type(ty), want, "{ty}");
        }
    }
}
