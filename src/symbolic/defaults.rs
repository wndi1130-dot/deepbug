//! What a Python function does with the one object behind a mutable default argument.
//!
//! The object is shared by all calls, and so is every object inside it. A use only counts as a read
//! when it can change neither of them and hands neither of them out, which depends on what the
//! default holds: `items[0]` is a number for `[1]` and a shared list for `[[]]`.

use crate::symbolic::lex::{Kind, close_of};
use crate::symbolic::module::{Func, Module, split_commas};
use crate::symbolic::replay::receiver_start;
use crate::symbolic::scan::{self, Range, assignment_at, top_level};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Container {
    List,
    Dict,
    Set,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Holds {
    Nothing,
    /// Numbers, strings, `None` and tuples of them. Nobody can change these.
    Values,
    /// Something that may be mutable.
    Objects,
}

/// How a use treats the shared object.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Use {
    Reads,
    Changes,
    /// Other code gets hold of the object, or the effect depends on values.
    Escapes,
}

pub struct Shared<'m, 'a> {
    m: &'m Module<'a>,
    f: &'m Func<'a>,
    literal: Range,
    pub container: Container,
    pub holds: Holds,
}

/// A literal without any name, call, list, dict or set in it.
fn is_value(m: &Module<'_>, r: Range) -> bool {
    r.0 < r.1
        && (r.0..r.1).all(|k| match m.toks[k].kind {
            Kind::Num | Kind::Str => true,
            Kind::Ident => matches!(m.text(k), "True" | "False" | "None"),
            Kind::Punct => matches!(m.text(k), "(" | ")" | "," | "-" | "+" | "..."),
            _ => false,
        })
}

/// A literal that creates a list, a dict or a set.
fn is_container(m: &Module<'_>, (a, b): Range) -> bool {
    matches!(m.text(a), "[" | "{") && close_of(&m.toks, a) == Some(b)
}

const GROWING: &[&str] = &[
    "append",
    "extend",
    "insert",
    "add",
    "update",
    "setdefault",
    "pop",
    "remove",
    "clear",
    "sort",
    "reverse",
    "discard",
    "popitem",
    "symmetric_difference_update",
    "difference_update",
    "intersection_update",
    "__setitem__",
    "__delitem__",
];

impl<'m, 'a> Shared<'m, 'a> {
    /// The object created by the default `literal`, if that is a mutable builtin.
    pub fn of(m: &'m Module<'a>, f: &'m Func<'a>, literal: Range) -> Option<Self> {
        let (a, b) = literal;
        let called = m.text(a + 1) == "(" && close_of(&m.toks, a + 1) == Some(b);
        let inner = (a + 1, b.saturating_sub(1));
        let container = match m.text(a) {
            "list" if called => Container::List,
            "dict" if called => Container::Dict,
            "set" if called => Container::Set,
            "[" => Container::List,
            "{" if inner.0 == inner.1 => Container::Dict,
            "{" => match top_level(m, inner, |t| matches!(t, ":" | "**")) {
                Some(_) => Container::Dict,
                None => Container::Set,
            },
            _ => return None,
        };
        let holds = if b == a + 2 || called && b == a + 3 {
            Holds::Nothing
        } else if !called
            && split_commas(&m.toks, inner.0, inner.1, false)
                .into_iter()
                .filter(|(lo, hi)| lo < hi)
                .all(|(lo, hi)| match top_level(m, (lo, hi), |t| t == ":") {
                    Some(colon) => is_value(m, (lo, colon)) && is_value(m, (colon + 1, hi)),
                    None => is_value(m, (lo, hi)),
                })
        {
            Holds::Values
        } else {
            Holds::Objects
        };
        Some(Self {
            m,
            f,
            literal,
            container,
            holds,
        })
    }

    /// Only the object itself is mutable, so a shallow copy shares nothing.
    fn flat(&self) -> bool {
        self.holds != Holds::Objects
    }

    /// `name` is the Python builtin of that name.
    fn builtin(&self, name: &str) -> bool {
        !scan::rebound(self.m, name) && self.f.params.iter().all(|p| p.name != name)
    }

    /// `copy.deepcopy(..)` and the like: the function of the stdlib `copy` module called at `open`.
    /// G3-S11: Verify `copy`/`deepcopy` comes from stdlib `import copy` or `from copy import ...`
    /// and is not shadowed by a non-stdlib import or local binding.
    fn copier(&self, open: usize) -> Option<&'a str> {
        let m = self.m;
        let name = m.ident(open.checked_sub(1)?)?;
        if !matches!(name, "copy" | "deepcopy") {
            return None;
        }
        let owned = m.text(open.wrapping_sub(2)) == ".";
        if owned && m.text(open.wrapping_sub(3)) != "copy" {
            return None;
        }
        if m.funcs.iter().any(|f| f.name == name || f.name == "copy")
            || self
                .f
                .params
                .iter()
                .any(|p| p.name == name || p.name == "copy")
        {
            return None;
        }
        // Check module imports cleanly over tokens: require stdlib `copy` and reject any
        // non-stdlib `from <other> import ... <sym>` or module-level rebind of `<sym>`.
        let target = if owned { "copy" } else { name };
        let mut has_stdlib_import = false;
        let mut has_foreign_import = false;
        let n = m.toks.len();
        for i in 0..n {
            if m.text(i) == "from" {
                let mod_name = m.text(i + 1);
                if m.text(i + 2) == "import" {
                    let mut j = i + 3;
                    while j < n
                        && m.toks[j].kind != crate::symbolic::lex::Kind::Layout
                        && m.text(j) != ";"
                    {
                        if m.text(j) == target {
                            let aliased_away = m.text(j + 1) == "as";
                            let alias_target = j >= i + 4 && m.text(j - 1) == "as";
                            if !aliased_away {
                                if mod_name == "copy" && !alias_target {
                                    has_stdlib_import = true;
                                } else {
                                    has_foreign_import = true;
                                }
                            }
                        }
                        j += 1;
                    }
                }
            } else if m.text(i) == "import" && (i == 0 || m.text(i - 1) != "from") && owned {
                let mut j = i + 1;
                while j < n
                    && m.toks[j].kind != crate::symbolic::lex::Kind::Layout
                    && m.text(j) != ";"
                {
                    if m.text(j) == "copy"
                        && m.text(j + 1) != "as"
                        && m.text(j.wrapping_sub(1)) != "as"
                    {
                        has_stdlib_import = true;
                    } else if m.text(j) == "as" && m.text(j + 1) == "copy" {
                        has_foreign_import = true;
                    }
                    j += 1;
                }
            }
        }
        // For `copy.copy`/`copy.deepcopy`, allow when `copy` is not shadowed by a foreign import.
        // For bare `deepcopy`/`copy`, require an explicit stdlib `from copy import ...` and reject
        // any non-stdlib `from my_mod import deepcopy`.
        let ok = if owned {
            !has_foreign_import
        } else {
            has_stdlib_import && !has_foreign_import
        };
        ok.then_some(name)
    }

    /// The expression `r` creates a new object that shares nothing mutable with `name`.
    pub fn fresh(&self, r: Range, name: &str) -> bool {
        let m = self.m;
        if !m.mentions(r, &[name]) {
            return true;
        }
        let (lo, hi) = r;
        // `items.copy()`, `items[:]`
        if m.text(lo) == name {
            let method = m.text(lo + 1) == "." && m.text(lo + 2) == "copy" && hi == lo + 5;
            let slice = m.text(lo + 1) == "["
                && close_of(&m.toks, lo + 1) == Some(hi)
                && top_level(m, (lo + 2, hi - 1), |t| t == ":").is_some();
            return self.flat() && (method || slice);
        }
        let Some(open) =
            top_level(m, r, |t| t == "(").filter(|&o| close_of(&m.toks, o) == Some(hi))
        else {
            return false;
        };
        let args = split_commas(&m.toks, open + 1, hi - 1, false);
        let Some((&(a, b), rest)) = args.split_first() else {
            return false;
        };
        if (a + 1, m.text(a)) != (b, name) || rest.iter().any(|&r| m.mentions(r, &[name])) {
            return false;
        }
        if let Some(copier) = self.copier(open) {
            return rest.is_empty() && (self.flat() || copier == "deepcopy");
        }
        let callee = m.text(lo);
        self.flat()
            && open == lo + 1
            && matches!(
                callee,
                "list" | "dict" | "set" | "tuple" | "sorted" | "frozenset"
            )
            && self.builtin(callee)
    }

    /// The object that `items[key]` yields is a container written into the default itself.
    fn nested(&self, key: Range) -> bool {
        let m = self.m;
        let inner = (self.literal.0 + 1, self.literal.1 - 1);
        if key.1 != key.0 + 1 || !is_container(m, self.literal) {
            return false;
        }
        let wanted = &m.toks[key.0];
        let elements = split_commas(&m.toks, inner.0, inner.1, false);
        match self.container {
            Container::List => wanted
                .text
                .parse::<usize>()
                .ok()
                .filter(|_| wanted.kind == Kind::Num)
                .and_then(|n| elements.get(n))
                .is_some_and(|&r| is_container(m, r)),
            Container::Dict => elements.iter().any(|&(lo, hi)| {
                m.toks[lo].kind == wanted.kind
                    && matches!(wanted.kind, Kind::Num | Kind::Str)
                    && m.toks[lo].text == wanted.text
                    && m.text(lo + 1) == ":"
                    && is_container(m, (lo + 2, hi))
            }),
            Container::Set => false,
        }
    }

    /// What `items` at token `i` is used for.
    pub fn at(&self, i: usize) -> Use {
        let m = self.m;
        if let Some(changes) = self.changes(i) {
            return changes;
        }
        if self.reads(i, m.text(i.wrapping_sub(1)), m.text(i + 1)) {
            Use::Reads
        } else {
            Use::Escapes
        }
    }

    /// `Changes` for a write into the object, `Escapes` for one that may fail or reach another
    /// object, and `None` when nothing is written.
    fn changes(&self, i: usize) -> Option<Use> {
        let m = self.m;
        let hi = self.f.body.1;
        let sure = |yes: bool| Some(if yes { Use::Changes } else { Use::Escapes });
        // W2-S1: Unwrap enclosing grouping parentheses like `(items).append(1)` or `(items)[0] = 1`.
        let mut before = i;
        let mut after = i + 1;
        while before > self.f.body.0
            && after < hi
            && m.text(before - 1) == "("
            && m.text(after) == ")"
        {
            before -= 1;
            after += 1;
        }
        let called =
            |k: usize| m.text(k) == "." && m.text(k + 2) == "(" && GROWING.contains(&m.text(k + 1));
        if called(after) {
            return Some(Use::Changes);
        }
        if let Some((op, _)) = assignment_at(m, after, hi).filter(|(op, _)| *op != "=") {
            let filled = self.holds != Holds::Nothing;
            return sure(match self.container {
                Container::List => op == "+=" || op == "*=" && filled,
                Container::Dict => op == "|=",
                Container::Set => matches!(op, "|=" | "^=") || matches!(op, "&=" | "-=") && filled,
            });
        }
        if m.text(after) != "[" {
            return None;
        }
        let close = close_of(&m.toks, after)?;
        let key = (after + 1, close - 1);
        let slice = top_level(m, key, |t| t == ":").is_some();
        if m.text(receiver_start(m, after).wrapping_sub(1)) == "del" && m.text(close) == ";" {
            return sure(self.holds != Holds::Nothing || slice);
        }
        if let Some((op, _)) = assignment_at(m, close, hi) {
            // An empty list has no element to replace, and an empty dict none to add to.
            return sure(match self.container {
                Container::List => self.holds != Holds::Nothing || slice,
                Container::Dict => self.holds != Holds::Nothing || op == "=",
                Container::Set => false,
            });
        }
        // `items[0].append(1)`, `items[0][1] = 2`, `items[0].size = 3`
        let mut k = close;
        while k < hi {
            let written = called(k)
                || m.text(receiver_start(m, after).wrapping_sub(1)) == "del"
                || k > close && assignment_at(m, k, hi).is_some();
            if written {
                return sure(k == close && called(k) && self.nested(key));
            }
            k = match m.text(k) {
                "[" => close_of(&m.toks, k)?,
                "." if m.text(k + 2) != "(" => k + 2,
                _ => return None,
            };
        }
        None
    }

    fn reads(&self, i: usize, prev: &str, next: &str) -> bool {
        let m = self.m;
        let flat = self.flat();
        // W2-S1: `(items).pop()` / `(items)[0]` after closing parens is NOT a harmless truthiness read.
        if next == ")" {
            let mut after = i + 1;
            while after < self.f.body.1 && m.text(after) == ")" {
                after += 1;
            }
            if matches!(m.text(after), "." | "[") {
                return false;
            }
        }
        if next == "." {
            return m.text(i + 3) == "("
                && match m.text(i + 2) {
                    "keys" | "index" | "count" | "issubset" | "issuperset" | "isdisjoint" => true,
                    "get" | "items" | "values" | "copy" | "union" | "intersection"
                    | "difference" => flat,
                    _ => false,
                };
        }
        if next == "[" {
            return flat;
        }
        if matches!(prev, "*" | "**") && matches!(next, "," | ")" | "]" | "}") {
            return flat;
        }
        // `not items` is a bool. `a and items` is the object, except in a condition.
        let ends = matches!(
            next,
            ":" | ";" | "{" | "and" | "or" | ")" | "," | "else" | ""
        );
        if prev == "not" && ends || self.in_condition(i) && ends {
            return true;
        }
        if matches!(
            next,
            "is" | "==" | "!=" | "in" | "not" | "<" | ">" | "<=" | ">="
        ) {
            return true;
        }
        if prev == "in" {
            // A loop takes the elements out, a membership test only compares them.
            return !matches!(next, "or" | "if") && (flat || !self.in_loop(i - 1));
        }
        if next == "+" || prev == "+" {
            return flat && !matches!(next, "=" | "+=");
        }
        prev == "(" && next == ")" && self.inspected(i - 1)
    }

    /// `items` at `i` is, by itself, part of a condition: only its truth value is used.
    fn in_condition(&self, i: usize) -> bool {
        let m = self.m;
        let mut k = i;
        while k > self.f.body.0 {
            k -= 1;
            match m.text(k) {
                "if" | "elif" | "while" | "assert" => return true,
                ")" | "]" | "}" if m.toks[k].kind == Kind::Punct => {
                    let start = receiver_start(m, k + 1);
                    if start >= k {
                        return false;
                    }
                    k = start;
                }
                // Parentheses that only group.
                "(" if !matches!(m.toks[k - 1].kind, Kind::Str | Kind::Template)
                    && (m.ident(k - 1).is_none_or(|w| {
                        matches!(w, "if" | "elif" | "while" | "assert" | "and" | "or" | "not")
                    }))
                    && !matches!(m.text(k - 1), ")" | "]") => {}
                "(" | "[" | "{" | "}" | ";" | "," | ":" | "=" | "return" | "else" | "yield"
                | "lambda" | "in" | ":=" => return false,
                _ => {}
            }
        }
        false
    }

    /// The `in` at `k` belongs to a `for`.
    fn in_loop(&self, k: usize) -> bool {
        let m = self.m;
        (self.f.body.0..k)
            .rev()
            .take_while(|&j| !matches!(m.text(j), ";" | "{" | "}" | "if" | "="))
            .any(|j| m.text(j) == "for")
    }

    /// The function called at `open` takes only the object, and neither changes nor returns it.
    fn inspected(&self, open: usize) -> bool {
        let m = self.m;
        if let Some(copier) = self.copier(open) {
            return self.flat() || copier == "deepcopy";
        }
        let callee = m.text(open.wrapping_sub(1));
        if m.text(open.wrapping_sub(2)) == "." || !self.builtin(callee) {
            return false;
        }
        match callee {
            "len" | "bool" | "str" | "repr" => true,
            "list" | "dict" | "set" | "tuple" | "frozenset" | "sorted" | "sum" | "enumerate"
            | "any" | "all" | "max" | "min" => self.flat(),
            _ => false,
        }
    }
}
