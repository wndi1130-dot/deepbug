//! Small regular-expression algebra: enough to decide whether anchors distribute over `|`.
//!
//! A claim about `/^a|b/` is only useful with a string that shows it, and only trustworthy when
//! that string was actually matched. This module parses a pattern, samples a witness from one
//! branch and runs both the original and the grouped pattern on it.

use std::cell::Cell;
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq)]
enum Item {
    One(char),
    Span(char, char),
    Digit(bool),
    Word(bool),
    Space(bool),
    Punct(bool),
    /// `\p{..}` and friends: accepted, not modelled.
    Other,
}

#[derive(Clone, Debug, PartialEq)]
enum Node {
    Char(char),
    Any,
    Class {
        negated: bool,
        items: Vec<Item>,
    },
    Start,
    End,
    Boundary(bool),
    Group(Box<Node>),
    Seq(Vec<Node>),
    Alt(Vec<Node>),
    Repeat {
        node: Box<Node>,
        min: u32,
        max: Option<u32>,
    },
    Look {
        ahead: bool,
        negated: bool,
        node: Box<Node>,
    },
}

struct Parser {
    chars: Vec<char>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn eat(&mut self, text: &str) -> bool {
        let want: Vec<char> = text.chars().collect();
        let hit = self.chars[self.pos.min(self.chars.len())..].starts_with(&want);
        if hit {
            self.pos += want.len();
        }
        hit
    }

    fn alternation(&mut self) -> Option<Node> {
        let mut branches = vec![self.sequence()?];
        while self.eat("|") {
            branches.push(self.sequence()?);
        }
        Some(if branches.len() == 1 {
            branches.remove(0)
        } else {
            Node::Alt(branches)
        })
    }

    fn sequence(&mut self) -> Option<Node> {
        let mut nodes = Vec::new();
        while let Some(c) = self.peek() {
            if matches!(c, '|' | ')') {
                break;
            }
            if let Some(atom) = self.atom()? {
                nodes.push(self.repeat(atom)?);
            }
        }
        Some(Node::Seq(nodes))
    }

    fn repeat(&mut self, node: Node) -> Option<Node> {
        let (min, max) = match self.peek() {
            Some('*') => (0, None),
            Some('+') => (1, None),
            Some('?') => (0, Some(1)),
            Some('{') => {
                let rest: String = self.chars[self.pos + 1..].iter().take(12).collect();
                let Some((body, _)) = rest.split_once('}') else {
                    return Some(node);
                };
                let bounds = match body.split_once(',') {
                    Some((lo, "")) => (lo.parse::<u32>().ok(), Some(None)),
                    Some((lo, hi)) => (lo.parse::<u32>().ok(), hi.parse::<u32>().ok().map(Some)),
                    None => {
                        let v = body.parse::<u32>().ok();
                        (v, v.map(Some))
                    }
                };
                let (Some(min), Some(max)) = bounds else {
                    return Some(node);
                };
                if min > 128 || max.is_some_and(|n| n < min) {
                    return None;
                }
                self.pos += body.chars().count() + 1;
                (min, max)
            }
            _ => return Some(node),
        };
        self.pos += 1;
        // Lazy and possessive marks do not change the language.
        if matches!(self.peek(), Some('?' | '+')) {
            self.pos += 1;
        }
        Some(Node::Repeat {
            node: Box::new(node),
            min,
            max,
        })
    }

    /// `None` is a parse failure, `Some(None)` an atom without a matcher (inline flags).
    fn atom(&mut self) -> Option<Option<Node>> {
        let c = self.peek()?;
        self.pos += 1;
        Some(Some(match c {
            '^' => Node::Start,
            '$' => Node::End,
            '.' => Node::Any,
            '[' => self.class()?,
            '(' => return self.group(),
            '\\' => self.escape()?,
            other => Node::Char(other),
        }))
    }

    fn group(&mut self) -> Option<Option<Node>> {
        let mut look = None;
        if self.eat("?") {
            if self.eat("<=") {
                look = Some((false, false));
            } else if self.eat("<!") {
                look = Some((false, true));
            } else if self.eat("=") {
                look = Some((true, false));
            } else if self.eat("!") {
                look = Some((true, true));
            } else if self.eat("P<") || self.eat("<") {
                while self.peek()? != '>' {
                    self.pos += 1;
                }
                self.pos += 1;
            } else {
                // `(?:`, `(?i)` or `(?i:`.
                while !matches!(self.peek()?, ':' | ')') {
                    self.pos += 1;
                }
                if self.eat(")") {
                    return Some(None);
                }
                self.pos += 1;
            }
        }
        let inner = self.alternation()?;
        if !self.eat(")") {
            return None;
        }
        Some(Some(match look {
            Some((ahead, negated)) => Node::Look {
                ahead,
                negated,
                node: Box::new(inner),
            },
            None => Node::Group(Box::new(inner)),
        }))
    }

    fn class_item(&mut self, c: char) -> Option<Item> {
        if c != '\\' {
            return Some(Item::One(c));
        }
        let e = self.peek()?;
        self.pos += 1;
        Some(match e {
            'd' | 'D' => Item::Digit(e == 'd'),
            'w' | 'W' => Item::Word(e == 'w'),
            's' | 'S' => Item::Space(e == 's'),
            'n' => Item::One('\n'),
            't' => Item::One('\t'),
            'r' => Item::One('\r'),
            '0' => Item::One('\0'),
            'x' | 'u' => Item::One(self.hex(e)?),
            'p' | 'P' => {
                self.property();
                Item::Other
            }
            other => Item::One(other),
        })
    }

    fn hex(&mut self, kind: char) -> Option<char> {
        let digits: String = if self.eat("{") {
            let mut text = String::new();
            while let Some(c) = self.peek().filter(|c| *c != '}') {
                text.push(c);
                self.pos += 1;
            }
            self.pos += 1;
            text
        } else {
            let n = if kind == 'x' { 2 } else { 4 };
            let text = self.chars.iter().skip(self.pos).take(n).collect();
            self.pos += n;
            text
        };
        u32::from_str_radix(&digits, 16)
            .ok()
            .and_then(char::from_u32)
    }

    fn property(&mut self) {
        if self.eat("{") {
            while self.peek().is_some_and(|c| c != '}') {
                self.pos += 1;
            }
        }
        self.pos += 1;
    }

    fn class(&mut self) -> Option<Node> {
        let negated = self.eat("^");
        let mut items = Vec::new();
        let mut first = true;
        loop {
            let c = self.peek()?;
            self.pos += 1;
            if c == ']' && !first {
                break;
            }
            first = false;
            if c == '[' && self.eat(":") {
                let mut posix = String::new();
                while !self.eat(":]") {
                    let ch = self.peek()?;
                    posix.push(ch);
                    self.pos += 1;
                }
                match posix.as_str() {
                    "digit" => items.push(Item::Digit(true)),
                    "space" => items.push(Item::Space(true)),
                    "word" => items.push(Item::Word(true)),
                    "punct" => items.push(Item::Punct(true)),
                    "lower" => items.push(Item::Span('a', 'z')),
                    "upper" => items.push(Item::Span('A', 'Z')),
                    "alpha" => {
                        items.push(Item::Span('a', 'z'));
                        items.push(Item::Span('A', 'Z'));
                    }
                    "alnum" => {
                        items.push(Item::Span('a', 'z'));
                        items.push(Item::Span('A', 'Z'));
                        items.push(Item::Digit(true));
                    }
                    "xdigit" => {
                        items.push(Item::Digit(true));
                        items.push(Item::Span('a', 'f'));
                        items.push(Item::Span('A', 'F'));
                    }
                    "blank" => {
                        items.push(Item::One(' '));
                        items.push(Item::One('\t'));
                    }
                    // W3-S2: Unmodelled POSIX classes (e.g. negated `^digit`, `cntrl`, `graph`)
                    // must abstain rather than collapsing to `Item::Other`.
                    _ => return None,
                }
                continue;
            }
            let item = self.class_item(c)?;
            let span = self.peek() == Some('-') && self.chars.get(self.pos + 1) != Some(&']');
            if let (Item::One(lo), true) = (&item, span) {
                self.pos += 1;
                let next = self.peek()?;
                self.pos += 1;
                if let Item::One(hi) = self.class_item(next)? {
                    items.push(Item::Span(*lo, hi));
                    continue;
                }
            }
            items.push(item);
        }
        Some(Node::Class { negated, items })
    }

    fn escape(&mut self) -> Option<Node> {
        let e = self.peek()?;
        Some(match e {
            'b' | 'B' => {
                self.pos += 1;
                Node::Boundary(e == 'b')
            }
            'A' => {
                self.pos += 1;
                Node::Start
            }
            'z' | 'Z' => {
                self.pos += 1;
                Node::End
            }
            // A back-reference has no context-free sample.
            '1'..='9' | 'k' => return None,
            _ => {
                let item = self.class_item('\\')?;
                match item {
                    Item::One(c) => Node::Char(c),
                    other => Node::Class {
                        negated: false,
                        items: vec![other],
                    },
                }
            }
        })
    }
}

fn parse(pattern: &str) -> Option<Node> {
    // Bound recursive descent even for malformed source literals.
    if pattern.len() > 2048 || pattern.matches('(').count() > 32 {
        return None;
    }
    let mut p = Parser {
        chars: pattern.chars().collect(),
        pos: 0,
    };
    let node = p.alternation()?;
    (p.pos == p.chars.len()).then_some(node)
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn item_matches(item: &Item, c: char) -> bool {
    match item {
        Item::One(x) => *x == c,
        Item::Span(a, b) => (*a..=*b).contains(&c),
        Item::Digit(yes) => c.is_ascii_digit() == *yes,
        Item::Word(yes) => is_word(c) == *yes,
        Item::Space(yes) => c.is_whitespace() == *yes,
        Item::Punct(yes) => c.is_ascii_punctuation() == *yes,
        Item::Other => c.is_alphabetic(),
    }
}

/// All positions where a match of `node` starting at `i` can end.
fn ends(node: &Node, text: &[char], i: usize, fuel: &Cell<usize>) -> BTreeSet<usize> {
    if fuel.get() == 0 {
        return BTreeSet::new();
    }
    fuel.set(fuel.get() - 1);
    let zero = |ok: bool| {
        if ok {
            BTreeSet::from([i])
        } else {
            BTreeSet::new()
        }
    };
    let one = |ok: bool| {
        if ok {
            BTreeSet::from([i + 1])
        } else {
            BTreeSet::new()
        }
    };
    match node {
        Node::Char(c) => one(text.get(i) == Some(c)),
        Node::Any => one(text.get(i).is_some_and(|c| *c != '\n')),
        Node::Class { negated, items } => one(text
            .get(i)
            .is_some_and(|c| items.iter().any(|it| item_matches(it, *c)) != *negated)),
        Node::Start => zero(i == 0),
        Node::End => zero(i == text.len()),
        Node::Boundary(want) => {
            let left = i > 0 && is_word(text[i - 1]);
            let right = text.get(i).is_some_and(|c| is_word(*c));
            zero((left != right) == *want)
        }
        Node::Group(inner) => ends(inner, text, i, fuel),
        Node::Seq(nodes) => nodes.iter().fold(BTreeSet::from([i]), |at, n| {
            at.into_iter()
                .flat_map(|p| ends(n, text, p, fuel))
                .collect()
        }),
        Node::Alt(branches) => branches
            .iter()
            .flat_map(|b| ends(b, text, i, fuel))
            .collect(),
        Node::Repeat { node, min, max } => {
            let mut frontier = BTreeSet::from([i]);
            let mut out = if *min == 0 {
                frontier.clone()
            } else {
                BTreeSet::new()
            };
            let limit = max.unwrap_or(u32::MAX).min(text.len() as u32 + min + 1);
            for round in 1..=limit {
                frontier = frontier
                    .into_iter()
                    .flat_map(|p| ends(node, text, p, fuel))
                    .collect();
                if frontier.is_empty() {
                    break;
                }
                if round >= *min {
                    let before = out.len();
                    out.extend(frontier.iter().copied());
                    if out.len() == before {
                        break;
                    }
                }
            }
            out
        }
        Node::Look {
            ahead,
            negated,
            node,
        } => {
            let hit = if *ahead {
                !ends(node, text, i, fuel).is_empty()
            } else {
                (0..=i).any(|s| ends(node, text, s, fuel).contains(&i))
            };
            zero(hit != *negated)
        }
    }
}

/// Exhaustion is unknown for either side, especially the rejecting matcher.
fn checked_match(node: &Node, text: &str, implicit: Implicit) -> Option<bool> {
    let chars: Vec<char> = text.chars().collect();
    let fuel = Cell::new(50_000);
    let result = match implicit {
        Implicit::None => (0..=chars.len()).any(|i| !ends(node, &chars, i, &fuel).is_empty()),
        Implicit::Start => !ends(node, &chars, 0, &fuel).is_empty(),
        Implicit::Both => ends(node, &chars, 0, &fuel).contains(&chars.len()),
    };
    (fuel.get() > 0).then_some(result)
}
#[cfg(test)]
fn search(node: &Node, text: &str) -> bool {
    checked_match(node, text, Implicit::None).unwrap()
}

/// A shortest-first string for a branch, or `None` when the class is not modelled.
fn sample(node: &Node) -> Option<String> {
    match node {
        Node::Char(c) => Some(c.to_string()),
        Node::Any => Some("a".into()),
        Node::Class { negated, items } => ['a', '0', 'Z', '-', '.', '/', ' ', '_', ':', '#']
            .into_iter()
            .chain(items.iter().filter_map(|i| match i {
                Item::One(c) | Item::Span(c, _) => Some(*c),
                _ => None,
            }))
            .find(|c| items.iter().any(|it| item_matches(it, *c)) != *negated)
            .map(String::from),
        Node::Start | Node::End | Node::Boundary(_) | Node::Look { .. } => Some(String::new()),
        Node::Group(inner) => sample(inner),
        Node::Seq(nodes) => nodes.iter().try_fold(String::new(), |mut s, node| {
            s.push_str(&sample(node)?);
            (s.len() <= 256).then_some(s)
        }),
        Node::Alt(branches) => branches.iter().find_map(sample),
        Node::Repeat { node, min, .. } => {
            let unit = sample(node)?;
            (unit.len().checked_mul(*min as usize)? <= 256).then(|| unit.repeat(*min as usize))
        }
    }
}

fn nodes_of(branch: &Node) -> &[Node] {
    let mut cur = branch;
    loop {
        cur = match cur {
            Node::Group(inner) => inner,
            Node::Seq(nodes) if nodes.len() == 1 => &nodes[0],
            other => {
                break match other {
                    Node::Seq(nodes) => nodes,
                    node => std::slice::from_ref(node),
                };
            }
        };
    }
}

/// Strip matching outer `(...)`, `(?:...)`, `(?<name>...)` or `(?P<name>...)` group wrappers.
fn peel_outer_groups(mut s: &str) -> &str {
    loop {
        if !s.starts_with('(') || !s.ends_with(')') {
            return s;
        }
        let mut depth = 0i32;
        let mut class = false;
        let mut escaped = false;
        let mut wraps_all = true;
        let last = s.len() - 1;
        for (i, c) in s.char_indices() {
            if escaped {
                escaped = false;
                continue;
            }
            match c {
                '\\' => escaped = true,
                '[' => class = true,
                ']' => class = false,
                '(' if !class => depth += 1,
                ')' if !class => {
                    depth -= 1;
                    if depth == 0 && i < last {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if !wraps_all || depth != 0 {
            return s;
        }
        let inner = &s[1..last];
        if let Some(rest) = inner.strip_prefix("?:") {
            s = rest;
        } else if inner.starts_with("?P<")
            || (inner.starts_with("?<") && !inner.starts_with("?<=") && !inner.starts_with("?<!"))
        {
            let Some(gt) = inner.find('>') else {
                return s;
            };
            s = &inner[gt + 1..];
        } else if inner.starts_with('?') {
            return s;
        } else {
            s = inner;
        }
    }
}

/// Letters, digits or a character class: the branch names something, not just punctuation.
fn has_words(node: &Node) -> bool {
    match node {
        Node::Char(c) => c.is_alphanumeric(),
        Node::Class { items, .. } => items.iter().any(|i| match i {
            Item::One(c) | Item::Span(c, _) => c.is_alphanumeric(),
            Item::Digit(_) | Item::Word(_) | Item::Other => true,
            Item::Space(_) | Item::Punct(_) => false,
        }),
        Node::Group(n) => has_words(n),
        Node::Repeat { node, .. } => has_words(node),
        Node::Seq(ns) | Node::Alt(ns) => ns.iter().any(has_words),
        _ => false,
    }
}

fn unbounded(node: Option<&Node>) -> bool {
    match node {
        Some(Node::Repeat { max: None, .. }) => true,
        Some(Node::Group(inner)) => unbounded(nodes_of(inner).last()),
        _ => false,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Implicit {
    None,
    /// `re.match`: every branch already starts at the beginning.
    Start,
    /// `re.fullmatch`.
    Both,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Precedence {
    /// No top-level alternation, or anchors apply to every branch alike.
    Consistent,
    /// `^X|X$`: the edge-trimming idiom.
    Symmetric,
    /// The anchor binds one branch only and the pattern shows it was meant for all of them.
    Divergent { witness: String, grouped: String },
    /// The languages differ, but a union of a prefix and a suffix test is a plausible intent.
    Ambiguous { witness: String, grouped: String },
}

struct Branch<'n> {
    lead: bool,
    trail: bool,
    soft: bool,
    core: &'n [Node],
}

/// Recheck the supplied input, including any implicit anchors supplied by the host API.
pub fn distinguishes(pattern: &str, grouped: &str, text: &str, implicit: Implicit) -> bool {
    let (Some(original), Some(fixed)) = (parse(pattern), parse(grouped)) else {
        return false;
    };
    if text.len() > 512 {
        return false;
    }
    checked_match(&original, text, implicit) == Some(true)
        && checked_match(&fixed, text, implicit) == Some(false)
}

fn has_inline_flag_group(pattern: &str) -> bool {
    let bytes = pattern.as_bytes();
    let mut i = 0;
    let mut in_class = false;
    let mut escaped = false;
    while i < bytes.len() {
        if escaped {
            escaped = false;
            i += 1;
            continue;
        }
        match bytes[i] {
            b'\\' => escaped = true,
            b'[' => in_class = true,
            b']' => in_class = false,
            b'(' if !in_class
                && bytes.get(i + 1) == Some(&b'?')
                && bytes.get(i + 2).is_some_and(|b| {
                    (b.is_ascii_alphabetic() && (*b != b'P' || bytes.get(i + 3) != Some(&b'<')))
                        || matches!(*b, b'-' | b'#' | b'>')
                }) =>
            {
                return true;
            }
            _ => {}
        }
        i += 1;
    }
    false
}

pub fn anchor_precedence(pattern: &str, implicit: Implicit) -> Option<Precedence> {
    if pattern.contains("\\p") || pattern.contains("\\P") || has_inline_flag_group(pattern) {
        return None;
    }
    let mut root = parse(pattern)?;
    loop {
        root = match root {
            Node::Group(inner) => *inner,
            Node::Seq(mut nodes) if nodes.len() == 1 => nodes.remove(0),
            other => {
                root = other;
                break;
            }
        };
    }
    let Node::Alt(raw) = &root else {
        return Some(Precedence::Consistent);
    };
    let branches: Vec<Branch<'_>> = raw
        .iter()
        .map(|b| {
            let mut core = nodes_of(b);
            let lead = matches!(core.first(), Some(Node::Start));
            core = &core[usize::from(lead)..];
            let trail = matches!(core.last(), Some(Node::End));
            core = &core[..core.len() - usize::from(trail)];
            Branch {
                lead: lead || implicit != Implicit::None,
                trail: trail || implicit == Implicit::Both,
                soft: matches!(
                    core.first(),
                    Some(Node::Boundary(_) | Node::Look { ahead: false, .. })
                ) || matches!(
                    core.last(),
                    Some(Node::Boundary(_) | Node::Look { ahead: true, .. })
                ),
                core,
            }
        })
        .collect();
    let leads = branches.iter().filter(|b| b.lead).count();
    let trails = branches.iter().filter(|b| b.trail).count();
    let n = branches.len();
    let mixed_lead = leads > 0 && leads < n;
    let mixed_trail = trails > 0 && trails < n;
    if !mixed_lead && !mixed_trail {
        return Some(Precedence::Consistent);
    }
    let (first, last) = (branches.first()?, branches.last()?);
    // W3-S1: Require strict opposite-edge anchors (`^X|X$` or `X$|^X`); same-core
    // `/^admin|admin/` or `/^admin$|admin/` are NOT symmetric!
    let opposite_edges = (first.lead && !first.trail && !last.lead && last.trail)
        || (!first.lead && first.trail && last.lead && !last.trail);
    if n == 2 && opposite_edges && first.core == last.core {
        return Some(Precedence::Symmetric);
    }
    let cores: Vec<Node> = branches
        .iter()
        .map(|b| Node::Seq(b.core.to_vec()))
        .collect();
    let mut wrapped = Vec::new();
    if leads > 0 {
        wrapped.push(Node::Start);
    }
    wrapped.push(Node::Group(Box::new(Node::Alt(cores.clone()))));
    if trails > 0 {
        wrapped.push(Node::End);
    }
    let grouped_node = Node::Seq(wrapped);
    let witness = branches
        .iter()
        .zip(&cores)
        .filter(|(b, _)| (mixed_lead && !b.lead) || (mixed_trail && !b.trail))
        .filter_map(|(b, core)| {
            let text = sample(core)?;
            ["zz", "~~", "00", "  "].iter().find_map(|junk| {
                let left = if b.lead { "" } else { junk };
                let right = if b.trail { "" } else { junk };
                [
                    format!("{left}{text}"),
                    format!("{text}{right}"),
                    format!("{left}{text}{right}"),
                ]
                .into_iter()
                .find(|w| {
                    checked_match(&root, w, implicit) == Some(true)
                        && checked_match(&grouped_node, w, implicit) == Some(false)
                })
            })
        })
        .next()?;
    let unwrapped_pattern = peel_outer_groups(pattern);
    let alternatives: Vec<&str> = split_top(unwrapped_pattern);
    let bare: Vec<&str> = alternatives
        .iter()
        .map(|a| peel_outer_groups(a))
        .map(|a| a.strip_prefix('^').unwrap_or(a))
        .map(|a| match a.strip_suffix('$') {
            Some(core) if !core.ends_with('\\') => core,
            _ => a,
        })
        .collect();
    let grouped = format!(
        "{}(?:{}){}",
        if leads > 0 { "^" } else { "" },
        bare.join("|"),
        if trails > 0 { "$" } else { "" }
    );
    if !distinguishes(pattern, &grouped, &witness, implicit) {
        return None;
    }
    // Only the outermost branches carry an anchor, as if the author read `^ ... $` around the list.
    let start_ok = !mixed_lead || (leads == 1 && first.lead);
    let end_ok = !mixed_trail || (trails == 1 && last.trail);
    let whole_branch = branches.iter().any(|b| b.lead && b.trail) && implicit != Implicit::Both;
    // `^text/(a|b)|[/+](json|xml)`: a branch that opens with a separator tests the inside of a
    // word on purpose, so anchoring it as well would make it useless.
    let names_a_word = |b: &Branch<'_>| {
        (!mixed_lead || b.lead || b.core.first().is_some_and(has_words))
            && (!mixed_trail || b.trail || b.core.last().is_some_and(has_words))
    };
    let named = branches
        .iter()
        .all(|b| !b.soft && b.core.iter().any(has_words) && names_a_word(b));
    let one_sided = !(mixed_lead && mixed_trail);
    // In a yes/no search `\d+` at an open edge accepts exactly what `\d` does. Writing the
    // quantifier there shows the author believed that edge was bounded.
    let dead_quantifier = unbounded(first.core.last()) || unbounded(last.core.first());
    let divergent = start_ok
        && end_ok
        && named
        && !(whole_branch && implicit == Implicit::None)
        && (one_sided || n >= 3 || dead_quantifier);
    Some(if divergent {
        Precedence::Divergent { witness, grouped }
    } else {
        Precedence::Ambiguous { witness, grouped }
    })
}

/// Split a pattern at `|` outside groups and classes.
fn split_top(pattern: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let (mut depth, mut class, mut escaped, mut start) = (0i32, false, false, 0);
    for (i, c) in pattern.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        match c {
            '\\' => escaped = true,
            '[' => class = true,
            ']' => class = false,
            '(' if !class => depth += 1,
            ')' if !class => depth -= 1,
            '|' if !class && depth == 0 => {
                parts.push(&pattern[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&pattern[start..]);
    parts
}

#[cfg(test)]
mod tests {
    use super::*;

    fn law(p: &str) -> Precedence {
        anchor_precedence(p, Implicit::None).unwrap()
    }

    #[test]
    fn matcher_exhaustion_is_not_a_rejection() {
        let expensive = "^((a*)*)*z$";
        let input = "a".repeat(160);
        assert_eq!(
            checked_match(&parse(expensive).unwrap(), &input, Implicit::None),
            None
        );
        assert!(!distinguishes("a", expensive, &input, Implicit::None));
    }

    #[test]
    fn matcher_agrees_with_known_languages() {
        for (p, text, want) in [
            (r"^a+b?$", "aaab", true),
            (r"^a+b?$", "aabb", false),
            (r"(foo|ba[rz]){2}", "xbarfoo", true),
            (r"^[^/]+\.js$", "a/b.js", false),
            (r"\bcat\b", "concat", false),
            (r"(?<!\.)js", ".js", false),
            (r"(?i)\d{2,3}x", "12x", true),
        ] {
            assert_eq!(search(&parse(p).unwrap(), text), want, "{p} on {text}");
        }
    }

    #[test]
    fn misplaced_anchor_yields_a_matched_witness() {
        for p in [
            "^http:|https:",
            r"^\d+|[a-z]+$",
            "^apple|banana|peach$",
            "^admin|root",
            "png|jpe?g$",
        ] {
            let Precedence::Divergent { witness, grouped } = law(p) else {
                panic!("{p}: {:?}", law(p));
            };
            assert!(search(&parse(p).unwrap(), &witness), "{p} {witness}");
            assert!(
                !search(&parse(&grouped).unwrap(), &witness),
                "{grouped} {witness}"
            );
        }
    }

    #[test]
    fn grouped_trimming_and_fully_anchored_patterns_are_clean() {
        for p in ["^(?:a|b)$", "^a$|^b$", "a|b", "^(foo|bar)", "(a|b)c$"] {
            assert_eq!(law(p), Precedence::Consistent, "{p}");
        }
        assert_eq!(law(r"^\s+|\s+$"), Precedence::Symmetric);
        assert_eq!(law("^-+|-+$"), Precedence::Symmetric);
    }

    #[test]
    fn prefix_or_suffix_unions_stay_undecided() {
        for p in [
            "^test_|_test$",
            r"^#|javascript:",
            r"^\s*$|foo",
            r"^\.|~$",
            r"^a|\bfoo",
            r"^text\/(?:plain|html)|(?:\/|\+)(?:json|xml)\s*(?:;|$)",
            r"^image/\w+|[/+]xml|yaml",
        ] {
            assert!(
                matches!(law(p), Precedence::Ambiguous { .. }),
                "{p}: {:?}",
                law(p)
            );
        }
    }

    #[test]
    fn implicit_anchors_of_the_call_are_respected() {
        assert_eq!(
            anchor_precedence("^a|b", Implicit::Start),
            Some(Precedence::Consistent)
        );
        assert_eq!(
            anchor_precedence("^a|b$", Implicit::Both),
            Some(Precedence::Consistent)
        );
        assert!(matches!(
            anchor_precedence("foo|bar|baz$", Implicit::Start),
            Some(Precedence::Divergent { .. })
        ));
    }
}
