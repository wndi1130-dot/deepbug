//! Restricted first-order Nat formula compiler. User identifiers are mapped to
//! fresh binders. No raw token, tactic, comment or filename is interpolated.
use std::collections::BTreeMap;

struct Parser<'a> {
    input: &'a str,
    names: BTreeMap<&'a str, usize>,
    fuel: usize,
}
impl Parser<'_> {
    fn eat(&mut self, token: &str) -> bool {
        self.input = self.input.trim_start();
        if let Some(rest) = self.input.strip_prefix(token) {
            self.input = rest;
            true
        } else {
            false
        }
    }
    fn term(&mut self, precedence: u8, depth: usize) -> Option<String> {
        self.fuel = self.fuel.checked_sub(1)?;
        if depth > 24 {
            return None;
        }
        self.input = self.input.trim_start();
        let mut left = if self.eat("(") {
            let v = self.term(0, depth + 1)?;
            if !self.eat(")") {
                return None;
            }
            v
        } else {
            let n = self
                .input
                .bytes()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == b'_')
                .count();
            if n == 0 || n > 64 {
                return None;
            }
            let (name, rest) = self.input.split_at(n);
            self.input = rest;
            if name.as_bytes()[0].is_ascii_digit() {
                format!("({} : Nat)", name.parse::<u64>().ok()?)
            } else if matches!(name, "max" | "min") && self.eat("(") {
                let a = self.term(0, depth + 1)?;
                if !self.eat(",") {
                    return None;
                }
                let b = self.term(0, depth + 1)?;
                if !self.eat(")") {
                    return None;
                }
                format!("({name} {a} {b})")
            } else {
                let next = self.names.len();
                let i = self.names.entry(name).or_insert(next);
                format!("v{i}")
            }
        };
        loop {
            self.input = self.input.trim_start();
            if self.input.starts_with("->") {
                break;
            }
            let (op, p) = match self.input.as_bytes().first() {
                Some(b'+') => ("+", 1),
                Some(b'-') => ("-", 1),
                Some(b'*') => ("*", 2),
                Some(b'/') => ("/", 2),
                Some(b'%') => ("%", 2),
                _ => break,
            };
            if p < precedence {
                break;
            }
            self.input = &self.input[1..];
            let rhs = self.term(p + 1, depth + 1)?;
            left = format!("({left} {op} {rhs})");
        }
        Some(left)
    }
    fn comparison(&mut self) -> Option<String> {
        let left = self.term(0, 0)?;
        let op = [
            ("<=", "≤"),
            (">=", "≥"),
            ("!=", "≠"),
            ("==", "="),
            ("≤", "≤"),
            ("≥", "≥"),
            ("≠", "≠"),
            ("<", "<"),
            (">", ">"),
            ("=", "="),
        ]
        .into_iter()
        .find_map(|(token, lean)| self.eat(token).then_some(lean))?;
        let right = self.term(0, 0)?;
        Some(format!("{left} {op} {right}"))
    }
}

/// Each implication adds an explicit hypothesis. Bounds and Presburger
/// arithmetic use omega. Closed propositions use kernel reduction.
pub(super) fn compile(input: &str) -> Result<String, String> {
    if input.len() > 2048 {
        return Err("formula too large".into());
    }
    let mut p = Parser {
        input,
        names: BTreeMap::new(),
        fuel: 160,
    };
    let mut conditions = Vec::new();
    let target = loop {
        let term = p
            .comparison()
            .ok_or_else(|| format!("bad Nat formula at byte {}", input.len() - p.input.len()))?;
        if p.eat("->") || p.eat("→") {
            conditions.push(term);
        } else {
            break term;
        }
    };
    if !p.input.trim().is_empty() {
        return Err(format!(
            "unexpected formula suffix at byte {}",
            input.len() - p.input.len()
        ));
    }
    let mut args = String::new();
    for i in 0..p.names.len() {
        args.push_str(&format!(" (v{i} : Nat)"));
    }
    for (i, term) in conditions.iter().enumerate() {
        args.push_str(&format!(" (h{i} : {term})"));
    }
    let proof = if args.is_empty() {
        "decide"
    } else {
        "first | rfl | omega | simp_all [Nat.add_comm, Nat.mul_comm]"
    };
    Ok(format!(
        "theorem invariant{args} : {target} := by\n  {proof}\n"
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn fixed_grammar_has_no_lean_escape_hatch() {
        for s in [
            "1 = 2 := by sorry",
            "a = a\n#eval 5",
            "1 = 1 /-",
            "1 = -1",
            "0 = 0 --",
            "1 = 1\naxiom p : False",
            "x",
            "(x = 1",
        ] {
            assert!(compile(s).is_err(), "{s}");
        }
        let s = compile("a >= b -> (a-b)+b = a").unwrap();
        assert!(s.contains("h0 : v0 ≥ v1") && s.contains("((v0 - v1) + v1) = v0"));
    }
}
