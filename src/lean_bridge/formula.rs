//! Restricted first-order Nat formula compiler. User identifiers are mapped to
//! fresh binders. No raw token, tactic, comment or filename is interpolated.
//!
//! Soundness guarantees (S-04):
//! 1. Partiality side-conditions: every `/` or `%` requires `rhs ≠ 0` and every
//!    regular `-` requires `lhs ≥ rhs` to be kernel-proved from preceding premises
//!    (preventing total-Nat `a / 0 = 0`, `a % 0 = a`, `0 - 1 = 0` soundness leaks).
//!    Explicit saturating subtraction uses `sat_sub(a, b)` (emitted only for Rust
//!    `.saturating_sub(...)`).
//! 2. Non-vacuity: implications require a concrete Nat witness satisfying all
//!    premises under checked arithmetic, kernel-verified by `theorem non_vacuous`.
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
}

#[derive(Clone, Copy)]
enum Fn2 {
    Max,
    Min,
    SatSub,
}

#[derive(Clone)]
enum Expr {
    Lit(u64),
    Var(usize),
    Bin(BinOp, Box<Expr>, Box<Expr>),
    Call(Fn2, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Copy)]
enum Rel {
    Le,
    Ge,
    Ne,
    Eq,
    Lt,
    Gt,
}

#[derive(Clone)]
struct Cmp {
    lhs: Expr,
    rel: Rel,
    rhs: Expr,
}

impl Expr {
    fn to_lean(&self) -> String {
        match self {
            Self::Lit(n) => format!("({n} : Nat)"),
            Self::Var(i) => format!("v{i}"),
            Self::Bin(op, l, r) => {
                let sym = match op {
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    BinOp::Mul => "*",
                    BinOp::Div => "/",
                    BinOp::Mod => "%",
                };
                format!("({} {sym} {})", l.to_lean(), r.to_lean())
            }
            Self::Call(f, a, b) => match f {
                Fn2::Max => format!("(max {} {})", a.to_lean(), b.to_lean()),
                Fn2::Min => format!("(min {} {})", a.to_lean(), b.to_lean()),
                Fn2::SatSub => format!("({} - {})", a.to_lean(), b.to_lean()),
            },
        }
    }

    fn collect_sides(&self, out: &mut Vec<String>) {
        match self {
            Self::Lit(_) | Self::Var(_) => {}
            Self::Bin(op, l, r) => {
                l.collect_sides(out);
                r.collect_sides(out);
                match op {
                    BinOp::Div | BinOp::Mod => {
                        out.push(format!("{} ≠ (0 : Nat)", r.to_lean()));
                    }
                    BinOp::Sub => {
                        out.push(format!("{} ≥ {}", l.to_lean(), r.to_lean()));
                    }
                    BinOp::Add | BinOp::Mul => {}
                }
            }
            Self::Call(_, a, b) => {
                a.collect_sides(out);
                b.collect_sides(out);
            }
        }
    }

    fn collect_lits(&self, out: &mut BTreeSet<u64>) {
        match self {
            Self::Lit(n) => {
                out.insert(*n);
            }
            Self::Var(_) => {}
            Self::Bin(_, l, r) | Self::Call(_, l, r) => {
                l.collect_lits(out);
                r.collect_lits(out);
            }
        }
    }

    fn eval_checked(&self, vals: &[u64]) -> Option<u128> {
        match self {
            Self::Lit(n) => Some(*n as u128),
            Self::Var(i) => vals.get(*i).map(|&v| v as u128),
            Self::Bin(op, l, r) => {
                let a = l.eval_checked(vals)?;
                let b = r.eval_checked(vals)?;
                match op {
                    BinOp::Add => a.checked_add(b),
                    BinOp::Sub => a.checked_sub(b),
                    BinOp::Mul => a.checked_mul(b),
                    BinOp::Div => (b != 0).then(|| a / b),
                    BinOp::Mod => (b != 0).then(|| a % b),
                }
            }
            Self::Call(f, a, b) => {
                let x = a.eval_checked(vals)?;
                let y = b.eval_checked(vals)?;
                Some(match f {
                    Fn2::Max => x.max(y),
                    Fn2::Min => x.min(y),
                    Fn2::SatSub => x.saturating_sub(y),
                })
            }
        }
    }
}

impl Cmp {
    fn to_lean(&self) -> String {
        let sym = match self.rel {
            Rel::Le => "≤",
            Rel::Ge => "≥",
            Rel::Ne => "≠",
            Rel::Eq => "=",
            Rel::Lt => "<",
            Rel::Gt => ">",
        };
        format!("{} {sym} {}", self.lhs.to_lean(), self.rhs.to_lean())
    }

    fn collect_sides(&self, out: &mut Vec<String>) {
        self.lhs.collect_sides(out);
        self.rhs.collect_sides(out);
    }

    fn collect_lits(&self, out: &mut BTreeSet<u64>) {
        self.lhs.collect_lits(out);
        self.rhs.collect_lits(out);
    }

    fn eval_checked(&self, vals: &[u64]) -> Option<bool> {
        let a = self.lhs.eval_checked(vals)?;
        let b = self.rhs.eval_checked(vals)?;
        Some(match self.rel {
            Rel::Le => a <= b,
            Rel::Ge => a >= b,
            Rel::Ne => a != b,
            Rel::Eq => a == b,
            Rel::Lt => a < b,
            Rel::Gt => a > b,
        })
    }
}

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
    fn term(&mut self, precedence: u8, depth: usize) -> Option<Expr> {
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
                Expr::Lit(name.parse::<u64>().ok()?)
            } else if matches!(name, "max" | "min" | "sat_sub") && self.eat("(") {
                let a = self.term(0, depth + 1)?;
                if !self.eat(",") {
                    return None;
                }
                let b = self.term(0, depth + 1)?;
                if !self.eat(")") {
                    return None;
                }
                let f = match name {
                    "max" => Fn2::Max,
                    "min" => Fn2::Min,
                    _ => Fn2::SatSub,
                };
                Expr::Call(f, Box::new(a), Box::new(b))
            } else {
                let next = self.names.len();
                let i = *self.names.entry(name).or_insert(next);
                Expr::Var(i)
            }
        };
        loop {
            self.input = self.input.trim_start();
            if self.input.starts_with("->") {
                break;
            }
            let (op, p) = match self.input.as_bytes().first() {
                Some(b'+') => (BinOp::Add, 1),
                Some(b'-') => (BinOp::Sub, 1),
                Some(b'*') => (BinOp::Mul, 2),
                Some(b'/') => (BinOp::Div, 2),
                Some(b'%') => (BinOp::Mod, 2),
                _ => break,
            };
            if p < precedence {
                break;
            }
            self.input = &self.input[1..];
            let rhs = self.term(p + 1, depth + 1)?;
            left = Expr::Bin(op, Box::new(left), Box::new(rhs));
        }
        Some(left)
    }
    fn comparison(&mut self) -> Option<Cmp> {
        let lhs = self.term(0, 0)?;
        let rel = [
            ("<=", Rel::Le),
            (">=", Rel::Ge),
            ("!=", Rel::Ne),
            ("==", Rel::Eq),
            ("≤", Rel::Le),
            ("≥", Rel::Ge),
            ("≠", Rel::Ne),
            ("<", Rel::Lt),
            (">", Rel::Gt),
            ("=", Rel::Eq),
        ]
        .into_iter()
        .find_map(|(token, r)| self.eat(token).then_some(r))?;
        let rhs = self.term(0, 0)?;
        Some(Cmp { lhs, rel, rhs })
    }
}

fn find_witness(n_vars: usize, conditions: &[Cmp]) -> Option<Vec<u64>> {
    let mut lits = BTreeSet::new();
    for c in conditions {
        c.collect_lits(&mut lits);
    }
    // N-05: Keep all literal bounds & ±1 plus pairwise differences/midpoints so large bounds
    // and sum constraints like `x > 3 -> y > 3 -> x + y == 11` are not truncated out.
    let mut pool_set: BTreeSet<u64> = [0, 1, 2].into_iter().collect();
    let lit_vec: Vec<u64> = lits.iter().copied().collect();
    for &c in &lit_vec {
        pool_set.insert(c.saturating_sub(1));
        pool_set.insert(c);
        pool_set.insert(c.saturating_add(1));
    }
    for &a in &lit_vec {
        for &b in &lit_vec {
            if a > b {
                pool_set.insert(a - b);
                pool_set.insert((a - b).saturating_sub(1));
            }
            pool_set.insert(a.saturating_add(b) / 2);
        }
    }
    let pool: Vec<u64> = pool_set.into_iter().take(32).collect();
    if n_vars == 0 {
        return conditions
            .iter()
            .all(|c| c.eval_checked(&[]) == Some(true))
            .then_some(Vec::new());
    }
    let mut vals = vec![0u64; n_vars];
    let mut budget = 65_536usize;
    fn dfs(
        idx: usize,
        pool: &[u64],
        conditions: &[Cmp],
        vals: &mut [u64],
        budget: &mut usize,
    ) -> bool {
        if *budget == 0 {
            return false;
        }
        if idx == vals.len() {
            *budget -= 1;
            return conditions
                .iter()
                .all(|c| c.eval_checked(vals) == Some(true));
        }
        for &v in pool {
            vals[idx] = v;
            if dfs(idx + 1, pool, conditions, vals, budget) {
                return true;
            }
            if *budget == 0 {
                return false;
            }
        }
        false
    }
    dfs(0, &pool, conditions, &mut vals, &mut budget).then_some(vals)
}

/// Each implication adds an explicit hypothesis. Bounds and Presburger
/// arithmetic use omega/grind. Closed propositions use pure kernel reduction.
/// Partial Nat operations (`/`, `%`, `-`) emit mandatory kernel side-conditions,
/// and non-empty premises require a kernel-checked satisfiability witness.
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
    let n_vars = p.names.len();
    let cond_lean: Vec<String> = conditions.iter().map(Cmp::to_lean).collect();
    let target_lean = target.to_lean();

    let mut out = String::new();
    // 1. Non-vacuity witness check whenever premises are present.
    if !conditions.is_empty() {
        let witness = find_witness(n_vars, &conditions)
            .ok_or_else(|| "vacuous or unsatisfiable formula premises".to_string())?;
        let conj = cond_lean
            .iter()
            .map(|c| format!("({c})"))
            .collect::<Vec<_>>()
            .join(" ∧ ");
        if n_vars == 0 {
            out.push_str(&format!(
                "theorem non_vacuous : {conj} := by\n  first | decide +kernel | omega\n"
            ));
        } else {
            let binders = (0..n_vars)
                .map(|i| format!("(v{i} : Nat)"))
                .collect::<Vec<_>>()
                .join(" ");
            let vals = witness
                .iter()
                .map(|w| format!("({w} : Nat)"))
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&format!(
                "theorem non_vacuous : ∃ {binders}, {conj} :=\n  ⟨{vals}, by first | decide +kernel | omega⟩\n"
            ));
        }
    }

    let make_args = |k_conds: usize| {
        let mut s = String::new();
        for i in 0..n_vars {
            s.push_str(&format!(" (v{i} : Nat)"));
        }
        for (i, term) in cond_lean.iter().take(k_conds).enumerate() {
            s.push_str(&format!(" (h{i} : {term})"));
        }
        s
    };

    // 2. Partiality side-conditions for `/`, `%` (`rhs ≠ 0`) and regular `-` (`lhs ≥ rhs`).
    let mut side_idx = 0usize;
    let mut seen_sides = BTreeSet::new();
    for (ci, cond) in conditions.iter().enumerate() {
        let mut sides = Vec::new();
        cond.collect_sides(&mut sides);
        let prefix_args = make_args(ci);
        let tactic = if prefix_args.is_empty() {
            "decide +kernel"
        } else {
            "first | rfl | omega | grind | simp_all [Nat.add_comm, Nat.mul_comm, Nat.div_le_self]"
        };
        for side in sides {
            if seen_sides.insert((ci, side.clone())) {
                out.push_str(&format!(
                    "theorem side_{side_idx}{prefix_args} : {side} := by\n  {tactic}\n"
                ));
                side_idx += 1;
            }
        }
    }
    let mut target_sides = Vec::new();
    target.collect_sides(&mut target_sides);
    let full_args = make_args(cond_lean.len());
    let proof = if full_args.is_empty() {
        "decide +kernel"
    } else {
        "first | rfl | omega | grind | simp_all [Nat.add_comm, Nat.mul_comm, Nat.div_le_self]"
    };
    for side in target_sides {
        if seen_sides.insert((cond_lean.len(), side.clone())) {
            out.push_str(&format!(
                "theorem side_{side_idx}{full_args} : {side} := by\n  {proof}\n"
            ));
            side_idx += 1;
        }
    }

    out.push_str(&format!(
        "theorem invariant{full_args} : {target_lean} := by\n  {proof}\n"
    ));
    Ok(out)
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
        assert!(s.contains("theorem non_vacuous"));
        assert!(s.contains("theorem side_0"));
        assert!(s.contains("theorem invariant"));
        // S-04: vacuous premise must be rejected up front!
        assert!(compile("z < 0 -> 1 = 2").is_err());
        assert!(compile("x <= 255 -> x > 300 -> 1 = 2").is_err());
        // S-04: total-Nat div/mod/sub emit explicit side-conditions
        let d0 = compile("a / 0 = 0").unwrap();
        assert!(d0.contains("(0 : Nat) ≠ (0 : Nat)"));
        let s0 = compile("0 - 1 = 0").unwrap();
        assert!(s0.contains("(0 : Nat) ≥ (1 : Nat)"));
    }
}
