//! Lift straight-line, same-width unsigned Rust expressions to Nat. For
//! ordinary subtraction and addition include *separate* no-wrap goals.
//! Saturating subtraction has Nat semantics, so it needs no such premise.
use super::lex::{self, Kind, close_of};
use super::module::{Func, Module};
use crate::slicer::SourceFile;

pub(super) fn max_value(ty: &str) -> Option<u64> {
    Some(match ty {
        "u8" => u8::MAX.into(),
        "u16" => u16::MAX.into(),
        "u32" => u32::MAX.into(),
        "u64" => u64::MAX,
        _ => return None,
    })
}

struct Expression<'m, 'a> {
    m: &'m Module<'a>,
    f: &'m Func<'a>,
    max: u64,
    side: Vec<String>,
    total_primitive: bool,
}

impl Expression<'_, '_> {
    fn parse(&mut self, a: usize, b: usize, depth: usize) -> Option<String> {
        if a >= b || depth > 12 || b - a > 64 {
            return None;
        }
        let m = self.m;
        let mut op = None;
        let mut dot = None;
        let mut i = a;
        while i < b {
            match m.text(i) {
                "(" => {
                    i = close_of(&m.toks, i).filter(|end| *end <= b)?;
                    continue;
                }
                "+" | "-" => op = Some(i),
                "*" | "/" | "%" if op.is_none_or(|j| !matches!(m.text(j), "+" | "-")) => {
                    op = Some(i)
                }
                "." => dot = Some(i),
                _ => {}
            }
            i += 1;
        }
        if let Some(k) = op {
            let l = self.parse(a, k, depth + 1)?;
            let r = self.parse(k + 1, b, depth + 1)?;
            let operator = m.text(k);
            let expr = format!("({l}{operator}{r})");
            let guard = match operator {
                "-" => format!("{l} >= {r}"),
                "/" | "%" => format!("{r} != 0"),
                _ => format!("{expr} <= {}", self.max),
            };
            self.side.push(guard);
            return Some(expr);
        }
        if let Some(k) = dot {
            if k + 2 >= b || m.text(k + 2) != "(" || close_of(&m.toks, k + 2)? != b {
                return None;
            }
            let l = self.parse(a, k, depth + 1)?;
            let r = self.parse(k + 3, b - 1, depth + 1)?;
            self.total_primitive = true;
            return Some(match m.text(k + 1) {
                name @ ("max" | "min") => format!("{name}({l},{r})"),
                "saturating_sub" => format!("sat_sub({l},{r})"),
                _ => return None,
            });
        }
        if m.text(a) == "(" && close_of(&m.toks, a)? == b {
            return self.parse(a + 1, b - 1, depth + 1);
        }
        if b != a + 1 {
            return None;
        }
        let token = &m.toks[a];
        if token.kind == Kind::Num {
            let n = token.text.replace('_', "").parse::<u64>().ok()?;
            return (n <= self.max).then(|| n.to_string());
        }
        self.f
            .params
            .iter()
            .find(|p| m.ident(a) == Some(p.name))
            .map(|p| p.name.to_string())
    }
}

fn goals(m: &Module<'_>, f: &Func<'_>, ensures: Option<&str>) -> Option<Vec<String>> {
    let max = max_value(&f.ret)?;
    if f.params.is_empty()
        || f.params.len() > 8
        || f.params
            .iter()
            .any(|p| p.ty != f.ret || p.name.is_empty() || p.name == "result")
    {
        return None;
    }
    let mut model = Expression {
        m,
        f,
        max,
        side: vec![],
        total_primitive: false,
    };
    let (mut start, mut end) = f.body;
    if m.text(start) == "return" {
        start += 1;
        if m.text(end.checked_sub(1)?) == ";" {
            end -= 1;
        }
    }
    let expr = model.parse(start, end, 0)?;
    if ensures.is_none() && !model.total_primitive {
        return Some(vec![]);
    }
    let mut assumptions = f
        .params
        .iter()
        .map(|p| format!("{} <= {max} -> ", p.name))
        .collect::<String>();
    if let Some(contract) = ensures {
        let (premises, post) = match (contract.rfind("->"), contract.rfind('→')) {
            (Some(a), Some(b)) if a >= b => (&contract[..a], &contract[a + 2..]),
            (_, Some(b)) => (&contract[..b], &contract[b + '→'.len_utf8()..]),
            (Some(a), None) => (&contract[..a], &contract[a + 2..]),
            (None, None) => ("", contract),
        };
        // Reject unbound variables in `deepbug-ensures:` premises/post (e.g. `z < 0 -> ...`
        // where `z` is not a function parameter), which would otherwise be universally quantified
        // and allow vacuous proofs.
        let idents_bound = |text: &str, allow_result: bool| -> bool {
            let mut word = String::new();
            for c in text.chars().chain([' ']) {
                if c.is_ascii_alphanumeric() || c == '_' {
                    word.push(c);
                    continue;
                }
                if !word.is_empty() && !word.as_bytes()[0].is_ascii_digit() {
                    let allowed = matches!(word.as_str(), "max" | "min" | "sat_sub")
                        || (allow_result && word == "result")
                        || f.params.iter().any(|p| p.name == word);
                    if !allowed {
                        return false;
                    }
                }
                word.clear();
            }
            true
        };
        if !idents_bound(premises, false) || !idents_bound(post, true) {
            return None;
        }
        if !premises.is_empty() {
            assumptions.push_str(&format!("{premises} -> "));
        }
        let mut substituted = String::new();
        let mut uses_result = false;
        let mut word = String::new();
        for c in post.chars().chain([' ']) {
            if c.is_alphanumeric() || c == '_' {
                word.push(c);
                continue;
            }
            if word == "result" {
                substituted.push_str(&expr);
                uses_result = true;
            } else {
                substituted.push_str(&word);
            }
            word.clear();
            substituted.push(c);
        }
        if !uses_result {
            return None;
        }
        model.side.push(substituted.trim().to_string());
    }
    model.side.push(format!("{expr} <= {max}"));
    Some(
        model
            .side
            .into_iter()
            .map(|goal| format!("{assumptions}{goal}"))
            .collect(),
    )
}

pub(crate) fn contracts(file: &SourceFile) -> Result<Vec<(String, String)>, String> {
    if file.lang != "rust" {
        return Ok(vec![]);
    }
    let src = file.lines.join("\n");
    let Some(m) = Module::build(file, &src) else {
        return Ok(vec![]);
    };
    let mut out = Vec::new();
    let mut attached = 0;
    // Only the lexer tells a comment from the same text inside a raw string.
    let annotations = lex::annotations(file.lang, &src, &["deepbug-ensures:"]);
    for f in &m.funcs {
        // For an n-bit signed input the largest magnitude is 2^(n-1).
        if let [arg] = f.params.as_slice()
            && let Some(bits) = arg.ty.strip_prefix('i').and_then(|s| s.parse::<u32>().ok())
            && matches!(bits, 8 | 16 | 32 | 64)
            && f.ret == format!("u{bits}")
            && super::module::join(&m.toks, f.body.0, f.body.1)
                == format!("{}.unsigned_abs()", arg.name)
            && let Some(limit) = max_value(&f.ret)
        {
            let origin = format!(
                "{}:{} {} unsigned_abs range",
                file.rel_path,
                f.line + 1,
                f.name
            );
            out.push((
                origin,
                format!(
                    "magnitude <= {} -> magnitude <= {limit}",
                    1u64 << (bits - 1)
                ),
            ));
        }
        // S-14b: Allow blank lines, `#[...]` attributes (e.g. `#[inline]`), and `///` doc comments
        // between `// deepbug-ensures:` and the attached function signature.
        let ensures = annotations
            .iter()
            .find(|(line, ..)| {
                if *line >= f.line {
                    return false;
                }
                ((*line + 1)..f.line).all(|mid| {
                    let t = file.lines.get(mid).map_or("", |l| l.trim());
                    t.is_empty()
                        || t.starts_with("#[")
                        || t.starts_with("///")
                        || t.starts_with("//!")
                })
            })
            .map(|(.., text)| *text);
        let origin = format!("{}:{} {}", file.rel_path, f.line + 1, f.name);
        if ensures.is_some() {
            attached += 1;
        }
        match goals(&m, f, ensures) {
            Some(items) => out.extend(items.into_iter().map(|s| (origin.clone(), s))),
            None if ensures.is_some() => {
                return Err(format!(
                    "{origin}: unsupported body or missing result in ensures"
                ));
            }
            _ => {}
        }
    }
    if attached != annotations.len() {
        return Err(format!("{}: unattached deepbug-ensures", file.rel_path));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn source_changes_the_claim_and_machine_arithmetic_has_side_conditions() {
        let parse = |body: &str| {
            contracts(&SourceFile {
                rel_path: "f.rs".into(),
                lang: "rust",
                lines: vec![
                    "// deepbug-ensures: result <= x".into(),
                    format!("pub fn prev(x: u8) -> u8 {{ {body} }}"),
                ],
            })
        };
        let checked = parse("x - 1").unwrap();
        assert!(checked.iter().any(|(_, s)| s.contains("x >= 1")));
        let sat = parse("x.saturating_sub(1)").unwrap();
        assert!(!sat.iter().any(|(_, s)| s.contains("x >= 1")));
        assert!(
            sat.iter()
                .any(|(_, s)| s == "x <= 255 -> sat_sub(x,1) <= x")
        );
        assert!(parse("unsafe_unknown(x)").is_err());
        assert!(
            parse("x.max(1) - 1")
                .unwrap()
                .iter()
                .any(|(_, s)| s.contains("max(x,1) >= 1"))
        );
    }
}
