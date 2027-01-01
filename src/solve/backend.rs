//! Provider adapters return source plus optional *inputs*. The model never
//! selects a command, an expected answer, an edit path or an oracle weight.
use crate::execution::{self, Scratch};
use crate::json;
use crate::provider::{self, ProviderConfig};
use crate::spec::{self, Value};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::Duration;

#[derive(Debug, Clone)]
pub(super) struct Candidate {
    pub source: String,
    pub inputs: Vec<String>,
}
impl Candidate {
    fn parse(v: &Value) -> Result<Self, String> {
        if let Value::Text(s) = v {
            return Ok(Self::code(s.clone()));
        }
        v.only(&["source", "inputs"])?;
        let inputs = v
            .get("inputs")
            .map(Value::array)
            .transpose()?
            .unwrap_or_default();
        if inputs.len() > 16 {
            return Err("maximum 16 proposed inputs per candidate".into());
        }
        let inputs = inputs
            .iter()
            .map(|i| {
                i.text().and_then(|s| {
                    if s.len() > 4096 {
                        Err("oversized probe".into())
                    } else {
                        Ok(s.to_string())
                    }
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            source: v.field("source")?.to_string(),
            inputs,
        })
    }
    fn code(source: String) -> Self {
        Self {
            source,
            inputs: vec![],
        }
    }
    fn reply(raw: &str) -> Result<Self, String> {
        let clean = provider::strip_thinking_blocks(raw);
        let s = clean.trim();
        let inner = if let Some(rest) = s.strip_prefix("```") {
            let after_tag = rest.split_once('\n').map_or(rest, |(_, body)| body);
            after_tag.strip_suffix("```").unwrap_or(after_tag).trim()
        } else {
            s
        };
        let value = spec::parse(inner)?;
        Self::parse(&value)
    }
}

pub(super) const STRATEGIES: [&str; 8] = [
    "direct guard and minimal control-flow repair",
    "total primitives and checked arithmetic",
    "change the representation or data structure",
    "partition the domain and solve each disjoint case",
    "single-pass state machine with an explicit invariant",
    "invert the mapping or work backwards from the postcondition",
    "immutable construction with commit after validation",
    "canonical normalization before a pure transform",
];

pub(super) enum Backend {
    OpenAi(ProviderConfig),
    DsFast {
        bin: PathBuf,
        model: String,
        timeout: Duration,
    },
    Mock(Vec<Vec<Candidate>>),
    Local,
}

pub(super) struct Request<'a> {
    pub spec: &'a str,
    pub code: &'a str,
    pub feedback: Option<&'a str>,
    pub slot: usize,
    pub round: usize,
}

impl Backend {
    pub fn mock(raw: &str) -> Result<Self, String> {
        let value = spec::parse(raw)?;
        let rounds = if let Some(r) = value.get("rounds") {
            value.only(&["rounds"])?;
            r.array()?
        } else {
            std::slice::from_ref(&value)
        };
        if rounds.is_empty() || rounds.len() > 17 {
            return Err("mock requires 1..17 rounds".into());
        }
        let rounds = rounds
            .iter()
            .map(|r| r.array()?.iter().map(Candidate::parse).collect())
            .collect::<Result<Vec<Vec<_>>, _>>()?;
        Ok(Self::Mock(rounds))
    }

    pub fn request(&self, r: Request<'_>) -> Result<Candidate, String> {
        match self {
            Self::Mock(rounds) => {
                return rounds
                    .get(r.round)
                    .and_then(|v| v.get(r.slot))
                    .cloned()
                    .ok_or_else(|| format!("no fixture at round {}, slot {}", r.round, r.slot));
            }
            Self::Local => return local(r.code, r.slot, r.feedback),
            _ => {}
        }
        let contract = if r.feedback.is_some() { "" } else { r.spec };
        let mut prompt = format!(
            "Return one JSON object {{\"source\":\"complete replacement file\",\"inputs\":[\"raw stdin\"]}}. Preserve tests. No tools. Strategy: {}.\n{}\nSource:\n{}",
            STRATEGIES[r.slot], contract, r.code
        );
        if let Some(witness) = r.feedback {
            prompt.push_str("\nVerifier output:\n");
            prompt.push_str(witness);
        }
        let answer = match self {
            Self::OpenAi(cfg) => provider::chat_complete(cfg, &prompt, r.slot)?.raw_text,
            Self::DsFast {
                bin,
                model,
                timeout,
            } => {
                let dir = Scratch::new()?;
                let root = dir.path();
                let tasks = root.join("tasks.jsonl");
                let result = root.join("results.jsonl");
                let id = format!("solve-{}-{}", r.round, r.slot);
                fs::write(
                    &tasks,
                    format!(
                        "{{\"id\":{},\"prompt\":{}}}\n",
                        json::escape_str(&id),
                        json::escape_str(&prompt)
                    ),
                )
                .map_err(|e| e.to_string())?;
                let mut command = Command::new(bin);
                command
                    .args(["swarm", "--tasks-file"])
                    .arg(&tasks)
                    .arg("--out")
                    .arg(&result)
                    .arg("--cwd")
                    .arg(root)
                    .arg("--allow-root")
                    .arg(root)
                    .arg("--model")
                    .arg(model)
                    .args([
                        "--effort",
                        "high",
                        "--max-tokens",
                        "8192",
                        "--no-tools",
                        "--timeout",
                    ])
                    .arg(timeout.as_secs().max(1).to_string());
                let output = execution::run(&mut command, root, b"", *timeout)?;
                if !output.success() {
                    return Err(super::oracle::diagnostic(&output));
                }
                let raw = fs::read_to_string(result).map_err(|e| e.to_string())?;
                raw.lines()
                    .find(|s| json::extract_str_field(s, "id").as_deref() == Some(id.as_str()))
                    .and_then(|s| {
                        json::extract_str_field(s, "answer")
                            .or_else(|| json::extract_str_field(s, "result"))
                    })
                    .ok_or("missing ds-fast answer for task id")?
            }
            _ => return Err("unsupported backend".into()),
        };
        Candidate::reply(&answer)
    }
}

/// Offline transformations are intentionally narrow. The demo and supplied
/// programs use the same compilation and scoring path, with no canned results.
fn local(source: &str, slot: usize, feedback: Option<&str>) -> Result<Candidate, String> {
    let magnitude = [
        "if x < 0 { (-x) as u64 } else { x as u64 }",
        "x.unsigned_abs()",
        "i128::from(x).unsigned_abs() as u64",
        "x.abs_diff(0)",
        "if x < 0 { x.wrapping_neg() as u64 } else { x as u64 }",
        "match x.checked_abs() { Some(n) => n as u64, None => 1u64 << 63 }",
        "(x as u64 ^ ((x >> 63) as u64)).wrapping_add((x < 0) as u64)",
        "(x as i128).abs() as u64",
    ];
    if source.contains("x.abs() as u64") {
        return Ok(Candidate::code(source.replacen(
            "x.abs() as u64",
            magnitude[slot],
            1,
        )));
    }
    if feedback.is_some() && source.contains(magnitude[0]) {
        return Ok(Candidate::code(source.replacen(
            magnitude[0],
            magnitude[1],
            1,
        )));
    }
    // Typed arithmetic repairs for the single binary operation using
    // unsigned Rust parameters. A test oracle decides the desired policy.
    if let Some((head, tail)) = source.split_once("->")
        && let Some((_, body)) = tail.split_once('{')
        && let Some((expr, _)) = body.split_once('}')
    {
        let expr = expr.trim();
        for op in ['-', '/', '+', '*'] {
            let Some((a, b)) = expr.split_once(op) else {
                continue;
            };
            let (a, b) = (a.trim(), b.trim());
            if ![a, b]
                .iter()
                .all(|s| !s.is_empty() && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
                || !head.contains(": u")
            {
                continue;
            }
            let method = match op {
                '-' => "sub",
                '/' => "div",
                '+' => "add",
                _ => "mul",
            };
            let variants = if op == '/' {
                vec![
                    format!("if {b} == 0 {{ 0 }} else {{ {a} / {b} }}"),
                    format!("{a}.checked_div({b}).unwrap_or(0)"),
                    format!("{a} / {b}.max(1)"),
                ]
            } else {
                vec![
                    format!("{a}.saturating_{method}({b})"),
                    format!("{a}.checked_{method}({b}).unwrap_or(0)"),
                    format!("{a}.wrapping_{method}({b})"),
                ]
            };
            if let Some(patch) = variants.get(slot)
                && let Some(brace_open) = source.find('{')
                && let Some(rel_pos) = source[brace_open..].find(expr)
            {
                let start = brace_open + rel_pos;
                let mut replaced = String::with_capacity(source.len() + patch.len());
                replaced.push_str(&source[..start]);
                replaced.push_str(patch);
                replaced.push_str(&source[start + expr.len()..]);
                return Ok(Candidate::code(replaced));
            }
        }
    }
    Err("no local rewrite applies, supply mock candidates or a provider".into())
}

pub(super) const DEMO: &str = r#"#![forbid(unsafe_code)]
use std::io::Read;
fn magnitude(x: i64) -> u64 {
    x.abs() as u64
}
fn main() {
    let mut text = String::new();
    std::io::stdin().read_to_string(&mut text).unwrap();
    let x: i64 = text.trim().parse().unwrap();
    print!("{}", magnitude(x));
}
"#;

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn replies_cannot_choose_tests_commands_or_confidence() {
        for bad in [
            r#"{"source":"x","confidence":1}"#,
            r#"{"source":"x","inputs":[{"expected":"x"}]}"#,
            r#"{"source":"x","run":"evil"}"#,
        ] {
            assert!(Candidate::reply(bad).is_err());
        }
        let a = Candidate::reply(r#"{"source":"ok","inputs":["NaN"]}"#).unwrap();
        assert_eq!(a.inputs, ["NaN"]);
        assert_ne!(
            local(DEMO, 0, None).unwrap().source,
            local(DEMO, 1, None).unwrap().source
        );
    }
}
