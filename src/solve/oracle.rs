//! Test data, never model-written shell commands or self-awarded labels.
//! For unlabelled examples only disagreement separates candidates. An
//! unlabelled tie cannot manufacture a trusted pass.
use std::collections::BTreeMap;
use std::time::Duration;

use super::workspace::Workspace;
use crate::execution::Output;
use crate::spec::{self, Value};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Property {
    Probe,
    Expected(String),
    Idempotent,
    Equal(String),
    Distinct(String),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Case {
    pub input: String,
    pub property: Property,
}
impl Case {
    pub fn probe(input: &str) -> Self {
        Self {
            input: input.to_string(),
            property: Property::Probe,
        }
    }
    pub fn example(input: &str, output: &str) -> Self {
        Self {
            input: input.to_string(),
            property: Property::Expected(output.to_string()),
        }
    }
    pub fn parse(raw: &str) -> Result<Vec<Self>, String> {
        let v = spec::parse(raw)?;
        let rows = v.array()?;
        if rows.len() > 256 {
            return Err("maximum 256 user cases".into());
        }
        rows.iter()
            .map(|row| {
                if let Value::Text(s) = row {
                    return Ok(Self::probe(s));
                }
                row.only(&["input", "expected", "property", "other"])?;
                let input = row.field("input")?.to_string();
                let property = match (row.get("expected"), row.get("property"), row.get("other")) {
                    (Some(out), None, None) => Property::Expected(out.text()?.to_owned()),
                    (None, None, None) => Property::Probe,
                    (None, Some(kind), None) if kind.text()? == "idempotent" => {
                        Property::Idempotent
                    }
                    (None, Some(kind), Some(rhs)) => match kind.text()? {
                        "equal" => Property::Equal(rhs.text()?.into()),
                        "distinct" => Property::Distinct(rhs.text()?.into()),
                        _ => return Err("expected equal or distinct".into()),
                    },
                    _ => return Err("ambiguous oracle case".into()),
                };
                Ok(Self { input, property })
            })
            .collect()
    }
}

pub(super) fn edges(domain: &str) -> Result<Vec<Case>, String> {
    let mut cases = Vec::new();
    for d in domain.split(',') {
        let items: &[&str] = match d {
            "none" => &[],
            "i64" => &[
                "0",
                "1",
                "-1",
                "-9223372036854775808",
                "9223372036854775807",
            ],
            "float" => &["NaN", "-0.0", "0.0", "1.0", "-1.0", "inf", "-inf"],
            "text" => &["", "a", "é", "한글", "e\u{301}", "🐾", "a:b", "a&b=c/d"],
            "path" => &[
                "/srv/app",
                "/srv/app/child",
                "/srv/app-secret",
                "/srv/app/../sibling",
            ],
            "pair" => &[r#"["a:b","c"]"#, r#"["a","b:c"]"#, r#"["",""]"#],
            // A graph protocol lets the test driver materialize an actual shared
            // reference. Plain duplicate JSON values alone do not model aliasing.
            "alias" => &[
                r#"{"heap":[[]],"args":[0,0]}"#,
                r#"{"heap":[[],[]],"args":[0,1]}"#,
            ],
            "state" => {
                cases.push(Case {
                    input: "initial".into(),
                    property: Property::Idempotent,
                });
                &[]
            }
            "all" => {
                cases.extend(edges("i64,float,text,path,pair,alias,state")?);
                &[]
            }
            _ => return Err(format!("unsupported boundary domain {d}")),
        };
        cases.extend(items.iter().map(|s| Case::probe(s)));
    }
    Ok(cases)
}

pub(super) fn diagnostic(output: &Output) -> String {
    if output.timed_out {
        return "TIMEOUT".into();
    }
    let raw = if output.stderr.trim().is_empty() {
        &output.stdout
    } else {
        &output.stderr
    };
    if raw.trim().is_empty() {
        return format!("exit {:?}", output.code);
    }
    // Keep the first exact diagnostic block, including its source span.
    let text = raw
        .split("\n\n")
        .find(|s| s.contains("error") || s.contains("failed") || s.contains("panic"))
        .unwrap_or(raw);
    text.chars().take(4096).collect()
}

pub(super) fn execute(
    w: &Workspace<'_>,
    cmd: &str,
    input: &str,
    timeout: Duration,
) -> Result<String, String> {
    let out = w.run(cmd, input, timeout)?;
    if !out.success() {
        return Err(diagnostic(&out));
    }
    if out.stdout.len() > 16 * 1024 {
        return Err("probe output exceeds 16 KiB".into());
    }
    Ok(out.stdout)
}

#[derive(Clone, Debug)]
pub(super) struct Observation {
    pub value: Option<String>,
    pub error: Option<String>,
}

pub(super) fn observe(w: &Workspace<'_>, cmd: &str, c: &Case, timeout: Duration) -> Observation {
    let call = |s: &str| execute(w, cmd, s, timeout);
    let value = match call(&c.input) {
        Ok(v) => v,
        Err(e) => {
            return Observation {
                value: None,
                error: Some(format!("input={:?}\n{e}", c.input)),
            };
        }
    };
    let compare = |input: &str, equal: bool| match call(input) {
        Ok(v) if (v == value) == equal => None,
        Ok(v) => Some(format!(
            "f({:?})={value:?}, f({input:?})={v:?}, required equal={equal}",
            c.input
        )),
        Err(e) => Some(format!("input={input:?}\n{e}")),
    };
    let error = match &c.property {
        Property::Probe => None,
        Property::Expected(want) if *want != value => Some(format!(
            "input={:?} expected={want:?} actual={value:?}",
            c.input
        )),
        Property::Expected(_) => None,
        Property::Equal(other) => compare(other, true),
        Property::Distinct(other) => compare(other, false),
        Property::Idempotent => compare(&value, true),
    };
    Observation {
        value: Some(value),
        error,
    }
}

#[derive(Debug, Default, Clone)]
pub(super) struct Consensus {
    pub inputs: Vec<String>,
    pub distinguishes: usize,
    pub agrees: usize,
    pub unresolved: Option<String>,
}

/// Count one vote per structural candidate, independently per input. Known
/// answers always take priority, including when every other candidate is wrong.
pub(super) fn compare(cases: &[Case], rows: &[&[Observation]]) -> Vec<Consensus> {
    let mut result = vec![Consensus::default(); rows.len()];
    for (i, case) in cases.iter().enumerate() {
        let mut counts = BTreeMap::new();
        let mut voters = 0;
        for row in rows {
            if let Some(s) = row.get(i).and_then(|o| o.value.as_deref()) {
                *counts.entry(s).or_insert(0usize) += 1;
                voters += 1;
            }
        }
        // A crash vs an output is distinguishing too. A failed process
        // contributes no vote, and can never be the consensus answer.
        let failed = rows
            .iter()
            .any(|row| row.get(i).is_some_and(|o| o.value.is_none()));
        if counts.is_empty() || (counts.len() == 1 && !failed) {
            continue;
        }
        let majority = counts
            .iter()
            .find_map(|(v, n)| (2 * n > voters).then_some(*v));
        for (row, score) in rows.iter().zip(&mut result) {
            if row.get(i).is_none() {
                continue;
            }
            score.inputs.push(case.input.clone());
            score.distinguishes += 1;
            let Some(output) = row.get(i).and_then(|o| o.value.as_deref()) else {
                continue;
            };
            if majority == Some(output) {
                score.agrees += 1;
            } else if case.property == Property::Probe && score.unresolved.is_none() {
                let other = majority
                    .or_else(|| counts.keys().copied().find(|s| *s != output))
                    .unwrap_or("");
                score.unresolved = Some(format!(
                    "input={:?} outputs={output:?},{other:?}",
                    case.input
                ));
            }
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn typed_domains_and_properties() {
        let all = edges("all").unwrap();
        for v in [
            "NaN",
            "-0.0",
            "-9223372036854775808",
            "",
            "한글",
            "/srv/app-secret",
            r#"["a:b","c"]"#,
            r#"{"heap":[[]],"args":[0,0]}"#,
        ] {
            assert!(all.iter().any(|c| c.input == v));
        }
        assert!(all.iter().any(|c| c.property == Property::Idempotent));
        assert!(Case::parse(r#"[{"input":"x","expected":"x","property":"idempotent"}]"#).is_err());
        assert!(matches!(
            Case::parse(r#"[{"input":"a","other":"b","property":"distinct"}]"#).unwrap()[0]
                .property,
            Property::Distinct(_)
        ));
    }
    #[test]
    fn tie_is_not_an_oracle_and_majority_never_overrides_labels() {
        let v = |s: &str| {
            [Observation {
                value: Some(s.into()),
                error: None,
            }]
        };
        let (a, b) = (v("yes"), v("no"));
        let tied = compare(&[Case::probe("x")], &[&a, &b]);
        assert!(tied.iter().all(|r| r.unresolved.is_some()));
        let voted = compare(&[Case::probe("x")], &[&a, &b, &b]);
        assert!(voted[0].unresolved.is_some() && voted[1].agrees == 1);
        let labelled = compare(&[Case::example("x", "yes")], &[&a, &b, &b]);
        assert!(labelled[0].unresolved.is_none());
        let crashed = [Observation {
            value: None,
            error: Some("panic".to_string()),
        }];
        let scores = compare(&[Case::example("MIN", "yes")], &[&a, &crashed]);
        assert_eq!(scores[0].inputs, ["MIN"]);
        assert_eq!(scores[0].agrees, 1);
        assert_eq!(scores[1].agrees, 0);
    }
}
