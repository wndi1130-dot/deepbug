//! Regressions that cross lexer, caller graph, symbolic interpreter and v4
//! certificate publication. All files are in memory and independent of names.
use super::*;
use crate::proof::{self, ProofLaw, Witness, verify_untrusted_witness};

fn rust(path: &str, src: &str) -> SourceFile {
    SourceFile {
        rel_path: path.into(),
        lang: "rust",
        lines: src.lines().map(str::to_owned).collect(),
    }
}

#[test]
fn a_collision_needs_two_reachable_independent_tuples() {
    for src in [
        r#"pub fn key(a:&str,b:&str)->String { if b.contains(':') {return String::new();} format!("{a}:{b}") }"#,
        r#"pub fn key(a:&str,b:&str)->String { if a.contains(':') {return String::new();} format!("{a}:{b}") }"#,
        r#"pub fn key(a:&str,b:&str)->String { format!("{a}:{a}") }"#,
        r#"pub fn key(a:&str,b:&str)->String { format!("{}:{a}:{b}", a.len()) }"#,
        r#"fn key(a:&str,b:&str)->String {format!("{a}:{b}")}
           pub fn outer(value:&str)->String { key(value,value) }"#,
    ] {
        let r = proof::analyze_files(&[rust("m.rs", src)]);
        assert_eq!(r.proven_count, 0, "{src}: {r:?}");
    }
    let r = proof::analyze_files(&[rust(
        "m.rs",
        r#"pub fn key(a:&str,b:&str)->String { format!("{a}::{b}") }"#,
    )]);
    assert!(
        r.certificates
            .iter()
            .any(|c| c.law == ProofLaw::InjectivityViolation
                && c.rme_verification.contains("both tuples")),
        "{r:?}"
    );
}

#[test]
fn sibling_reports_the_reference_and_checks_the_right_actual_argument() {
    let safe = rust(
        "api/a.rs",
        r#"pub fn project(q:&str)->String { format!("/p?q={}",urlencoding::encode(q)) }"#,
    );
    let raw = rust(
        "api/b.rs",
        r#"fn search(other:&str,q:&str)->String {format!("/s?q={q}")}"#,
    );
    let source = |body: &str| {
        rust(
            "api/c.rs",
            &format!("pub fn list(a:&str,b:&str)->String {{ {body} }}"),
        )
    };
    let r = proof::analyze_files(&[safe.clone(), raw.clone(), source("search(encode(a),b)")]);
    assert!(
        r.certificates
            .iter()
            .any(|c| c.law == ProofLaw::SiblingSafeguard
                && c.file == "api/b.rs"
                && c.rme_verification.contains("api/a.rs:L1")
                && c.rme_verification.contains("a&b=c/d")),
        "{r:?}"
    );
    let r = proof::analyze_files(&[safe, raw, source("search(a,encode(b))")]);
    assert_eq!(r.proven_count, 0, "{r:?}");
}

#[test]
fn contradictory_conditions_and_opaque_values_are_not_proofs() {
    for branch in [
        "if ok { return 0; } if !ok { return 1; }",
        "if filtered(d) { return 1; }",
        "let d = opaque(d);",
    ] {
        let f = rust(
            "m.rs",
            &format!("pub fn div(d:u32,ok:bool)->u32 {{ {branch} 4 / d }}"),
        );
        let r = proof::analyze_files(&[f]);
        assert_eq!(r.proven_count, 0, "{branch}: {r:?}");
    }
    let f = rust(
        "m.rs",
        "pub fn div(d:u32,ok:bool)->u32 {if ok {return 1;} 4 / d }",
    );
    let r = proof::analyze_files(&[f]);
    assert!(
        r.certificates
            .iter()
            .any(|c| c.rme_verification.contains("ok=false")),
        "{r:?}"
    );
}

#[test]
fn forged_collision_regex_and_free_text_cannot_pass_rechecking() {
    let regex = |s: &str| Witness::RegexEscape {
        pattern: "^a|b|c$".into(),
        left_escape: s.into(),
        right_escape: "zc".into(),
    };
    assert!(verify_untrusted_witness(&regex("az")).is_ok());
    assert!(verify_untrusted_witness(&regex("a")).is_err());
    assert!(
        verify_untrusted_witness(&Witness::Collision {
            a1: "a:".into(),
            b1: "".into(),
            a2: "a".into(),
            b2: ":".into(),
            delimiter: ":".into(),
            verified_output: "fake".into()
        })
        .is_err()
    );
    assert!(
        verify_untrusted_witness(&Witness::DomainCounterexample {
            input: "x".into(),
            violation: "trust me".into()
        })
        .is_err()
    );
    for p in [
        "^a{4294967295}|b$",
        r"^(\p{Ll})|abc$",
        "^(a{100}){100}|abc$",
    ] {
        assert!(
            rx::anchor_precedence(p, rx::Implicit::None)
                .is_none_or(|v| !matches!(v, rx::Precedence::Divergent { .. }))
        );
    }
}

#[test]
fn nan_propagation_requires_an_observable_failing_consumer() {
    let check = |body: &str| {
        proof::analyze_files(&[rust(
            "m.rs",
            &format!("pub fn clamp(x:f64)->f64 {{ {body} }}"),
        )])
    };
    let pure = check("x.clamp(0.0,1.0)");
    assert_eq!((pure.proven_count, pure.discharged_count), (0, 0));
    assert!(
        pure.certificates
            .iter()
            .any(|c| c.rme_verification.contains("true"))
    );
    let fail = check("let y=x.clamp(0.0,1.0); assert!(y.is_finite()); y");
    assert_eq!(fail.proven_count, 1, "{fail:?}");
    assert_eq!(
        check("if !x.is_finite(){return 0.0;} let y=x.clamp(0.0,1.0); assert!(y.is_finite()); y")
            .proven_count,
        0
    );
    assert_eq!(
        check("let y=x.clamp(0.0,1.0); let _ = y.partial_cmp(&1.0).unwrap(); y").proven_count,
        1
    );
}

#[test]
fn guarded_map_write_is_not_the_post_reset_failure_site() {
    for first in ["if m != nil { m[0]=1 }", "if m == nil { return }"] {
        let file = SourceFile {
            rel_path: "p.go".into(),
            lang: "go",
            lines: vec![
                "package p".into(),
                "func Put(m map[int]int, reset bool) {".into(),
                first.into(),
                "if reset { m = nil }".into(),
                "m[1]=2".into(),
                "}".into(),
            ],
        };
        let r = proof::analyze_files(&[file]);
        assert_eq!((r.proven_count, r.discharged_count), (1, 0), "{r:?}");
        assert_eq!(r.certificates[0].line, 5, "{r:?}");
        if first.contains("return") {
            assert!(
                r.certificates[0].rme_verification.contains("reset=true"),
                "{r:?}"
            );
        }
    }
}
