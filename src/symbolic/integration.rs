//! Regressions that cross lexer, caller graph, symbolic interpreter and v4
//! certificate publication. All files are in memory and independent of names.
#![cfg(test)]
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

#[test]
fn neon_review2_p0_regressions() {
    let py = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "python",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let ts = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "typescript",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let go = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "go",
        lines: src.lines().map(str::to_owned).collect(),
    };

    // P0-1: empty-string witness "" must not be dropped by .take(3)
    let r = proof::analyze_files(&[rust(
        "p0_1.rs",
        "pub fn bug_sub(s: &str) -> usize { s.len() - 1 }\npub fn bug_div(x: usize, s: &str) -> usize { x / s.len() }",
    )]);
    assert_eq!(r.proven_count, 2, "P0-1: {r:?}");

    // P0-2: grouped/reassigned/non-template/property-assign regexes must NOT be falsely PROVED
    for (name, file) in [
        (
            "grouped_rhs",
            ts(
                "g1.ts",
                "export function ok(hs: string[], s: string) { const p = '(?:' + hs.join('|') + ')'; return new RegExp(`^${p}$`).test(s); }",
            ),
        ),
        (
            "reassigned",
            ts(
                "g2.ts",
                "export function ok(hs: string[], s: string) { let p = hs.join('|'); p = `(?:${p})`; return new RegExp(`^${p}$`).test(s); }",
            ),
        ),
        (
            "non_template_js",
            ts(
                "g3.ts",
                "export function ok(hs: string[], s: string) { const p = hs.join('|'); return new RegExp(\"^${p}$\").test(s); }",
            ),
        ),
        (
            "non_fstring_py",
            py(
                "g4.py",
                "import re\ndef ok(hs, s):\n    p = '|'.join(hs)\n    return re.search(r'^{p}$', s)\n",
            ),
        ),
        (
            "prop_assign",
            ts(
                "g5.ts",
                "export function ok(obj: any, hs: string[], s: string, p: string) { obj.p = hs.join('|'); return new RegExp(`^${p}$`).test(s); }",
            ),
        ),
    ] {
        let res = proof::analyze_files(&[file]);
        assert_eq!(res.proven_count, 0, "P0-2 {name}: {res:?}");
    }

    // P0-3: 0b/0o/0X/scientific literals
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_3a.rs",
            "pub fn bug(x: u32, d: u32) -> u32 { if d == 0b10 { return 0; } x / d }",
        )])
        .proven_count,
        1,
        "P0-3a 0b10 must not equal 0"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_3b.rs",
            "pub fn clean(x: u32, d: u32) -> u32 { x / (d + 0o10) }",
        )])
        .proven_count,
        0,
        "P0-3b 0o10 must equal 8"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_3c.rs",
            "pub fn clean_sci(x: f64, d: f64) -> f64 { let eps = 1e-9; if d + eps == 0.0 { return 0.0; } x / d }",
        )])
        .proven_count,
        0,
        "P0-3c 1e-9 must lex as a single real"
    );

    // P0-4: inclusive ..= UTF-8 slices
    assert_eq!(
        proof::analyze_files(&[rust("p0_4a.rs", "pub fn bug(s: &str) -> &str { &s[..=0] }")])
            .proven_count,
        1,
        "P0-4a &s[..=0] panics on empty/multibyte"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_4b.rs",
            "pub fn ok(s: &str) -> &str { if s.len() >= 2 && s.is_char_boundary(2) { return &s[..=1]; } \"\" }",
        )])
        .proven_count,
        0,
        "P0-4b &s[..=1] is valid when byte 2 is a char boundary"
    );

    // P0-5: nested Some(1 | 2) and NaN/unknown range patterns
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_5a.rs",
            "pub fn bug(x: Option<u32>) -> u32 { if let Some(1 | 2) = x { return 0; } 10 / x.unwrap() }",
        )])
        .proven_count,
        1,
        "P0-5a Some(1 | 2) must not match Some(0)"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_5b.rs",
            "pub fn bug_nan(x: f64) -> std::cmp::Ordering { match x { 0.0..=1.0 => return std::cmp::Ordering::Equal, _ => {} } x.partial_cmp(&0.5).unwrap() }",
        )])
        .proven_count,
        1,
        "P0-5b NaN must not match 0.0..=1.0"
    );
    let p0_5c = proof::analyze_files(&[rust(
        "p0_5c.rs",
        "pub fn bug_unknown(x: f64) -> std::cmp::Ordering { match x { MIN..=MAX => return std::cmp::Ordering::Equal, _ => {} } x.partial_cmp(&0.5).unwrap() }",
    )]);
    assert_eq!(
        p0_5c.discharged_count, 0,
        "P0-5c unknown range must not discharge: {p0_5c:?}"
    );

    // P0-6: unary `-` preserves Real; negative Int `as u32` must not become 0
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_6a.rs",
            "pub fn clean(n: usize) -> f64 { let d = -(n as f64); (-1.0) / d }",
        )])
        .proven_count,
        0,
        "P0-6a float negation"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_6b.rs",
            "pub fn clean(a: u32, x: i32) -> u32 { if x != 0 { return 0; } let d = (x - 1) as u32; a / d }",
        )])
        .proven_count,
        0,
        "P0-6b (-1_i32) as u32 wraps, not 0"
    );

    // P0-7: block-scoped shadowing must not leak out of nested blocks
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_7a.rs",
            "pub fn bug(n: u32) -> u32 { if n == 0 { let n = 1; let _ = n; } 10 / n }",
        )])
        .proven_count,
        1,
        "P0-7a Rust shadowed let"
    );
    assert_eq!(
        proof::analyze_files(&[go(
            "p0_7b.go",
            "package p\nfunc Bug(n int) int {\n if n := 1; n > 0 {\n  _ = n\n }\n return 10 / n\n}\n",
        )])
        .proven_count,
        1,
        "P0-7b Go init short var decl"
    );

    // P0-8: UFCS `C::div(c, ...)` aligns arguments properly when `self` is stripped
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_8a.rs",
            "struct C;\nimpl C { fn div(&self, x: u32, d: u32) -> u32 { x / d } }\npub fn ok(c: &C) -> u32 { C::div(c, 0, 1) }",
        )])
        .proven_count,
        0,
        "P0-8a UFCS clean call"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_8b.rs",
            "struct C;\nimpl C { fn div(&self, x: u32, d: u32) -> u32 { x / d } }\npub fn bug(c: &C, d: u32) -> u32 { C::div(c, 1, d) }",
        )])
        .proven_count,
        1,
        "P0-8b UFCS buggy call"
    );

    // P0-9: Rust `path_prefix` inspects `t_flow` for `to_string_lossy`
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_9.rs",
            "use std::path::Path;\npub fn is_under(base: &Path, target: &Path) -> bool { let b = base.canonicalize().unwrap().to_string_lossy().to_string(); let t = target.canonicalize().unwrap().to_string_lossy().to_string(); t.starts_with(&b) }",
        )])
        .proven_count,
        1,
        "P0-9 local String::starts_with path traversal"
    );

    // P0-10: `path_prefix` honours boundary check and `endswith('/')` guard
    assert_eq!(
        proof::analyze_files(&[ts(
            "p0_10a.ts",
            "import * as path from 'path';\nexport function isSafe(root: string, target: string): boolean { const base = path.resolve(root); const res = path.resolve(target); return res.startsWith(base) && (res.length === base.length || res[base.length] === '/'); }",
        )])
        .proven_count,
        0,
        "P0-10a TS boundary check"
    );
    assert_eq!(
        proof::analyze_files(&[py(
            "p0_10b.py",
            "import os\ndef is_safe(base, target):\n    base = os.path.abspath(base)\n    target = os.path.abspath(target)\n    if not base.endswith('/'):\n        return False\n    return target.startswith(base)\n",
        )])
        .proven_count,
        0,
        "P0-10b Python endswith('/') guard"
    );

    // P0-11: branch-level Node::Group in regex anchor_precedence
    assert!(matches!(
        rx::anchor_precedence("(^http:)|https:", rx::Implicit::None),
        Some(rx::Precedence::Divergent { .. })
    ));
    assert!(matches!(
        rx::anchor_precedence("(^foo)|bar$", rx::Implicit::None),
        Some(rx::Precedence::Ambiguous { .. })
    ));

    // P0-12: mutually exclusive free non-bool guards must not falsely PROVE
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_12.rs",
            "pub fn clean(x: u32, d: u32, tag: i32) -> u32 { if tag == 0 { if d == 0 { return 0; } } if tag != 0 { return 0; } x / d }",
        )])
        .proven_count,
        0,
        "P0-12 unsatisfiable free guard combination"
    );

    // P0-13: deeply nested templates/parens/unary/blocks must not stack-overflow
    let deep_tpl = format!("const s = `{}`", "${`".repeat(5_000));
    let _ = lex::lex(&deep_tpl, lex::Lang::Web);
    let deep_parens = format!(
        "pub fn f(d: u32) -> u32 {{ let x = {}d{}; 10 / x }}",
        "(".repeat(2_000),
        ")".repeat(2_000)
    );
    let _ = proof::analyze_files(&[rust("p0_13.rs", &deep_parens)]);

    // P0-14: `is []`, `== {}`, JS `=== []`, and `f64::NAN.is_sign_positive()`
    assert_eq!(
        proof::analyze_files(&[py(
            "p0_14a.py",
            "def bug(xs: list[int]):\n    if xs is []:\n        return 0\n    return sum(xs) / len(xs)\n",
        )])
        .discharged_count,
        0,
        "P0-14a Python `is []` must not discharge"
    );
    assert_eq!(
        proof::analyze_files(&[py(
            "p0_14b.py",
            "def bug(xs: list[int]):\n    if xs == {}:\n        return 0\n    return sum(xs) / len(xs)\n",
        )])
        .proven_count,
        1,
        "P0-14b Python `xs == {{}}` must not discharge list"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_14c.rs",
            "pub fn bug(x: f64) -> std::cmp::Ordering { if !x.is_sign_positive() { return std::cmp::Ordering::Less; } x.partial_cmp(&1.0).unwrap() }",
        )])
        .proven_count,
        1,
        "P0-14c NaN.is_sign_positive() is true in Rust"
    );

    // P0-15: sum(xs, 1), 3-arg max, str(xs), s.into() as bytes
    assert_eq!(
        proof::analyze_files(&[py(
            "p0_15a.py",
            "def ok(xs: list[int]):\n    return 100 / sum(xs, 1)\n",
        )])
        .proven_count,
        0,
        "P0-15a sum(xs, 1)"
    );
    assert_eq!(
        proof::analyze_files(&[py(
            "p0_15b.py",
            "def ok(xs: list[int]):\n    return 100 / max(len(xs), 0, 1)\n",
        )])
        .proven_count,
        0,
        "P0-15b 3-arg max"
    );
    assert_eq!(
        proof::analyze_files(&[py(
            "p0_15c.py",
            "def ok(xs: list[int]):\n    return 10 / len(str(xs))\n",
        )])
        .proven_count,
        0,
        "P0-15c str(xs)"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p0_15d.rs",
            "pub fn ok(s: String, n: usize) -> Vec<u8> { let b: Vec<u8> = s.into(); if n > b.len() { return vec![]; } b[..n].to_vec() }",
        )])
        .proven_count,
        0,
        "P0-15d String::into::<Vec<u8>>"
    );

    // P0-16: BOUNDARY_APIS must not discharge unchecked `+ 1` arithmetic on `find()`
    let p0_16 = proof::analyze_files(&[rust(
        "p0_16.rs",
        "pub fn strip_non_ascii(s: &str) -> &str { if let Some(pos) = s.find(|c: char| !c.is_ascii()) { return &s[pos + 1..]; } s }",
    )]);
    assert_eq!(p0_16.discharged_count, 0, "P0-16: {p0_16:?}");
}

#[test]
fn neon_review2_p1_and_p2_regressions() {
    let py = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "python",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let ts = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "typescript",
        lines: src.lines().map(str::to_owned).collect(),
    };

    // P1-1: caller constant-arg Hit must still settle caller's visibility & callers
    assert_eq!(
        proof::analyze_files(&[rust(
            "p1_1.rs",
            "fn div(x: u32, d: u32) -> u32 { x / d }\nfn helper(flag: bool, x: u32) -> u32 { if !flag { return 0; } div(x, 0) }\npub fn entry(x: u32) -> u32 { helper(false, x) }",
        )])
        .proven_count,
        0,
        "P1-1 constant-arg caller must settle"
    );

    // P1-2: prototype default-param `= {}` must not leak to another function
    assert_eq!(
        proof::analyze_files(&[ts(
            "p1_2.ts",
            "export function a(opts = {}) { return opts; }\nexport function b(k: string) { const opts = Object.create(null); return opts[k]; }",
        )])
        .proven_count,
        0,
        "P1-2 default-param scope leak"
    );

    // P1-3: regex_usage must stay within enclosing function body
    assert_eq!(
        proof::analyze_files(&[rust(
            "p1_3.rs",
            "pub fn buggy(s: &str) -> bool { let re = Regex::new(\"^foo|bar\").unwrap(); re.is_match(s) }\nfn other(s: &str) -> String { let re = Regex::new(\"x\").unwrap(); re.replace_all(s, \"\").into() }",
        )])
        .proven_count,
        1,
        "P1-3 cross-function regex_usage aliasing"
    );

    // P1-4: conditional rebind inside `if` must not discharge mutable default
    assert_eq!(
        proof::analyze_files(&[py(
            "p1_4.py",
            "def bug(cond, items=[]):\n    if cond:\n        items = []\n    items.append(1)\n    return items\n",
        )])
        .proven_count,
        1,
        "P1-4 conditional mutable default rebind"
    );

    // P1-5: Python string formatting `template % len(xs)` is not zero-division
    assert_eq!(
        proof::analyze_files(&[py(
            "p1_5.py",
            "def fmt(template: str, xs: list[int]) -> str:\n    return template % len(xs)\n",
        )])
        .proven_count,
        0,
        "P1-5 Python % string formatting"
    );

    // P1-6: prototype Element loop must replay key guards
    assert_eq!(
        proof::analyze_files(&[ts(
            "p1_6.ts",
            "export function ok(items: string[]) { const m: Record<string, number> = {}; for (const k of items) { if (k === 'constructor' || k === '__proto__' || k === 'toString' || k === 'valueOf' || k === 'hasOwnProperty') continue; m[k] = (m[k] || 0) + 1; } return m; }",
        )])
        .proven_count,
        0,
        "P1-6 guarded prototype loop"
    );

    // P1-7: `continue` inside loop must not discharge later iterations
    let p1_7 = proof::analyze_files(&[rust(
        "p1_7.rs",
        "pub fn bug(s: &str) -> Vec<&str> { let mut out = Vec::new(); for i in 0..s.len() { if i == 0 { continue; } out.push(&s[..i]); } out }",
    )]);
    assert_eq!(p1_7.discharged_count, 0, "P1-7: {p1_7:?}");

    // P1-8: JS switch fallthrough without break must reach default
    assert_eq!(
        proof::analyze_files(&[ts(
            "p1_8.ts",
            "export function bug(k: string) { const m: Record<string, number> = {}; switch (k) { case 'constructor': console.log(k); default: return m[k]; } }",
        )])
        .proven_count,
        1,
        "P1-8 JS switch fallthrough"
    );

    // P1-9: const-generic `{ 2 > 1 }` & JS default `a = x < y`
    assert_eq!(
        proof::analyze_files(&[rust(
            "p1_9a.rs",
            "pub fn f<const N: usize = { 2 > 1 }>(x: u32) -> u32 { 10 / x }",
        )])
        .proven_count,
        1,
        "P1-9a Rust const generic comparison"
    );
    assert_eq!(
        proof::analyze_files(&[ts(
            "p1_9b.ts",
            "export function f(a = x < y, k: string) { const m: Record<string, number> = {}; return m[k]; }",
        )])
        .proven_count,
        1,
        "P1-9b TS default `<` in params"
    );

    // P1-11: outer grouped regex emits clean grouped string
    let Some(rx::Precedence::Divergent { grouped, .. }) =
        rx::anchor_precedence("(^foo|bar)", rx::Implicit::None)
    else {
        panic!("P1-11 expected Divergent");
    };
    assert_eq!(grouped, "^(?:foo|bar)", "P1-11 malformed grouped");

    // P2-1: JS regex flags at EOF
    let toks = lex::lex("const r = /^a|b/gi", lex::Lang::Web);
    assert!(!toks.iter().any(|t| t.text == "gi"), "P2-1: {toks:?}");

    // P2-2: malformed `{1,abc}` regex quantifier must not parse as unbounded `{1,}`
    assert_eq!(
        rx::anchor_precedence("^foo|bar{1,abc}", rx::Implicit::None).map(|_| true),
        Some(true)
    );
    assert!(
        rx::distinguishes(
            "^foo|bar{1,abc}",
            "^(?:foo|bar{1,abc})",
            "zzbar{1,abc}",
            rx::Implicit::None
        ),
        "P2-2 malformed quantifier must match literal brace"
    );

    // P2-3: hoare State::expr spacing & return f(k=1)
    let py_hoare = py(
        "p2_3.py",
        "def f(d):\n    if not d:\n        return g(k=1)\n    return 10 / d\n",
    );
    let lift = math_lift(&py_hoare, 1, 4);
    assert!(lift.contains("not d_0"), "P2-3 spacing: {lift}");
    assert!(
        lift.contains("result = (g(k=1))"),
        "P2-3 return kwarg: {lift}"
    );

    // P2-4: nan_elements must ignore unrelated `limit.is_nan()`
    assert_eq!(
        proof::analyze_files(&[rust(
            "p2_4.rs",
            "pub fn bug(xs: &mut [f64], limit: f64) { if limit.is_nan() { return; } xs.sort_by(|a, b| a.partial_cmp(b).unwrap()); }",
        )])
        .proven_count,
        1,
        "P2-4 unrelated is_nan must not discharge sort_by"
    );

    // P2-5: math_lift returns empty string when zero functions overlap
    let const_only = rust("p2_5.rs", "const X: usize = 1;\n");
    assert!(
        math_lift(&const_only, 1, 1).is_empty(),
        "P2-5 empty math_lift"
    );
}

#[test]
fn neon_pass2_all_15_regressions() {
    let py = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "python",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let ts = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "typescript",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let go = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "go",
        lines: src.lines().map(str::to_owned).collect(),
    };

    // Pass-2 P0-1: `1isize` / `10usize` must NOT be classified as Num::Real via `'e'`
    assert_eq!(
        proof::analyze_files(&[rust(
            "p2_p0_1a.rs",
            "pub fn safe(a: usize, x: isize) -> usize { if x != 0 { return 0; } let d = (x - 1isize) as usize; a / d }",
        )])
        .proven_count,
        0,
        "Pass2 P0-1a 1isize"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p2_p0_1b.rs",
            "pub fn bug(d: usize) -> usize { 10usize / d }",
        )])
        .proven_count,
        1,
        "Pass2 P0-1b 10usize / d"
    );

    // Pass-2 P0-2: Rust narrowing `as u8` wraps integers and clamps floats
    assert_eq!(
        proof::analyze_files(&[rust(
            "p2_p0_2a.rs",
            "pub fn safe(n: u32) -> u32 { let b = n as u8; 256u32 - (b as u32) }",
        )])
        .proven_count,
        0,
        "Pass2 P0-2a n as u8 <= 255"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p2_p0_2b.rs",
            "pub fn safe(n: u32) -> u32 { let b = (n as f64) as u8; 256u32 - (b as u32) }",
        )])
        .proven_count,
        0,
        "Pass2 P0-2b float as u8 <= 255"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p2_p0_2c.rs",
            "pub fn bug(a: u32, n: u32) -> u32 { if n < 256 { return 0; } let b = n as u8; a / (b as u32) }",
        )])
        .proven_count,
        1,
        "Pass2 P0-2c 1e9 as u8 == 0"
    );

    // Pass-2 P0-3: Go `if n := 1; n < 0 { ... } else { ... }` keeps init binding in else
    assert_eq!(
        proof::analyze_files(&[go(
            "p2_p0_3a.go",
            "package p\nfunc Safe(n int) int {\n    if n := 1; n < 0 {\n        return 0\n    } else {\n        return 10 / n\n    }\n}\n",
        )])
        .proven_count,
        0,
        "Pass2 P0-3a Go if-init else scope"
    );
    assert_eq!(
        proof::analyze_files(&[go(
            "p2_p0_3b.go",
            "package p\nfunc Safe2(n int) int {\n    var out int\n    if n := 1; n < 0 {\n        return 0\n    } else {\n        out = n\n    }\n    return 10 / out\n}\n",
        )])
        .proven_count,
        0,
        "Pass2 P0-3b Go if-init else assign"
    );

    // Pass-2 P0-4: Replay::switch must respect Tri::Free arms before wildcard
    assert_eq!(
        proof::analyze_files(&[rust(
            "p2_p0_4a.rs",
            "pub fn bug(x: u32, d: u32, tag: i32) -> u32 { match tag { 0 => {} _ => return 0 } x / d }",
        )])
        .proven_count,
        1,
        "Pass2 P0-4a Tri::Free pass arm before wildcard"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p2_p0_4b.rs",
            "pub fn safe(x: u32, d: u32, tag: i32) -> u32 { match tag { 0 => return 0, 1 => { if d == 0 { return 0; } } _ => {} } if tag != 0 && tag != 1 { return 0; } x / d }",
        )])
        .proven_count,
        0,
        "Pass2 P0-4b switch records free_assumptions on subject"
    );

    // Pass-2 P0-5: Python `.format(p='safe')`, kwargs, and closure-shadowed `p`
    assert_eq!(
        proof::analyze_files(&[py(
            "p2_p0_5a.py",
            "import re\ndef ok(hs, s):\n    p = '|'.join(hs)\n    return re.search('^{p}$'.format(p='safe'), s)\n",
        )])
        .proven_count,
        0,
        "Pass2 P0-5a Python .format(p='safe')"
    );
    assert_eq!(
        proof::analyze_files(&[py(
            "p2_p0_5b.py",
            "import re\ndef ok(hs, s):\n    p = '(?:' + '|'.join(hs) + ')'\n    helper(p='|'.join(hs))\n    return re.search(f'^{p}$', s)\n",
        )])
        .proven_count,
        0,
        "Pass2 P0-5b Python kwarg"
    );
    assert_eq!(
        proof::analyze_files(&[ts(
            "p2_p0_5c.ts",
            "export function ok(hs: string[], s: string) { const p = '(?:' + hs.join('|') + ')'; const unused = () => { const p = hs.join('|'); return p; }; return new RegExp(`^${p}$`).test(s); }",
        )])
        .proven_count,
        0,
        "Pass2 P0-5c closure shadow"
    );

    // Pass-2 P0-6: prototype pre-loop guard, .filter, two loops, nested default param
    assert_eq!(
        proof::analyze_files(&[ts(
            "p2_p0_6a.ts",
            "export function safe(items: string[]) { if (!items.every(k => /^[0-9]+$/.test(k))) return {}; const m: Record<string, number> = {}; for (const k of items) { m[k] = (m[k] || 0) + 1; } return m; }",
        )])
        .proven_count,
        0,
        "Pass2 P0-6a pre-loop guard"
    );
    assert_eq!(
        proof::analyze_files(&[ts(
            "p2_p0_6b.ts",
            "export function safe(items: string[]) { const m: Record<string, number> = {}; for (const k of items.filter(x => /^[0-9]+$/.test(x))) { m[k] = (m[k] || 0) + 1; } return m; }",
        )])
        .proven_count,
        0,
        "Pass2 P0-6b items.filter"
    );
    assert_eq!(
        proof::analyze_files(&[ts(
            "p2_p0_6c.ts",
            "export function bug(items: string[]) { for (const k of items) { if (k === 'constructor' || k === '__proto__' || k === 'toString' || k === 'valueOf' || k === 'hasOwnProperty') continue; console.log(k); } const m: Record<string, number> = {}; for (const k of items) { m[k] = (m[k] || 0) + 1; } return m; }",
        )])
        .proven_count,
        1,
        "Pass2 P0-6c second unguarded loop must be PROVED"
    );
    assert_eq!(
        proof::analyze_files(&[ts(
            "p2_p0_6d.ts",
            "export function outer(k: string) { function inner(opts = {}) { return opts; } const opts = Object.create(null); return opts[k]; }",
        )])
        .proven_count,
        0,
        "Pass2 P0-6d nested default-param scope"
    );

    // Pass-2 P0-7 + P1-4: path_prefix must not unsoundly DISCHARGE on 1-witness guard or broad followup
    assert_eq!(
        proof::analyze_files(&[py(
            "p2_p0_7a.py",
            "import os\ndef is_safe(root: str, rel: str) -> bool:\n    if rel.startswith('/'):\n        return False\n    base = os.path.abspath(root)\n    full = os.path.abspath(os.path.join(base, rel))\n    return full.startswith(base)\n",
        )])
        .discharged_count,
        0,
        "Pass2 P0-7a 1-witness guard_replay must not discharge"
    );
    assert_eq!(
        proof::analyze_files(&[ts(
            "p2_p0_7b.ts",
            "import * as path from 'path';\nexport function isSafe(root: string, target: string): boolean { const base = path.resolve(root); const res = path.resolve(target); return res.startsWith(base) && !res.includes('/../'); }",
        )])
        .discharged_count,
        0,
        "Pass2 P0-7b broad boundary_followup must not discharge"
    );
    assert_eq!(
        proof::analyze_files(&[
            ts(
                "p2_p1_4a.ts",
                "import * as path from 'path';\nfunction check(root: string, target: string) { const b = path.resolve(root); const t = path.resolve(target); return t.startsWith(b); }\nexport function api(r: string, t: string) { return check(r + '/', t); }",
            ),
            ts(
                "p2_p1_4b.ts",
                "import * as path from 'path';\nfunction check(root: string, target: string) { const b = path.resolve(root); const t = path.resolve(target); return t.startsWith(b); }\nexport function api2(r: string, t: string) { return check(r + '/', t); }",
            ),
        ])
        .proven_count,
        0,
        "Pass2 P1-4 private helper path_prefix must stay Open"
    );

    // Pass-2 P1-1: prior-line arithmetic, inverted is_ascii, ceil_char_boundary + 1 must NOT discharge
    for (name, src) in [
        (
            "prior_line_arith",
            "pub fn bug(s: &str) -> &str { if let Some((i, _)) = s.char_indices().next() { let j = i + 1; return &s[..j]; } s }",
        ),
        (
            "inverted_is_ascii",
            "pub fn bug(s: &str) -> &str { if s.is_ascii() { return s; } if let Some(pos) = s.find(|c: char| !c.is_ascii()) { return &s[pos + 1..]; } s }",
        ),
        (
            "ceil_plus_1",
            "pub fn bug(s: &str, n: usize) -> &str { let idx = s.ceil_char_boundary(n) + 1; &s[..idx] }",
        ),
    ] {
        let r = proof::analyze_files(&[rust("p2_p1_1.rs", src)]);
        assert_eq!(r.discharged_count, 0, "Pass2 P1-1 {name}: {r:?}");
    }

    // Pass-2 P1-2: Go block-scoped `var n = 1`
    assert_eq!(
        proof::analyze_files(&[go(
            "p2_p1_2.go",
            "package p\nfunc Bug(n int) int {\n    if n == 0 {\n        var n = 1\n        _ = n\n    }\n    return 10 / n\n}\n",
        )])
        .proven_count,
        1,
        "Pass2 P1-2 Go var shadow"
    );

    // Pass-2 P1-3: assert! in contains_exit and assert_eq! records free vars
    assert_eq!(
        proof::analyze_files(&[rust(
            "p2_p1_3a.rs",
            "pub fn safe(x: u32, d: u32, tag: i32) -> u32 { if tag == 0 { assert!(d != 0); } if tag != 0 { return 0; } x / d }",
        )])
        .proven_count,
        0,
        "Pass2 P1-3a assert! in contains_exit"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p2_p1_3b.rs",
            "pub fn safe(x: u32, d: u32, tag: i32) -> u32 { assert_eq!(tag, 0); if tag == 0 { if d == 0 { return 0; } } x / d }",
        )])
        .proven_count,
        0,
        "Pass2 P1-3b assert_eq! free guard"
    );

    // Pass-2 P2-1: ternary `:` inside default value must not swallow next param
    assert_eq!(
        proof::analyze_files(&[ts(
            "p2_p2_1.ts",
            "export function f(a = flag ? 1 : x < y, k: string) { const m: Record<string, number> = {}; return m[k]; }",
        )])
        .proven_count,
        1,
        "Pass2 P2-1 ternary default param"
    );

    // Pass-2 P2-2: post-sort is_nan must not discharge sort_by
    assert_eq!(
        proof::analyze_files(&[rust(
            "p2_p2_2.rs",
            "pub fn bug(xs: &mut [f64]) { xs.sort_by(|a, b| a.partial_cmp(b).unwrap()); if xs.iter().any(|x| x.is_nan()) { return; } }",
        )])
        .proven_count,
        1,
        "Pass2 P2-2 post-sort is_nan"
    );

    // Pass-2 P2-3: inline-flag group `(?s:^foo|bar)` must return None (never malformed grouped)
    assert_eq!(
        rx::anchor_precedence("(?s:^foo|bar)", rx::Implicit::None),
        None,
        "Pass2 P2-3 inline-flag group"
    );
}

#[test]
fn neon_pass3_all_17_regressions() {
    let rust = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "rust",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let py = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "python",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let ts = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "typescript",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let go = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "go",
        lines: src.lines().map(str::to_owned).collect(),
    };

    // P0-A: Replay::switch Tri::Free arm must NOT erase taint from opaque guard inside arm
    assert_eq!(
        proof::analyze_files(&[rust(
            "p3_p0_a.rs",
            "pub fn safe(x: u32, d: u32, tag: i32) -> u32 { match tag { 0 => { if is_zero(d) { return 0; } } _ => return 0, } x / d }",
        )])
        .proven_count,
        0,
        "Pass3 P0-A switch Tri::Free opaque guard taint"
    );

    // P0-B: JS/TS switch Tri::Free case falling through into default return must NOT escape switch
    assert_eq!(
        proof::analyze_files(&[ts(
            "p3_p0_b.ts",
            "export function safe(k: string, tag: number) { const m: Record<string, number> = {}; switch (tag) { case 0: default: return 0; } return m[k]; }",
        )])
        .proven_count,
        0,
        "Pass3 P0-B JS switch Tri::Free fallthrough"
    );

    // P0-C: tagless Go switch records arm.head in free_assumptions
    assert_eq!(
        proof::analyze_files(&[go(
            "p3_p0_c.go",
            "package p\nfunc Safe(x, d, tag int) int {\n    switch {\n    case tag == 0:\n    default:\n        return 0\n    }\n    if tag == 0 { return 0 }\n    return x / d\n}\n",
        )])
        .proven_count,
        0,
        "Pass3 P0-C tagless Go switch free guard"
    );

    // P0-D: Go `if init; cond {} else {}` preserves init scope on Tri::Free, Tri::Unknown, and site inside cond
    for (name, src) in [
        (
            "tri_free",
            "package p\nfunc Safe1(n int, tag int) int {\n    out := 0\n    if n := 1; tag == 0 { return 0 } else { out = n }\n    return 10 / out\n}\n",
        ),
        (
            "tri_unknown",
            "package p\nfunc Safe2(n int) int {\n    out := 1\n    if n := 1; opaque(n) { _ = n } else { out = n }\n    return 10 / out\n}\n",
        ),
        (
            "site_in_cond",
            "package p\nfunc Safe3(n int) int {\n    if n := 1; 10/n > 0 { return 1 }\n    return 0\n}\n",
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[go("p3_p0_d.go", src)]).proven_count,
            0,
            "Pass3 P0-D Go init scope {name}"
        );
    }

    // P0-E: Rust `as f32` overflows to Inf and rounds u32 precision accurately
    for (name, src) in [
        (
            "f64_to_f32_inf",
            "pub fn safe1(a: u32, d: u32) -> u32 { if (1e40f64 as f32).is_infinite() { return 0; } a / d }",
        ),
        (
            "u32_to_f32_round",
            "pub fn safe2(a: u32, n: u32) -> u32 { if n != 1_000_000_000 { return 0; } let b = ((n + 1) as f32) as u32; let d = (n + 1) - b; a / d }",
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[rust("p3_p0_e.rs", src)]).proven_count,
            0,
            "Pass3 P0-E Rust as f32 {name}"
        );
    }

    // P0-F: nested def, JS destructuring default, and early-return if must not poison outer `p`
    assert_eq!(
        proof::analyze_files(&[py(
            "p3_p0_f1.py",
            "import re\ndef ok(hs, s):\n    p = '(?:' + '|'.join(hs) + ')'\n    def helper():\n        p = '|'.join(hs)\n        return p\n    return re.search(f'^{p}$', s)\n",
        )])
        .proven_count,
        0,
        "Pass3 P0-F1 Python nested def"
    );
    assert_eq!(
        proof::analyze_files(&[ts(
            "p3_p0_f2.ts",
            "export function ok(hs: string[], s: string, cfg: { p?: string }) { const p = '(?:' + hs.join('|') + ')'; if (cfg) { const { p = hs.join('|') } = cfg; console.log(p); } return new RegExp(`^${p}$`).test(s); }",
        )])
        .proven_count,
        0,
        "Pass3 P0-F2 TS destructuring default"
    );
    assert_eq!(
        proof::analyze_files(&[ts(
            "p3_p0_f3.ts",
            "export function ok2(hs: string[], s: string, flag: boolean) { let p = '(?:' + hs.join('|') + ')'; if (flag) { p = hs.join('|'); return new RegExp(`^(?:${p})$`).test(s); } return new RegExp(`^${p}$`).test(s); }",
        )])
        .proven_count,
        0,
        "Pass3 P0-F3 TS early-return if reassignment"
    );

    // P0-G: prototype `.match(/[0-9]+/g)`, multi-param StrSeq pre_env, and inline arrow `opts = {}`
    for (name, src) in [
        (
            "match_digits",
            "export function safe(s: string) { const m: Record<string, number> = {}; for (const k of s.match(/[0-9]+/g) || []) { m[k] = (m[k] || 0) + 1; } return m; }",
        ),
        (
            "second_param_guard",
            "export function safe(a: string[], b: string[]) { if (!b.every(k => /^[0-9]+$/.test(k))) return {}; const src = a.length > 0 ? b : ['x']; const m: Record<string, number> = {}; for (const k of src) { m[k] = (m[k] || 0) + 1; } return m; }",
        ),
        (
            "default_arrow_cb",
            "export function outer(k: string, cb = () => { const opts = {}; return opts; }) { const opts = Object.create(null); return opts[k]; }",
        ),
        (
            "inline_map_arrow",
            "export function outer(k: string) { [1].map((opts = {}) => opts); const opts = Object.create(null); return opts[k]; }",
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[ts("p3_p0_g.ts", src)]).proven_count,
            0,
            "Pass3 P0-G prototype {name}"
        );
    }

    // P0-H: path_prefix Reach::Unknown (unmodelled guard like `rel.isalnum()`) must NOT emit Proved
    assert_eq!(
        proof::analyze_files(&[py(
            "p3_p0_h.py",
            "import os\ndef is_safe(root: str, rel: str) -> bool:\n    if not rel.isalnum():\n        return False\n    base = os.path.abspath(root)\n    full = os.path.abspath(os.path.join(base, rel))\n    return full.startswith(base)\n",
        )])
        .proven_count,
        0,
        "Pass3 P0-H path_prefix Reach::Unknown"
    );

    // P0-I: UTF-8 slice `.saturating_add(1)` & heuristic ZeroDivisor behind opaque guard must NOT emit Discharged
    assert_eq!(
        proof::analyze_files(&[rust(
            "p3_p0_i1.rs",
            "pub fn bug(s: &str, n: usize) -> &str { let idx = s.ceil_char_boundary(n).saturating_add(1); &s[..idx] }",
        )])
        .discharged_count,
        0,
        "Pass3 P0-I1 ceil_char_boundary.saturating_add"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p3_p0_i2.rs",
            "pub fn bug(a: u32, den: u32) -> u32 { if opaque(den) { if den == 0 { return 0; } } a / den }",
        )])
        .discharged_count,
        0,
        "Pass3 P0-I2 opaque-guarded ZeroDivisor heuristic"
    );

    // P1-A: Replay::exits includes assert! so opaque branch with assert! taints
    assert_eq!(
        proof::analyze_files(&[rust(
            "p3_p1_a.rs",
            "pub fn safe(x: u32, d: u32) -> u32 { if is_zero(d) { assert!(d != 0); } x / d }",
        )])
        .proven_count,
        0,
        "Pass3 P1-A exits() includes assert!"
    );

    // P1-B: match with >= 2 Tri::Free arms must NOT self-taint real bug
    assert_eq!(
        proof::analyze_files(&[rust(
            "p3_p1_b.rs",
            "pub fn bug(x: u32, d: u32, tag: i32) -> u32 { match tag { 0 => return 0, 1 => {} _ => {} } x / d }",
        )])
        .proven_count,
        1,
        "Pass3 P1-B multi-arm match real bug"
    );

    // P2 #1: assert_eq!(f(tag), g(tag)) must NOT self-taint real bug
    assert_eq!(
        proof::analyze_files(&[rust(
            "p3_p2_1.rs",
            "pub fn bug(x: u32, d: u32, tag: i32) -> u32 { debug_assert_eq!(tag, tag); x / d }",
        )])
        .proven_count,
        1,
        "Pass3 P2-1 assert_eq self-taint + debug_assert_eq"
    );

    // P2 #2: innermost for-loop wins when shadowed by outer numeric loop
    let r_p2_2 = proof::analyze_files(&[ts(
        "p3_p2_2.ts",
        "export function bug(items: string[]) { const m: Record<string, number> = {}; for (let k = 0; k < 2; k++) { for (const k of items) { m[k] = (m[k] || 0) + 1; } } return m; }",
    )]);
    assert_eq!(
        r_p2_2.proven_count, 1,
        "Pass3 P2-2 innermost for loop: {r_p2_2:?}"
    );

    // P2 #3: TS `as Map<string, number>` inside default param must not swallow next param
    assert_eq!(
        proof::analyze_files(&[ts(
            "p3_p2_3.ts",
            "export function f(a = x as Map<string, number>, k: string) { const m: Record<string, number> = {}; return m[k]; }",
        )])
        .proven_count,
        1,
        "Pass3 P2-3 TS generic as-cast in default param"
    );

    // P2 #4: `let has_nan = xs.iter().any(|x| x.is_nan())` (no exit/filter) must NOT discharge sort_by
    assert_eq!(
        proof::analyze_files(&[rust(
            "p3_p2_4.rs",
            "pub fn bug(xs: &mut [f64]) { let has_nan = xs.iter().any(|x| x.is_nan()); let _ = has_nan; xs.sort_by(|a, b| a.partial_cmp(b).unwrap()); }",
        )])
        .proven_count,
        1,
        "Pass3 P2-4 non-filtering is_nan binding"
    );

    // P2 #5: Python named backreference `(?P=name)` must return None
    assert_eq!(
        rx::anchor_precedence("^(?P<w>a)|(?P=w)$", rx::Implicit::None),
        None,
        "Pass3 P2-5 Python (?P=name) backreference"
    );
}

#[test]
fn neon_pass4_all_17_regressions() {
    let py = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "python",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let ts = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "typescript",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let go = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "go",
        lines: src.lines().map(str::to_owned).collect(),
    };

    // P0-1: Python `if '|' in p: p = f'(?:{p})'` & TS expression arrow `() => p = ...` & unbraced `if`
    assert_eq!(
        proof::analyze_files(&[py(
            "p4_p0_1a.py",
            "import re\ndef ok(hs, s):\n    p = '|'.join(hs)\n    if '|' in p:\n        p = f'(?:{p})'\n    return re.search(f'^{p}$', s)\n",
        )])
        .proven_count,
        0,
        "Pass4 P0-1a Python if-block wrapping p"
    );
    assert_eq!(
        proof::analyze_files(&[ts(
            "p4_p0_1b.ts",
            "export function ok(hs: string[], s: string) { let p = '(?:' + hs.join('|') + ')'; const later = () => p = hs.join('|'); return new RegExp(`^${p}$`).test(s); }",
        )])
        .proven_count,
        0,
        "Pass4 P0-1b TS expression arrow"
    );
    assert_eq!(
        proof::analyze_files(&[py(
            "p4_p2_3.py",
            "import re\ndef ok(hs, s):\n    p = '(?:' + '|'.join(hs) + ')'\n    def helper(cfg={}):\n        p = '|'.join(hs)\n        return p\n    return re.search(f'^{p}$', s)\n",
        )])
        .proven_count,
        0,
        "Pass4 P2-3 Python nested def with dict default"
    );

    // P0-2: `.all(|x| x.is_finite())` must NOT emit False PROVEN; non-exiting `if any(is_nan)` must NOT emit False DISCHARGED
    let r_p0_2a = proof::analyze_files(&[rust(
        "p4_p0_2a.rs",
        "pub fn safe(xs: &mut [f64]) { assert!(xs.iter().all(|x| x.is_finite())); xs.sort_by(|a, b| a.partial_cmp(b).unwrap()); }",
    )]);
    assert_eq!(
        r_p0_2a.proven_count, 0,
        "Pass4 P0-2a assert .all(is_finite): {r_p0_2a:?}"
    );
    let r_p0_2b = proof::analyze_files(&[rust(
        "p4_p0_2b.rs",
        "pub fn bug(xs: &mut [f64]) { if xs.iter().any(|x| x.is_nan()) { println!(\"warn\"); } xs.sort_by(|a, b| a.partial_cmp(b).unwrap()); }",
    )]);
    assert_eq!(
        r_p0_2b.discharged_count, 0,
        "Pass4 P0-2b non-exiting if any(is_nan): {r_p0_2b:?}"
    );

    // P0-3: default-param arrow callback must NOT promote to module scope; anon function/block; regex .split; ternary condition-only
    for (name, src) in [
        (
            "default_arrow_mod_scope",
            "const opts = Object.create(null); export function safe(k: string, cb = () => { const opts = {}; return opts; }) { return opts[k]; }",
        ),
        (
            "anon_function_cb",
            "export function safe2(k: string) { const opts = Object.create(null); [1].map(function(opts = {}) { return opts; }); return opts[k]; }",
        ),
        (
            "inner_block_opts",
            "export function safe2b(k: string) { const opts = Object.create(null); { const opts = {}; console.log(opts); } return opts[k]; }",
        ),
        (
            "regex_split_digits",
            "export function safe3(s: string) { const m: Record<string, number> = {}; for (const k of s.split(/[^0-9]+/)) { m[k] = (m[k] || 0) + 1; } return m; }",
        ),
        (
            "ternary_cond_only",
            "export function safe4(items: string[]) { const src = items.length > 0 ? ['a', 'b'] : ['c']; const m: Record<string, number> = {}; for (const k of src) { m[k] = (m[k] || 0) + 1; } return m; }",
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[ts("p4_p0_3.ts", src)]).proven_count,
            0,
            "Pass4 P0-3 prototype {name}"
        );
    }

    // P0-4: exhaustive Rust match without `_`, tagless Go switch partitioning all ints, TS switch `invariant` & opaque break taint
    assert_eq!(
        proof::analyze_files(&[rust(
            "p4_p0_4a1.rs",
            "pub fn safe(x: u32, d: u32, opt: Option<i32>) -> u32 { match opt { Some(_) => { if is_zero(d) { return 0; } } None => return 0 } x / d }",
        )])
        .proven_count,
        0,
        "Pass4 P0-4a1 exhaustive Rust Option match opaque guard"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p4_p0_4a2.rs",
            "pub fn safe(x: u32, d: u32, opt: Option<i32>) -> u32 { match opt { Some(_) => { if d == 0 { return 0; } } None => return 0 } x / d }",
        )])
        .proven_count,
        0,
        "Pass4 P0-4a2 exhaustive Rust Option match exact guard"
    );
    assert_eq!(
        proof::analyze_files(&[go(
            "p4_p0_4b.go",
            "package p\nfunc Safe(x, d, n int) int {\n    switch {\n    case n > 0:\n        return 1\n    case n <= 0:\n        return -1\n    }\n    return x / d\n}\n",
        )])
        .proven_count,
        0,
        "Pass4 P0-4b tagless Go switch partitioning all ints"
    );
    assert_eq!(
        proof::analyze_files(&[ts(
            "p4_p0_4c1.ts",
            "export function safe(k: string, tag: number) { const m: Record<string, number> = {}; switch (tag) { case 0: invariant(k !== 'constructor'); default: return 0; } return m[k]; }",
        )])
        .proven_count,
        0,
        "Pass4 P0-4c1 TS switch invariant not break"
    );
    assert_eq!(
        proof::analyze_files(&[ts(
            "p4_p0_4c2.ts",
            "export function bug(k: string, tag: number) { const m: Record<string, number> = {}; switch (tag) { case 0: if (allow(k)) break; default: return 0; } return m[k]; }",
        )])
        .discharged_count,
        0,
        "Pass4 P0-4c2 TS switch opaque break taint preserved"
    );

    // P0-5: Replay::exits inspects nested `{ ... }` blocks so opaque `if` with nested `if den == 0 { return 0; }` yields Open (0 PROVEN, 0 DISCHARGED)
    let r_p0_5 = proof::analyze_files(&[rust(
        "p4_p0_5.rs",
        "pub fn safe(a: u32, den: u32) -> u32 { if is_invalid(den) { if den == 0 { return 0; } } a / den }",
    )]);
    assert_eq!(
        r_p0_5.proven_count, 0,
        "Pass4 P0-5 nested exit no false PROVEN: {r_p0_5:?}"
    );
    assert_eq!(
        r_p0_5.discharged_count, 0,
        "Pass4 P0-5 nested exit no false DISCHARGED: {r_p0_5:?}"
    );

    // P0-6: utf8_slice strict whitelist rejects unwrap_or(1), non-ident receiver, .max(1), `| 1`
    for (name, src) in [
        (
            "unwrap_or_1",
            "pub fn bug1(s: &str, pat: &str) -> &str { let idx = s.find(pat).unwrap_or(1); &s[..idx] }",
        ),
        (
            "non_ident_recv",
            "pub fn bug2(s: &str, other: &str, n: usize) -> &str { let idx = other.ceil_char_boundary(n); &s.as_str()[..idx] }",
        ),
        (
            "max_1",
            "pub fn bug3(s: &str, n: usize) -> &str { let idx = s.ceil_char_boundary(n).max(1); &s[..idx] }",
        ),
        (
            "bitor_1",
            "pub fn bug4(s: &str, n: usize) -> &str { let idx = s.ceil_char_boundary(n) | 1; &s[..idx] }",
        ),
    ] {
        let r = proof::analyze_files(&[rust("p4_p0_6.rs", src)]);
        assert_eq!(r.discharged_count, 0, "Pass4 P0-6 utf8_slice {name}: {r:?}");
    }

    // P0-8: path_prefix module constant BASE and multi-param t_flow
    assert_eq!(
        proof::analyze_files(&[py(
            "p4_p0_8a.py",
            "import os\nBASE = os.path.abspath('/srv/app')\ndef is_safe(rel: str) -> bool:\n    if not rel.isalnum():\n        return False\n    full = os.path.abspath(os.path.join(BASE, rel))\n    return full.startswith(BASE)\n",
        )])
        .proven_count,
        0,
        "Pass4 P0-8a path_prefix module constant BASE"
    );
    assert_eq!(
        proof::analyze_files(&[py(
            "p4_p0_8b.py",
            "import os\ndef is_safe(root: str, subdir: str, rel: str) -> bool:\n    if not rel.isalnum():\n        return False\n    base = os.path.abspath(os.path.join(root, subdir))\n    full = os.path.abspath(os.path.join(base, rel))\n    return full.startswith(base)\n",
        )])
        .proven_count,
        0,
        "Pass4 P0-8b path_prefix multi-param t_flow"
    );

    // P0-9: Rust f32 precision preserved across arithmetic and f32 literals
    for (name, src) in [
        (
            "f32_mul_inf",
            "pub fn safe1(a: u32, d: u32) -> u32 { let x = 1e38f64 as f32; if (x * 10.0).is_infinite() { return 0; } a / d }",
        ),
        (
            "f32_ulp_round",
            "pub fn safe2(a: u32, d: u32) -> u32 { let x = 16_777_216u32 as f32; if (x + 1.0) == x { return 0; } a / d }",
        ),
        (
            "f32_lit_inf",
            "pub fn safe3(a: u32, d: u32) -> u32 { if (1e40f32).is_infinite() { return 0; } a / d }",
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[rust("p4_p0_9.rs", src)]).proven_count,
            0,
            "Pass4 P0-9 Rust f32 {name}"
        );
    }

    // P1-1: assert_ne!(tag, tag) & assert_eq!(tag, tag + 1) taint conservatively
    for (name, src) in [
        (
            "assert_ne_self",
            "pub fn safe(x: u32, d: u32, tag: i32) -> u32 { assert_ne!(tag, tag); x / d }",
        ),
        (
            "assert_eq_plus_1",
            "pub fn safe(x: u32, d: u32, tag: i32) -> u32 { assert_eq!(tag, tag + 1); x / d }",
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[rust("p4_p1_1.rs", src)]).proven_count,
            0,
            "Pass4 P1-1 {name}"
        );
    }

    // P1-2: Go `if opaque(d) {} else { return 0 }` and `if tag == 0 {} else { d = 1 }` must NOT emit False DISCHARGED
    assert_eq!(
        proof::analyze_files(&[go(
            "p4_p1_2a.go",
            "package p\nfunc Bug1(x, d int) int { if opaque(d) {} else { return 0 }; return x / d }\n",
        )])
        .discharged_count,
        0,
        "Pass4 P1-2a Go Tri::Unknown else return"
    );
    assert_eq!(
        proof::analyze_files(&[go(
            "p4_p1_2b.go",
            "package p\nfunc Bug2(x, d, tag int) int { if tag == 0 {} else { d = 1 }; return x / d }\n",
        )])
        .proven_count,
        1,
        "Pass4 P1-2b Go Tri::Free else assignment"
    );

    // P1-3: block-scoped `if (false) { const opts = Object.create(null); }` must NOT hide real bug
    assert_eq!(
        proof::analyze_files(&[ts(
            "p4_p1_3.ts",
            "export function bug(k: string) { const opts: Record<string, number> = {}; if (false) { const opts = Object.create(null); console.log(opts); } return opts[k]; }",
        )])
        .proven_count,
        1,
        "Pass4 P1-3 block-scoped Object.create(null)"
    );

    // P2 #1 & #2: TS `a = x as number < y, k: string` AND inner C-style `for` reading `k.length`
    assert_eq!(
        proof::analyze_files(&[ts(
            "p4_p2_1.ts",
            "export function f(a = x as number < y, k: string) { const m: Record<string, number> = {}; return m[k]; }",
        )])
        .proven_count,
        1,
        "Pass4 P2-1 TS as number < y"
    );
    assert_eq!(
        proof::analyze_files(&[ts(
            "p4_p2_2.ts",
            "export function bug(items: string[]) { const m: Record<string, number> = {}; for (const k of items) { for (let j = 0; j < k.length; j++) { m[k] = (m[k] || 0) + 1; } } return m; }",
        )])
        .proven_count,
        1,
        "Pass4 P2-2 C-for reading k.length"
    );
}

#[test]
fn neon_pass5_all_15_regressions() {
    let py = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "python",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let ts = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "typescript",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let go = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "go",
        lines: src.lines().map(str::to_owned).collect(),
    };

    // P0-1 & P1-1: f32 division, equality, is_normal, and `: f32` annotation taint conservatively (0 PROVEN, 0 DISCHARGED)
    for (name, src) in [
        (
            "f32_div",
            "pub fn safe(d: u32) -> f32 { 1.0f32 / (d as f32) }",
        ),
        (
            "f32_eq_safe",
            "pub fn safe(a: u32, d: u32) -> u32 { let x = 0.1f32; if x == 0.1 { return 0; } a / d }",
        ),
        (
            "f32_ne_bug",
            "pub fn bug(a: u32, d: u32) -> u32 { let x = 0.1f32; if x != 0.1 { return 0; } a / d }",
        ),
        (
            "f32_subnormal",
            "pub fn safe(a: u32, d: u32) -> u32 { let x = 1e-40f32; if !x.is_normal() { return 0; } a / d }",
        ),
        (
            "f32_annot",
            "pub fn safe(a: u32, d: u32) -> u32 { let x: f32 = 1e38; if (x * 10.0).is_infinite() { return 0; } a / d }",
        ),
    ] {
        let r = proof::analyze_files(&[rust("p5_p0_1.rs", src)]);
        assert_eq!(
            r.proven_count, 0,
            "Pass5 P0-1 {name} no false PROVEN: {r:?}"
        );
        assert_eq!(
            r.discharged_count, 0,
            "Pass5 P0-1 {name} no false DISCHARGED: {r:?}"
        );
    }
    assert_eq!(
        proof::analyze_files(&[go(
            "p5_p0_1.go",
            "package p\nfunc Safe(d int) float32 { return float32(1) / float32(d) }\n"
        )])
        .proven_count,
        0,
        "Pass5 P0-1 Go float32 div"
    );

    // P0-2: Replay::exits must NOT skip Rust `match` arms `=> { return 0; }`
    assert_eq!(
        proof::analyze_files(&[rust(
            "p5_p0_2.rs",
            "pub fn safe(a: u32, d: u32, opt: Option<i32>) -> u32 { if is_zero(d) { match opt { Some(_) => { return 0; } None => { return 0; } } } a / d }",
        )])
        .proven_count,
        0,
        "Pass5 P0-2 Rust match inside opaque if"
    );

    // P0-3: chain_inner Tri::Free exact 2-branch evaluation (no false DISCHARGED!)
    assert_eq!(
        proof::analyze_files(&[rust(
            "p5_p0_3a.rs",
            "pub fn bug(x: u32, mut d: u32, tag: i32) -> u32 { if tag == 0 { d = 1; } else {} x / d }",
        )])
        .proven_count,
        1,
        "Pass5 P0-3a Tri::Free else empty preserves witness"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p5_p0_3b.rs",
            "pub fn bug(x: u32, mut d: u32, tag: i32, flag: bool) -> u32 { if tag == 0 { if flag { return 0; } } else { d = 1; } x / d }",
        )])
        .proven_count,
        1,
        "Pass5 P0-3b Tri::Free conditional exit in then"
    );

    // P0-4: chain_inner Tri::Unknown never lets mutating else emit False PROVEN or False DISCHARGED
    let r_p0_4a = proof::analyze_files(&[rust(
        "p5_p0_4a.rs",
        "pub fn safe(a: u32, d: u32) -> u32 { let mut denom = 1u32; if is_zero(d) { denom = 1; } else { denom = d; } a / denom }",
    )]);
    assert_eq!(
        r_p0_4a.proven_count, 0,
        "Pass5 P0-4a Tri::Unknown else write no false PROVEN"
    );
    let r_p0_4b = proof::analyze_files(&[go(
        "p5_p0_4b.go",
        "package p\nfunc Bug(a, d int) int { if opaque(d) {} else { d = 1 }; return a / d }\n",
    )]);
    assert_eq!(
        r_p0_4b.discharged_count, 0,
        "Pass5 P0-4b Tri::Unknown else write no false DISCHARGED"
    );

    // P0-5: switch break+return in Tri::True & non-exiting Tri::Unknown arm in Rust match (no false DISCHARGED)
    assert_eq!(
        proof::analyze_files(&[go(
            "p5_p0_5a.go",
            "package p\nfunc Bug(x, d int, flag bool) int { switch 0 { case 0: if flag { break }; return 0 }; return x / d }\n",
        )])
        .discharged_count,
        0,
        "Pass5 P0-5a Go switch break+return"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p5_p0_5b.rs",
            "pub fn bug(x: u32, d: u32, opt: Option<u32>) -> u32 { match opt { Some(_) if opaque(d) => {} Some(_) => return 0, None => return 0 } x / d }",
        )])
        .discharged_count,
        0,
        "Pass5 P0-5b Rust match unknown arm"
    );

    // P0-6: all 5 utf8_slice bypasses must NOT emit False DISCHARGED
    for (name, src) in [
        (
            "inclusive_range",
            "pub fn bug(s: &str, n: usize) -> &str { let idx = s.ceil_char_boundary(n); &s[..=idx] }",
        ),
        (
            "shr_1",
            "pub fn bug(s: &str, n: usize) -> &str { let idx = s.ceil_char_boundary(n) >> 1; &s[..idx] }",
        ),
        (
            "add_assign",
            "pub fn bug(s: &str, n: usize) -> &str { let mut idx = s.ceil_char_boundary(n); idx += 1; &s[..idx] }",
        ),
        (
            "field_alias",
            "pub fn bug(s: &str, other: &Holder, n: usize) -> &str { let idx = other.s.ceil_char_boundary(n); &s[..idx] }",
        ),
        (
            "cond_fallback",
            "pub fn bug(s: &str, n: usize, flag: bool) -> &str { let idx = if flag { s.ceil_char_boundary(n) } else { 1 }; &s[..idx] }",
        ),
    ] {
        let r = proof::analyze_files(&[rust("p5_p0_6.rs", src)]);
        assert_eq!(r.discharged_count, 0, "Pass5 P0-6 utf8_slice {name}: {r:?}");
    }

    // P0-7: closure mutating outer p, Python annotated reassign `p: str = ...`, walrus `:=`
    assert_eq!(
        proof::analyze_files(&[ts(
            "p5_p0_7a.ts",
            "export function ok(hs: string[], s: string) { let p = hs.join('|'); const wrap = () => { p = `(?:${p})`; }; wrap(); return new RegExp(`^${p}$`).test(s); }",
        )])
        .proven_count,
        0,
        "Pass5 P0-7a JS closure mutating outer p"
    );
    assert_eq!(
        proof::analyze_files(&[py(
            "p5_p0_7b.py",
            "import re\ndef ok(hs: list[str], s: str):\n    p = '|'.join(hs)\n    p: str = f'(?:{p})'\n    return re.search(f'^{p}$', s)\n",
        )])
        .proven_count,
        0,
        "Pass5 P0-7b Python annotated reassign"
    );

    // P0-8: braced closure `assert!(xs.iter().all(|x| { x.is_finite() }))` & inverted `.filter(|x| x.is_nan())`
    assert_eq!(
        proof::analyze_files(&[rust(
            "p5_p0_8a.rs",
            "pub fn safe(xs: &mut [f64]) { assert!(xs.iter().all(|x| { x.is_finite() })); xs.sort_by(|a, b| a.partial_cmp(b).unwrap()); }",
        )])
        .proven_count,
        0,
        "Pass5 P0-8a braced closure is_finite"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p5_p0_8b.rs",
            "pub fn bug(xs: &[f64]) -> Vec<f64> { let mut ys: Vec<f64> = xs.iter().copied().filter(|x| x.is_nan()).collect(); ys.sort_by(|a, b| a.partial_cmp(b).unwrap()); ys }",
        )])
        .discharged_count,
        0,
        "Pass5 P0-8b inverted filter is_nan no false DISCHARGED"
    );

    // P0-9 & P1-3: s.split(""), [items.length], function*(opts = {}), lookup before opts = {}
    for (name, src) in [
        (
            "split_empty",
            "export function safe(s: string) { const m: Record<string, number> = {}; for (const k of s.split('')) { m[k] = (m[k] || 0) + 1; } return m; }",
        ),
        (
            "array_len",
            "export function safe(items: string[]) { const src = [items.length]; const m: Record<string, number> = {}; for (const k of src) { m[k] = (m[k] || 0) + 1; } return m; }",
        ),
        (
            "gen_fn",
            "export function safe(k: string) { const opts = Object.create(null); [1].map(function*(opts = {}) { yield opts; }); return opts[k]; }",
        ),
        (
            "lookup_before_assign",
            "export function safe(k: string) { let opts: Record<string, number> = Object.create(null); const v = opts[k]; opts = {}; return v; }",
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[ts("p5_p0_9.ts", src)]).proven_count,
            0,
            "Pass5 P0-9/P1-3 prototype {name}"
        );
    }

    // P1-2: assert!(tag != tag) taints conservatively
    assert_eq!(
        proof::analyze_files(&[rust(
            "p5_p1_2.rs",
            "pub fn safe(x: u32, d: u32, tag: i32) -> u32 { assert!(tag != tag); x / d }",
        )])
        .proven_count,
        0,
        "Pass5 P1-2 assert!(tag != tag)"
    );

    // P2-1: `x as Score < y, k: string` AND `new Ns.Map<string, number>(), k: string`
    assert_eq!(
        proof::analyze_files(&[ts(
            "p5_p2_1a.ts",
            "export function bug(a = x as Score < y, k: string) { const m: Record<string, number> = {}; return m[k]; }",
        )])
        .proven_count,
        1,
        "Pass5 P2-1a x as Score < y"
    );
    assert_eq!(
        proof::analyze_files(&[ts(
            "p5_p2_1b.ts",
            "export function bug(a = new Ns.Map<string, number>(), k: string) { const m: Record<string, number> = {}; return m[k]; }",
        )])
        .proven_count,
        1,
        "Pass5 P2-1b new Ns.Map<string, number>()"
    );
}

#[test]
fn neon_pass6_all_18_regressions() {
    let rust = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "rust",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let go = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "go",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let ts = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "typescript",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let py = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "python",
        lines: src.lines().map(str::to_owned).collect(),
    };

    // P0-1: Val::Tainted preserved across Eval::equal, Eval::binary, ||, bitwise, Go float32
    for (name, src) in [
        (
            "eq",
            "pub fn safe(a: u32, d: u32) -> u32 { if 0.1f32 == 0.1 { return 0; } a / d }",
        ),
        (
            "mul",
            "pub fn safe(a: u32, d: u32) -> u32 { if (1e38f32 * 10.0).is_infinite() { return 0; } a / d }",
        ),
        (
            "or",
            "pub fn safe(a: u32, d: u32) -> u32 { if 1e40f32.is_infinite() || 1e40f32.is_nan() { return 0; } a / d }",
        ),
        (
            "bit",
            "pub fn safe(a: u32, d: u32) -> u32 { if (1 | 2) == 3 { return 0; } a / d }",
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[rust("p6_p0_1.rs", src)]).proven_count,
            0,
            "Pass6 P0-1 {name}"
        );
    }
    assert_eq!(
        proof::analyze_files(&[go(
            "p6_p0_1.go",
            "package p\nfunc Safe(a, d int) int { if float32(1) == 1 { return 0 }; return a / d }\n"
        )])
        .proven_count,
        0,
        "Pass6 P0-1 Go float32 =="
    );

    // P0-2: f32 variable tracking across reassignment and `let ... else`
    let r_p0_2a = proof::analyze_files(&[rust(
        "p6_p0_2a.rs",
        "pub fn safe(a: u32, d: u32) -> u32 { let mut x: f32 = 0.0; x = 16_777_216.0; if (x + 1.0) == x { return 0; } a / d }",
    )]);
    assert_eq!(r_p0_2a.proven_count, 0, "Pass6 P0-2a f32 reassign safe");
    let r_p0_2b = proof::analyze_files(&[rust(
        "p6_p0_2b.rs",
        "pub fn bug(a: u32, d: u32) -> u32 { let mut x: f32 = 0.0; x = 16_777_216.0; if (x + 1.0) != x { return 0; } a / d }",
    )]);
    assert_eq!(
        r_p0_2b.discharged_count, 0,
        "Pass6 P0-2b f32 reassign bug no false DISCHARGED"
    );
    let r_p0_2c = proof::analyze_files(&[rust(
        "p6_p0_2c.rs",
        "pub fn bug(a: u32, d: u32) -> u32 { let Some(x): Option<f32> = Some(16_777_216.0) else { return 0; }; if (x + 1.0) != x { return 0; } a / d }",
    )]);
    assert_eq!(
        r_p0_2c.discharged_count, 0,
        "Pass6 P0-2c let-else Option<f32> no false DISCHARGED"
    );

    // P0-3: chain_inner Tri::Free pops scopes BEFORE snapshotting then_env / else_env
    let r_p0_3a = proof::analyze_files(&[rust(
        "p6_p0_3a.rs",
        "pub fn bug(x: u32, d: u32, tag: i32) -> u32 { if tag == 0 { let d = 1; let _ = d; } else { return 0; } x / d }",
    )]);
    assert_eq!(
        r_p0_3a.proven_count, 1,
        "Pass6 P0-3a inner let d=1 must not leak (bug proved)"
    );
    assert_eq!(
        r_p0_3a.discharged_count, 0,
        "Pass6 P0-3a no false DISCHARGED"
    );
    let r_p0_3b = proof::analyze_files(&[rust(
        "p6_p0_3b.rs",
        "pub fn safe(x: u32, mut d: u32, tag: i32) -> u32 { if d == 0 { d = 1; } if tag == 0 { let d = 0u32; let _ = d; } else { return 0; } x / d }",
    )]);
    assert_eq!(
        r_p0_3b.proven_count, 0,
        "Pass6 P0-3b inner let d=0 must not leak (no false PROVEN)"
    );
    let r_p0_3c = proof::analyze_files(&[go(
        "p6_p0_3c.go",
        "package p\nfunc Bug(x, d, tag int) int { if d := 1; tag == 0 { _ = d }; return x / d }\n",
    )]);
    assert_eq!(
        r_p0_3c.discharged_count, 0,
        "Pass6 P0-3c Go if-init d:=1 must not leak"
    );

    // P0-4: Tri::Free diverging branches cannot universally DISCHARGE bugs on the other branch
    for (name, f) in [
        (
            "rust_if",
            rust(
                "p6_p0_4a.rs",
                "pub fn bug(x: u32, d: u32, tag: i32) -> u32 { let mut denom = 1u32; if tag == 0 { denom = d; } x / denom }",
            ),
        ),
        (
            "rust_ifelse",
            rust(
                "p6_p0_4b.rs",
                "pub fn bug(x: u32, d: u32, tag: i32) -> u32 { let denom; if tag == 0 { denom = d; } else { denom = 1; } x / denom }",
            ),
        ),
        (
            "go_map",
            go(
                "p6_p0_4c.go",
                "package p\nfunc Bug(m map[int]int, tag int) { m = make(map[int]int); if tag == 0 { m = nil }; m[1] = 2 }\n",
            ),
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[f]).discharged_count,
            0,
            "Pass6 P0-4 {name} no false DISCHARGED"
        );
    }

    // P0-5: Replay::switch earlier Tri::Unknown & Tri::Free arms before wildcard
    assert_eq!(
        proof::analyze_files(&[rust(
            "p6_p0_5a.rs",
            "pub fn safe(x: u32, d: u32) -> u32 { match is_zero(d) { true => 0, _ => x / d } }"
        )])
        .proven_count,
        0,
        "Pass6 P0-5a match unknown before wildcard inside"
    );
    assert_eq!(
        proof::analyze_files(&[rust("p6_p0_5b.rs", "pub fn safe(x: u32, d: u32) -> u32 { let mut denom = 1u32; match is_zero(d) { true => {} _ => { denom = d; } } x / denom }")]).proven_count,
        0,
        "Pass6 P0-5b match unknown before wildcard after"
    );
    assert_eq!(
        proof::analyze_files(&[rust("p6_p0_5c.rs", "pub fn bug(x: u32, mut d: u32, tag: i32) -> u32 { match tag { 0 => {} _ => { d = 1; } } x / d }")]).discharged_count,
        0,
        "Pass6 P0-5c match free before wildcard no false DISCHARGED"
    );

    // P0-6: Rust match guard per-arm recording, self-cmp in if/parens, Go fallthrough
    for (name, f) in [
        (
            "match_guards",
            rust(
                "p6_p0_6a.rs",
                "pub fn safe(x: u32, d: u32, tag: i32) -> u32 { match tag { _ if tag == 0 => return 0, _ if tag != 0 => return 0, _ => {} } x / d }",
            ),
        ),
        (
            "if_self_cmp",
            rust(
                "p6_p0_6b.rs",
                "pub fn safe(x: u32, d: u32, tag: i32) -> u32 { if tag == tag { return 0; } x / d }",
            ),
        ),
        (
            "paren_assert",
            rust(
                "p6_p0_6c.rs",
                "pub fn safe(x: u32, d: u32, tag: i32) -> u32 { assert!((tag != tag)); x / d }",
            ),
        ),
        (
            "go_fallthrough",
            go(
                "p6_p0_6d.go",
                "package p\nfunc Safe(x, d int) int { switch d { case 0: fallthrough\ncase 1: return 0 }; return x / d }\n",
            ),
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[f]).proven_count,
            0,
            "Pass6 P0-6 {name}"
        );
    }

    // P0-7: Replay::exits inspects (...) and ignores Rust fn() pointer types
    assert_eq!(
        proof::analyze_files(&[rust("p6_p0_7a.rs", "pub fn safe(a: u32, d: u32) -> u32 { if is_zero(d) { consume(if d == 0 { return 0 } else { 1 }); } a / d }")]).proven_count,
        0,
        "Pass6 P0-7a paren exit"
    );
    assert_eq!(
        proof::analyze_files(&[rust("p6_p0_7b.rs", "pub fn safe(a: u32, d: u32, f: fn()) -> u32 { if is_zero(d) { match f as fn() { _ => return 0, } } a / d }")]).proven_count,
        0,
        "Pass6 P0-7b fn() type in match"
    );

    // P0-8: compound bitwise assignment `|=` and multi-target writes `d, _ = 1, 0`
    assert_eq!(
        proof::analyze_files(&[rust(
            "p6_p0_8a.rs",
            "pub fn safe(a: u32, mut d: u32) -> u32 { d |= 1; a / d }"
        )])
        .proven_count,
        0,
        "Pass6 P0-8a Rust d |= 1"
    );
    assert_eq!(
        proof::analyze_files(&[go(
            "p6_p0_8b.go",
            "package p\nfunc Safe(a, d int) int { if isZero(d) { d, _ = 1, 0 }; return a / d }\n"
        )])
        .proven_count,
        0,
        "Pass6 P0-8b Go multi-target write"
    );

    // P0-9: nan_elements total_cmp filter no false DISCHARGED; alias retain & closure guard no false PROVEN
    assert_eq!(
        proof::analyze_files(&[rust("p6_p0_9a.rs", "pub fn bug(xs: &[f64]) -> Vec<f64> { let mut ys: Vec<f64> = xs.iter().copied().filter(|x| x.total_cmp(&0.0).is_ge()).collect(); ys.sort_by(|a, b| a.partial_cmp(b).unwrap()); ys }")]).discharged_count,
        0,
        "Pass6 P0-9a total_cmp filter no false DISCHARGED"
    );
    assert_eq!(
        proof::analyze_files(&[rust("p6_p0_9b.rs", "pub fn safe(xs: &[f64]) -> Vec<f64> { let mut ys = xs.to_vec(); ys.retain(|x| !x.is_nan()); ys.sort_by(|a, b| a.partial_cmp(b).unwrap()); ys }")]).proven_count,
        0,
        "Pass6 P0-9b local alias ys.retain"
    );
    assert_eq!(
        proof::analyze_files(&[rust("p6_p0_9c.rs", "pub fn safe(xs: &mut [f64]) { xs.sort_by(|a, b| { if a.is_nan() || b.is_nan() { return std::cmp::Ordering::Equal; } a.partial_cmp(b).unwrap() }); }")]).proven_count,
        0,
        "Pass6 P0-9c closure NaN guard"
    );

    // P0-10: is_pipe_joined_binding JS destructuring, &&=, object method, Python tuple unpacking
    for (name, f) in [
        (
            "js_destr",
            ts(
                "p6_p0_10a.ts",
                "export function ok(hs: string[], s: string) { let p = hs.join('|'); ({ p } = { p: `(?:${p})` }); return new RegExp(`^${p}$`).test(s); }",
            ),
        ),
        (
            "js_and_eq",
            ts(
                "p6_p0_10b.ts",
                "export function ok(hs: string[], s: string) { let p = hs.join('|'); p &&= `(?:${p})`; return new RegExp(`^${p}$`).test(s); }",
            ),
        ),
        (
            "js_obj_method",
            ts(
                "p6_p0_10c.ts",
                "export function ok(hs: string[], s: string) { let p = hs.join('|'); const obj = { run() { p = `(?:${p})`; } }; obj.run(); return new RegExp(`^${p}$`).test(s); }",
            ),
        ),
        (
            "py_tuple",
            py(
                "p6_p0_10d.py",
                "import re\ndef ok(hs, s):\n    p = '|'.join(hs)\n    p, _ = f'(?:{p})', 0\n    return re.search(f'^{p}$', s)\n",
            ),
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[f]).proven_count,
            0,
            "Pass6 P0-10 {name}"
        );
    }

    // P0-11, P0-12, P2-18: prototype arrow object ret, reassign, length concat, post-lookup hasOwn, obj.k++
    for (name, src) in [
        (
            "arrow_obj_ret",
            "export function safe(k: string) { const opts = Object.create(null); [1].map((opts = {}): { a: number } => ({ a: 1 })); return opts[k]; }",
        ),
        (
            "reassign_null",
            "export function safe(k: string) { let opts: Record<string, number> = {}; opts = Object.create(null); return opts[k]; }",
        ),
        (
            "len_str_iter",
            "export function safe(items: string[]) { const tag = \"n\" + items.length; const m: Record<string, number> = {}; for (const k of tag) { m[k] = (m[k] || 0) + 1; } return m; }",
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[ts("p6_p0_11.ts", src)]).proven_count,
            0,
            "Pass6 P0-11 {name}"
        );
    }
    let r_p0_12 = proof::analyze_files(&[ts(
        "p6_p0_12.ts",
        "export function bug(k: string) { const m: Record<string, number> = {}; const v = m[k]; if (!Object.hasOwn(m, k)) { return v; } return v; }",
    )]);
    assert_eq!(
        r_p0_12.discharged_count, 0,
        "Pass6 P0-12 post-lookup hasOwn no false DISCHARGED"
    );
    assert_eq!(
        r_p0_12.proven_count, 1,
        "Pass6 P0-12 unguarded m[k] before hasOwn proved"
    );

    // P0-13: split_params generic function call in default value
    assert_eq!(
        proof::analyze_files(&[ts("p6_p0_13a.ts", "function helper(a = makeMap<string, number>(), safeKey: string, badKey: string) { const m: Record<string, number> = {}; return m[safeKey]; }\nexport function clean(userInput: string) { return helper(undefined, \"ok\", userInput); }")]).proven_count,
        0,
        "Pass6 P0-13a generic call default param no false PROVEN"
    );
    assert_eq!(
        proof::analyze_files(&[ts("p6_p0_13b.ts", "function helper2(a = makeMap<string, number>(), badKey: string, safeKey: string) { const m: Record<string, number> = {}; return m[badKey]; }\nexport function entry(userInput: string) { return helper2(undefined, userInput, \"ok\"); }")]).discharged_count,
        0,
        "Pass6 P0-13b generic call default param no false DISCHARGED"
    );

    // P0-14: module_consts ignores float consts & mutable globals
    assert_eq!(
        proof::analyze_files(&[rust("p6_p0_14a.rs", "const A: f64 = 1.0;\nconst B: f64 = 2.0;\npub fn safe(x: u32, d: u32) -> u32 { if A / B > 0.0 { return 0; } x / d }")]).proven_count,
        0,
        "Pass6 P0-14a float const no false PROVEN"
    );
    assert_eq!(
        proof::analyze_files(&[rust("p6_p0_14b.rs", "const A: f64 = 1.0;\nconst B: f64 = 2.0;\npub fn bug(x: u32, d: u32) -> u32 { if A / B == 0.0 { return 0; } x / d }")]).discharged_count,
        0,
        "Pass6 P0-14b float const no false DISCHARGED"
    );
    assert_eq!(
        proof::analyze_files(&[go("p6_p0_14c.go", "package p\nvar enabled = 0\nfunc Enable() { enabled = 1 }\nfunc Bug(x, d int) int { if enabled == 0 { return 0 }; return x / d }\n")]).discharged_count,
        0,
        "Pass6 P0-14c mutable Go global var no false DISCHARGED"
    );

    // P1-16: inverted slice `&s[4..2]` & `if n < 3` no false DISCHARGED
    let r_p1_16a = proof::analyze_files(&[rust(
        "p6_p1_16a.rs",
        "pub fn bug(s: &str) -> &str { if s.len() < 4 || !s.is_char_boundary(2) || !s.is_char_boundary(4) { return \"\"; } &s[4..2] }",
    )]);
    assert_eq!(
        r_p1_16a.discharged_count, 0,
        "Pass6 P1-16a inverted slice no false DISCHARGED"
    );
    let r_p1_16b = proof::analyze_files(&[rust(
        "p6_p1_16b.rs",
        "pub fn bug(s: &str, n: usize) -> &str { if n < 3 { return \"\"; } &s[..n] }",
    )]);
    assert_eq!(
        r_p1_16b.discharged_count, 0,
        "Pass6 P1-16b usize n<3 no false DISCHARGED"
    );

    // P2-18: C-style for `obj.k++` must not shadow outer `for (const k of items)`
    assert_eq!(
        proof::analyze_files(&[ts("p6_p2_18.ts", "export function bug(items: string[], obj: { k: number }) { const m: Record<string, number> = {}; for (const k of items) { for (let i = 0; i < 1; i++, obj.k++) { m[k] = (m[k] || 0) + 1; } } return m; }")]).proven_count,
        1,
        "Pass6 P2-18 obj.k++ in inner for"
    );
}

#[test]
fn neon_pass7_all_21_regressions() {
    let rust = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "rust",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let go = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "go",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let ts = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "typescript",
        lines: src.lines().map(str::to_owned).collect(),
    };
    let py = |path: &str, src: &str| SourceFile {
        rel_path: path.into(),
        lang: "python",
        lines: src.lines().map(str::to_owned).collect(),
    };

    // P0-1: Program::caller respects arrival.existential (no interprocedural false DISCHARGED)
    assert_eq!(
        proof::analyze_files(&[rust("p7_p0_1.rs", "fn helper(x: u32, denom: u32) -> u32 { x / denom }\npub fn entry(x: u32, d: u32, tag: i32) -> u32 { let mut denom = 1u32; if tag == 0 { denom = d; } helper(x, denom) }")]).discharged_count,
        0,
        "Pass7 P0-1 interprocedural existential no false DISCHARGED"
    );

    // P0-2: prototype KeyOrigin::Element respects arrival_loop.existential
    assert_eq!(
        proof::analyze_files(&[ts("p7_p0_2.ts", "export function bug(items: string[], tag: number) { let safe = true; if (tag === 0) { safe = false; } const m: Record<string, number> = {}; for (const k of items) { if (safe) return m; m[k] = (m[k] || 0) + 1; } return m; }")]).discharged_count,
        0,
        "Pass7 P0-2 prototype loop existential no false DISCHARGED"
    );

    // P0-3: witness_env does not pin unrelated Ty::Uint params to 1
    for (name, src) in [
        (
            "slice_bug",
            "pub fn slice_bug(s: &str, n: usize) -> &str { if n == 1 { return \"\"; } &s[..1] }",
        ),
        (
            "div_bug",
            "pub fn div_bug(s: &str, n: usize) -> usize { if n == 1 { return 0; } 100 / s.len() }",
        ),
        (
            "sub_bug",
            "pub fn sub_bug(s: &str, n: usize) -> usize { if n == 1 { return 0; } s.len() - 1 }",
        ),
    ] {
        let r = proof::analyze_files(&[rust("p7_p0_3.rs", src)]);
        assert_eq!(
            r.discharged_count, 0,
            "Pass7 P0-3 {name} no false DISCHARGED"
        );
        assert_eq!(r.proven_count, 1, "Pass7 P0-3 {name} proved");
    }

    // P0-4: >>= and >> lexed/modeled cleanly without breaking nested generics
    assert_eq!(
        proof::analyze_files(&[rust(
            "p7_p0_4a.rs",
            "pub fn bug(a: u32, mut d: u32) -> u32 { d = 1; d >>= 1; a / d }"
        )])
        .discharged_count,
        0,
        "Pass7 P0-4a d >>= 1 no false DISCHARGED"
    );
    assert_eq!(
        proof::analyze_files(&[rust("p7_p0_4b.rs", "pub fn safe(a: u32, d: u32) -> u32 { let mut x = 2u32; x >>= 1; if x == 1 { return 0; } a / d }")]).proven_count,
        0,
        "Pass7 P0-4b x >>= 1 no false PROVEN"
    );
    assert_eq!(
        proof::analyze_files(&[rust(
            "p7_p0_4c.rs",
            "pub fn safe(a: u32, d: u32) -> u32 { if (8 >> 1) == 4 { return 0; } a / d }"
        )])
        .proven_count,
        0,
        "Pass7 P0-4c (8 >> 1) == 4 no false PROVEN"
    );

    // P0-5: Eval monotonicity on paths, give_up, match-expr, if-expr, constrained ternaries
    for (name, f) in [
        (
            "s1",
            rust(
                "p7_p0_5a.rs",
                "pub fn s1(a: u32, d: u32) -> u32 { if (0.1f32..1.0).contains(&0.5) { return 0; } a / d }",
            ),
        ),
        (
            "s2",
            rust(
                "p7_p0_5b.rs",
                "pub fn s2(a: u32, d: u32) -> u32 { if u32::MAX > 0 { return 0; } a / d }",
            ),
        ),
        (
            "s3",
            rust(
                "p7_p0_5c.rs",
                "pub fn s3(a: u32, d: u32) -> u32 { if std::mem::size_of::<u32>() == 4 { return 0; } a / d }",
            ),
        ),
        (
            "s4",
            rust(
                "p7_p0_5d.rs",
                "pub fn s4(a: u32, d: u32) -> u32 { let k = match 1 { 1 => 1, _ => 0 }; if k == 1 { return 0; } a / d }",
            ),
        ),
        (
            "s5",
            rust(
                "p7_p0_5e.rs",
                "pub fn s5(a: u32, d: u32, tag: i32) -> u32 { let k = if tag == 0 { 0.1f32 } else { 0.2f32 }; if k == 0.1 { return 0; } a / d }",
            ),
        ),
        (
            "s6",
            ts(
                "p7_p0_5f.ts",
                "export function s6(k: string, flag: number) { const m: Record<string, number> = {}; const v = flag ? 1 : 2; if (v > 0) return 0; return m[k]; }",
            ),
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[f]).proven_count,
            0,
            "Pass7 P0-5 {name}"
        );
    }

    // P0-6 & P2-2: type-inferred f32, Option<f32>, Go multi-var float32, no over-tainting on -> f32 / as f32
    for (name, f) in [
        (
            "inferred_f32",
            rust(
                "p7_p0_6a.rs",
                "pub fn bug(a: u32, d: u32) -> u32 { let mut x = 0.0f32; x = 16_777_216.0; if (x + 1.0) != x { return 0; } a / d }",
            ),
        ),
        (
            "option_f32",
            rust(
                "p7_p0_6b.rs",
                "pub fn bug(a: u32, d: u32) -> u32 { let Some(mut x): Option<f32> = Some(0.0) else { return 0; }; x = 16_777_216.0; if (x + 1.0) != x { return 0; } a / d }",
            ),
        ),
        (
            "go_multi_f32",
            go(
                "p7_p0_6c.go",
                "package p\nfunc Bug(x, y float32, a, d int) int { x = 16777216.0; if (x + 1.0) != x { return 0 }; _ = y; return a / d }\n",
            ),
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[f]).discharged_count,
            0,
            "Pass7 P0-6 {name}"
        );
    }
    assert_eq!(
        proof::analyze_files(&[rust(
            "p7_p2_2.rs",
            "pub fn f(d: u32) -> f32 { let d = 0u32; (1u32 / d) as f32 }"
        )])
        .proven_count,
        1,
        "Pass7 P2-2 -> f32 / as f32 must not over-taint d"
    );

    // P0-7 & P0-8 & P0-9: switch fallthrough, nested switch fallthrough, bool switch, case tag, Go switch init
    assert_eq!(
        proof::analyze_files(&[go("p7_p0_7a.go", "package p\nfunc Bug(x, d, tag int) int { denom := 1; switch tag { case 0: denom = d; fallthrough\ncase 1: return x / denom }; return 0 }\n")]).discharged_count,
        0,
        "Pass7 P0-7a Go fallthrough inside"
    );
    assert_eq!(
        proof::analyze_files(&[ts("p7_p0_7b.ts", "export function bug(k: string, tag: number) { const m: Record<string, number> = {}; let key = \"safe\"; switch (tag) { case 0: key = k; case 1: return m[key]; } }")]).discharged_count,
        0,
        "Pass7 P0-7b TS fallthrough inside"
    );
    assert_eq!(
        proof::analyze_files(&[go("p7_p0_8a.go", "package p\nfunc Bug(x, d int) int { switch d { case 0: switch 1 { case 1: fallthrough\ncase 2: _ = 0 }\ncase 1: return 0 }; return x / d }\n")]).discharged_count,
        0,
        "Pass7 P0-8a nested switch fallthrough no false DISCHARGED"
    );
    assert_eq!(
        proof::analyze_files(&[go("p7_p0_8b.go", "package p\nfunc Safe(x, d int) int { switch d { case 0: switch 1 { case 1: fallthrough\ncase 2: _ = 0 }\ncase 1: return x / d }; return 0 }\n")]).proven_count,
        0,
        "Pass7 P0-8b nested switch fallthrough no false PROVEN"
    );
    for (name, src) in [
        (
            "bool_switch",
            "package p\nfunc Safe(x, d int) int { ok := isReady(); switch ok { case true: return 0; case false: return 0 }; return x / d }\n",
        ),
        (
            "case_self",
            "package p\nfunc Safe(x, d, tag int) int { switch tag { case tag: return 0 }; return x / d }\n",
        ),
        (
            "init_bind",
            "package p\nfunc Safe(x, d int) int { switch y := 0; y { case 0: return 0 }; return x / d }\n",
        ),
        (
            "init_assign",
            "package p\nfunc Safe(x, d int) int { switch d = 1; { default: }; return x / d }\n",
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[go("p7_p0_9.go", src)]).proven_count,
            0,
            "Pass7 P0-9 {name}"
        );
    }

    // P0-10 & P2-1: operator precedence `!flag() || tag == tag`, correlated `tag == 0 || tag != 0` & `&&`
    for (name, src) in [
        (
            "not_or_eq",
            "pub fn s1(x: u32, d: u32, tag: i32) -> u32 { if !flag() || tag == tag { return 0; } x / d }",
        ),
        (
            "or_taut",
            "pub fn s2(x: u32, d: u32, tag: i32) -> u32 { if tag == 0 || tag != 0 { return 0; } x / d }",
        ),
        (
            "and_contra",
            "pub fn s3(x: u32, d: u32, tag: i32) -> u32 { assert!(tag == 0 && tag != 0); x / d }",
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[rust("p7_p0_10.rs", src)]).proven_count,
            0,
            "Pass7 P0-10 {name}"
        );
    }

    // P0-11: cross-language keyword gating (`class` in Rust, `mod` in Go)
    assert_eq!(
        proof::analyze_files(&[rust("p7_p0_11a.rs", "pub fn safe(a: u32, d: u32, class: u32) -> u32 { if is_zero(d) { if class == 0 { return 0; } } a / d }")]).proven_count,
        0,
        "Pass7 P0-11a Rust class ident"
    );
    assert_eq!(
        proof::analyze_files(&[go("p7_p0_11b.go", "package p\nfunc Safe(a, d int) int { mod := 1; if d == 0 { return 0 }; _ = mod; return a / d }\n")]).proven_count,
        0,
        "Pass7 P0-11b Go mod ident"
    );

    // P0-12: destructuring constants & sibling targets `(d, (x, y))`, `d, s[0]`
    for (name, f) in [
        (
            "rs_tuple",
            rust(
                "p7_p0_12a.rs",
                "pub fn safe(a: u32, d: u32) -> u32 { let (x, _y) = (1, 2); if x == 1 { return 0; } a / d }",
            ),
        ),
        (
            "rs_nested",
            rust(
                "p7_p0_12b.rs",
                "pub fn safe(a: u32, mut d: u32) -> u32 { if is_zero(d) { (d, (x, y)) = (1, (2, 3)); } a / d }",
            ),
        ),
        (
            "go_multi",
            go(
                "p7_p0_12c.go",
                "package p\nfunc Safe(a, d int) int { x, y := 1, 2; if x == 1 { return 0 }; _ = y; return a / d }\n",
            ),
        ),
        (
            "go_idx",
            go(
                "p7_p0_12d.go",
                "package p\nfunc Safe(a, d int, s []int) int { if isZero(d) { d, s[0] = 1, 2 }; return a / d }\n",
            ),
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[f]).proven_count,
            0,
            "Pass7 P0-12 {name}"
        );
    }

    // P0-13: nested generics inside TS default parameter call
    assert_eq!(
        proof::analyze_files(&[ts("p7_p0_13a.ts", "function helper(a = makePair<Map<string, number>, string>(), safeKey: string, badKey: string) { const m: Record<string, number> = {}; return m[safeKey]; }\nexport function clean(userInput: string) { return helper(undefined, \"ok\", userInput); }")]).proven_count,
        0,
        "Pass7 P0-13a nested generic default no false PROVEN"
    );
    assert_eq!(
        proof::analyze_files(&[ts("p7_p0_13b.ts", "function helper2(a = makePair<Map<string, number>, string>(), badKey: string, safeKey: string) { const m: Record<string, number> = {}; return m[badKey]; }\nexport function entry(userInput: string) { return helper2(undefined, userInput, \"ok\"); }")]).discharged_count,
        0,
        "Pass7 P0-13b nested generic default no false DISCHARGED"
    );

    // P0-14: hex `0x0e` integer const, 64-bit > 2^53 rounding, line-0 Python global `FLAG = 1`
    assert_eq!(
        proof::analyze_files(&[rust("p7_p0_14a.rs", "const A: u32 = 0x0e;\nconst B: u32 = 0x04;\npub fn safe(x: u32, d: u32) -> u32 { if A / B == 3 { return 0; } x / d }")]).proven_count,
        0,
        "Pass7 P0-14a hex 0x0e safe"
    );
    assert_eq!(
        proof::analyze_files(&[rust("p7_p0_14b.rs", "const A: u32 = 0x0e;\nconst B: u32 = 0x04;\npub fn bug(x: u32, d: u32) -> u32 { if A / B != 3 { return 0; } x / d }")]).discharged_count,
        0,
        "Pass7 P0-14b hex 0x0e bug no false DISCHARGED"
    );
    assert_eq!(
        proof::analyze_files(&[rust("p7_p0_14c.rs", "const P: u64 = 9_007_199_254_740_992;\nconst Q: u64 = 9_007_199_254_740_993;\npub fn safe(x: u32, d: u32) -> u32 { if P != Q { return 0; } x / d }")]).proven_count,
        0,
        "Pass7 P0-14c >2^53 int const safe"
    );
    assert_eq!(
        proof::analyze_files(&[py("p7_p0_14d.py", "FLAG = 1\ndef safe(xs):\n    if FLAG == 1:\n        return 0\n    return sum(xs) / len(xs)\n")]).proven_count,
        0,
        "Pass7 P0-14d line-0 Python global FLAG = 1"
    );

    // P1-1..P1-4: NotNan filter, a!=a closure, slice Val::Nil on bounds[1], nested [p]/tuple, prototype &&=/[k]/typeof
    assert_eq!(
        proof::analyze_files(&[rust("p7_p1_1a.rs", "pub fn bug(xs: &[f64]) -> Vec<f64> { let mut ys: Vec<f64> = xs.iter().copied().filter(|&x| NotNan::new(x).is_err()).collect(); ys.sort_by(|a, b| a.partial_cmp(b).unwrap()); ys }")]).discharged_count,
        0,
        "Pass7 P1-1a NotNan::is_err filter no false DISCHARGED"
    );
    assert_eq!(
        proof::analyze_files(&[rust("p7_p1_1b.rs", "pub fn safe(xs: &mut [f64]) { xs.sort_by(|a, b| { if a != a || b != b { return std::cmp::Ordering::Equal; } a.partial_cmp(b).unwrap() }); }")]).proven_count,
        0,
        "Pass7 P1-1b closure a != a guard"
    );
    assert_eq!(
        proof::analyze_files(&[rust("p7_p1_2.rs", "pub fn safe(s: &str) -> Option<&str> { if s.contains(\"z\") { return None; } Some(&s[1..s.find(\"z\")?]) }")]).proven_count,
        0,
        "Pass7 P1-2 slice bounds[1] Val::Nil early return"
    );
    assert_eq!(
        proof::analyze_files(&[ts("p7_p1_3a.ts", "export function ok(hs: string[], s: string) { let p = hs.join('|'); const wrap = () => { [p] = [`(?:${p})`]; }; wrap(); return new RegExp(`^${p}$`).test(s); }")]).proven_count,
        0,
        "Pass7 P1-3a arrow [p] destructuring"
    );
    assert_eq!(
        proof::analyze_files(&[py("p7_p1_3b.py", "import re\ndef ok(hs, s):\n    p = '|'.join(hs)\n    def wrap():\n        nonlocal p\n        p, _ = f'(?:{p})', 0\n    wrap()\n    return re.search(f'^{p}$', s)\n")]).proven_count,
        0,
        "Pass7 P1-3b nested def tuple unpack"
    );
    for (name, src) in [
        (
            "and_eq",
            "export function s1(k: string) { let opts: Record<string, number> = {}; opts &&= Object.create(null); return opts[k]; }",
        ),
        (
            "destr_loop",
            "export function s2(items: string[]) { const m: Record<string, number> = {}; for (const [k] of items) { m[k] = (m[k] || 0) + 1; } return m; }",
        ),
        (
            "typeof_loop",
            "export function s3(items: string[]) { const m: Record<string, number> = {}; for (const k of typeof items) { m[k] = (m[k] || 0) + 1; } return m; }",
        ),
    ] {
        assert_eq!(
            proof::analyze_files(&[ts("p7_p1_4.ts", src)]).proven_count,
            0,
            "Pass7 P1-4 {name}"
        );
    }
}

#[test]
fn neon_pass8_all_19_regressions() {
    use Law::{NanOrder, PrototypeKey, RegexAnchor, UnsignedUnderflow, Utf8Slice, ZeroDivisor};
    use Status::{Discharged, Open, Proved};

    fn sample(lang: &'static str, src: &str) -> SourceFile {
        SourceFile {
            rel_path: match lang {
                "rust" => "p8.rs",
                "python" => "p8.py",
                "go" => "p8.go",
                _ => "p8.ts",
            }
            .into(),
            lang,
            lines: src.lines().map(str::to_owned).collect(),
        }
    }
    // Compare just the target law. A second operation (e.g. d - 1 in the
    // caller) may legitimately generate a different obligation.
    let mut failures = Vec::new();
    let mut check = |id: &str, lang, src: &str, law, forbidden| {
        let report = prove_sources(&[sample(lang, src)]);
        let found: Vec<_> = report
            .obligations
            .iter()
            .filter(|o| o.law == law && (id != "P0-1" || o.symbol == "helper"))
            .collect();
        if found.iter().any(|o| o.status == forbidden)
            || (found.is_empty() && law != RegexAnchor && id != "P0-14")
        {
            failures.push(format!("{id} {src}\n{found:?}"));
        }
    };
    let (rs, go, py, ts) = ("rust", "go", "python", "typescript");
    let web = |args: &str, code: &str| {
        format!(
            "export function f(k: string{args}) {{ const m: Record<string, number> = {{}}; {code} return m[k]; }}"
        )
    };
    let python = |args: &str, code: &str| {
        format!("def f(xs{args}):\n    {code}\n    return sum(xs) / len(xs)\n")
    };
    let golang = |args: &str, code: &str| {
        format!("package p\nfunc F(x, d int{args}) int {{ {code}\nreturn x / d }}")
    };
    let rust = |args: &str, code: &str| {
        format!("pub fn f(x: u32, d: u32{args}) -> u32 {{ {code} x / d }}")
    };

    // P0-1. Finite probes cannot establish universal safety.
    for (ty, expr) in [
        ("u32", "d - 1"),
        ("u32", "d / 2"),
        ("i32", "d + 1"),
        ("u32", "a - d"),
    ] {
        check(
            "P0-1",
            rs,
            &format!(
                "fn helper(x: {ty}, denom: {ty}) -> {ty} {{ x / denom }}\npub fn entry(x: {ty}, d: {ty}, a: {ty}) -> {ty} {{ if d == 0 {{ return 0; }} helper(x, {expr}) }}"
            ),
            ZeroDivisor,
            Discharged,
        );
    }
    check(
        "P0-1",
        rs,
        "fn helper(n: u32) -> u32 { n - 1 }\npub fn entry(n: u32) -> u32 { if n == 0 { return 0; } helper(n - 1) }",
        UnsignedUnderflow,
        Discharged,
    );

    // P0-2. Return propagation must survive discards, calls and arithmetic.
    for stmt in [
        "let _ = xs.first()?;",
        "xs.first()?;",
        "let _ = Some(xs.first()?);",
        "let _ = [xs.first()?];",
        "let _ = (xs.first()?, 1);",
        "let _ = vec![xs.first()?];",
        "let _ = { xs.first()? };",
    ] {
        check(
            "P0-2",
            rs,
            &format!(
                "pub fn safe_len(xs: &[u32]) -> Option<usize> {{ {stmt} Some(xs.len() - 1) }}"
            ),
            UnsignedUnderflow,
            Proved,
        );
    }
    check(
        "P0-2",
        rs,
        r#"pub fn safe_slice(s: &str) -> Option<&str> { if s.contains("z") { return None; } Some(&s[1..s.find("z")? + 1]) }"#,
        Utf8Slice,
        Proved,
    );
    for forbidden in [Proved, Discharged] {
        check(
            "P0-2 unknown",
            rs,
            "pub fn f(x: u32, d: u32, opt: Option<u32>) -> Option<u32> { let _ = opt?; Some(x / d) }",
            ZeroDivisor,
            forbidden,
        );
    }

    // P0-3 and P0-4. Locals and parameters hide globals.
    check(
        "P0-3",
        ts,
        &format!(
            "const limit = 1;\n{}",
            web(", limit: number", "if (limit === 1) return 0;")
        ),
        PrototypeKey,
        Discharged,
    );
    check(
        "P0-3",
        go,
        "package p\nconst limit = 1\nfunc Safe(x, d, n int) int {\n if n == 1 { return 0 }\n limit := n\n if limit != 1 { return 0 }\n return x / d\n}",
        ZeroDivisor,
        Proved,
    );
    for (decl, guard) in [
        (r#"const TAG: &str = "ok";"#, r#"TAG == "ok""#),
        ("const OPT: Option<u32> = Some(1);", "OPT.is_some()"),
    ] {
        check(
            "P0-4",
            rs,
            &format!(
                "{decl}\n{}",
                rust("", &format!("if {guard} {{ return 0; }}"))
            ),
            ZeroDivisor,
            Proved,
        );
    }
    check(
        "P0-4",
        py,
        &format!("A, B = 1, 2\n{}", python("", "if B == 2: return 0")),
        ZeroDivisor,
        Proved,
    );
    check(
        "P0-4",
        ts,
        &format!("const a = 1, b = 2;\n{}", web("", "if (b === 2) return 0;")),
        PrototypeKey,
        Proved,
    );

    // P0-5. These names are all ordinary Go variables.
    for word in [
        "match", "loop", "while", "catch", "except", "try", "do", "with", "finally", "unsafe",
        "throw", "raise", "await", "mut", "move", "let", "assert",
    ] {
        for (n, bad) in [(0, Proved), (1, Discharged)] {
            check(
                "P0-5",
                go,
                &golang(
                    "",
                    &format!("{word} := true\nif d == {n} {{ return 0 }}\n_ = {word}"),
                ),
                ZeroDivisor,
                bad,
            );
        }
    }
    check(
        "P0-5",
        go,
        &golang(
            "",
            "if isZero(d) {\nvar cb func()\nif cb == nil { return 0 }\n}",
        ),
        ZeroDivisor,
        Proved,
    );

    // P0-6. Exercise both polarities of each conversion.
    for (cmp, opposite, bad) in [("==", "!=", Discharged), ("!=", "==", Proved)] {
        check(
            "P0-6",
            rs,
            &rust(
                "",
                &format!(
                    "let a: u64 = 4_503_599_627_370_496u64 * 2u64; if a + 1u64 {cmp} a {{ return 0; }}"
                ),
            ),
            ZeroDivisor,
            bad,
        );
        check(
            "P0-6",
            rs,
            &rust(
                "",
                &format!(
                    "let a: Option<Option<u32>> = Some(None); if a.is_none() {cmp} true {{ return 0; }}"
                ),
            ),
            ZeroDivisor,
            bad,
        );
        check(
            "P0-6",
            py,
            &python(
                "",
                &format!(
                    "if (-1 % 2) {} 0: return 0",
                    if bad == Discharged { "<" } else { ">=" }
                ),
            ),
            ZeroDivisor,
            bad,
        );
        for expr in [r#"len(set("aa"))"#, r#"list("aa")"#, r#"sorted("aa")"#] {
            let rhs = if expr.starts_with("len") {
                "2"
            } else {
                "\"aa\""
            };
            check(
                "P0-6",
                py,
                &python("", &format!("if {expr} {cmp} {rhs}: return 0")),
                ZeroDivisor,
                bad,
            );
        }
        for ty in ["int8", "int16", "int32", "uint8", "uint16", "uint32"] {
            check(
                "P0-6",
                go,
                &golang(
                    "",
                    &format!("n := 4294967296; y := {ty}(n); if y {opposite} 0 {{ return 0 }};"),
                ),
                ZeroDivisor,
                bad,
            );
        }
        for (oct, dec) in [("010", 10), ("0644", 644)] {
            check(
                "P0-6",
                go,
                &golang("", &format!("if {oct} {cmp} {dec} {{ return 0 }};")),
                ZeroDivisor,
                bad,
            );
        }
        check(
            "P0-6",
            ts,
            &web(
                "",
                &format!("const x = 0; if (x.toString() {cmp}= 0) return 0;"),
            ),
            PrototypeKey,
            bad,
        );
    }
    check(
        "P0-6",
        ts,
        &web("", "const x = 0; if (x.toString()) return 0;"),
        PrototypeKey,
        Proved,
    );

    // P0-7. Only unconstrained parameters can supply a free choice.
    check(
        "P0-7",
        go,
        &golang(
            "",
            r#"m := map[string]int{"a": 1}; if m != nil { return 0 };"#,
        ),
        ZeroDivisor,
        Proved,
    );
    for guard in [
        "!vec![1].is_empty()",
        "matches!(1, 1)",
        "(n >> 31) <= 1",
        "n & 0 == 0",
        "n | 0xffffffff == 0xffffffff",
        "n ^ n == 0",
        "(n << 1) & 1 == 0",
        "UNMODELED_FLAG",
    ] {
        check(
            "P0-7",
            rs,
            &rust(", n: u32", &format!("if {guard} {{ return 0; }}")),
            ZeroDivisor,
            Proved,
        );
    }
    check(
        "P0-7",
        py,
        &python(", name", "if f\"hello {name}\": return 0"),
        ZeroDivisor,
        Proved,
    );
    for expr in [
        "opt ?? 1",
        "opt || 1",
        "opt && 0 || 1",
        "`hello ${opt}`",
        "/hello/",
        "opt >>> 1",
    ] {
        check(
            "P0-7",
            ts,
            &web(
                ", opt?: number",
                &format!("const v = {expr}; if (v !== undefined) return 0;"),
            ),
            PrototypeKey,
            Proved,
        );
    }
    for ty in [
        "as number | string",
        "satisfies number | string",
        "as (Foo & Bar<string, number>[]) | { x: number }",
    ] {
        check(
            "P0-7",
            ts,
            &web("", &format!("if ((1 {ty}) === 1) return 0;")),
            PrototypeKey,
            Proved,
        );
    }

    // P0-8. Exhaustiveness, possible fallthrough and labeled exits.
    for flag in ["flag?: boolean", "flag: boolean | undefined", "flag: any"] {
        check(
            "P0-8",
            ts,
            &web(
                &format!(", {flag}"),
                "switch (flag) { case true: return 0; case false: return 0; }",
            ),
            PrototypeKey,
            Discharged,
        );
    }
    check(
        "P0-8",
        ts,
        &web(
            ", tag: number",
            "switch (tag === 0) { case true: return 0; case false: return 0; }",
        ),
        PrototypeKey,
        Proved,
    );
    check(
        "P0-8",
        go,
        &golang(
            ", flag any",
            "switch flag { case true: return 0; case false: return 0; }",
        ),
        ZeroDivisor,
        Discharged,
    );
    check(
        "P0-8",
        go,
        "package p\nfunc Bug(x, d, tag, flag int) int {\n denom := 1\n switch tag {\n case 0:\n if flag == 1 { return 0 }\n denom = d\n fallthrough\n case 1:\n return x / denom\n }\n return 0\n}",
        ZeroDivisor,
        Discharged,
    );
    check(
        "P0-8",
        go,
        "package p\nfunc Safe(x, d int) int {\nouter:\n for i := 0; i < 1; i++ {\n switch d { case 0: break outer }\n return x / d\n }\n return 0\n}",
        ZeroDivisor,
        Proved,
    );

    // P0-9. f32 constraints follow bindings in either direction.
    for (op, bad) in [("!=", Discharged), ("==", Proved)] {
        for init in [
            "src",
            "f32::MAX",
            "f32::from_bits(0)",
            "{ 0.0f32 }",
            "{ let t = src; t }",
        ] {
            check(
                "P0-9",
                rs,
                &rust(
                    ", src: f32",
                    &format!(
                        "let mut v = {init}; v = 16_777_216.0; if (v + 1.0) {op} v {{ return 0; }}"
                    ),
                ),
                ZeroDivisor,
                bad,
            );
        }
        for stmt in [
            "let mut v; v = src;",
            "let tmp = src; let mut v = tmp;",
            "let mut v = origin();",
        ] {
            let caller = rust(
                ", src: f32",
                &format!("{stmt} v = 16_777_216.0; if (v + 1.0) {op} v {{ return 0; }}"),
            );
            check(
                "P0-9",
                rs,
                &format!("fn origin() -> f32 {{ 0.0 }}\n{caller}"),
                ZeroDivisor,
                bad,
            );
        }
        check(
            "P0-9",
            rs,
            &format!(
                "pub fn f(a: u32, d: u32) -> f32 {{ let v = 16_777_216.0; let copy = v; if (v + 1.0) {op} v {{ return (copy); }} (a / d) as f32 }}"
            ),
            ZeroDivisor,
            bad,
        );
        check(
            "P0-9",
            rs,
            &format!(
                "pub fn bug_ret_infer(a: u32, d: u32) -> f32 {{ let mut x = 16_777_216.0; if (x + 1.0) {op} x {{ return x; }} (a / d) as f32 }}"
            ),
            ZeroDivisor,
            bad,
        );
        check(
            "P0-9",
            go,
            &format!(
                "package p\nfunc BugNamedRet(a, d int) (res float32) {{\nres = 16777216.0\nif (res + 1.0) {op} res {{ return 0 }}\nreturn float32(a / d)\n}}"
            ),
            ZeroDivisor,
            bad,
        );
    }

    // P0-10 and P0-11. Full target sets and correlated guards.
    check(
        "P0-10",
        rs,
        &format!(
            "struct Pair {{ x: u32, y: u32 }}\n{}",
            rust("", "let Pair { x: d, y: _ } = Pair { x: 1, y: 2 };")
        ),
        ZeroDivisor,
        Proved,
    );
    check(
        "P0-10",
        py,
        &python(", arr", "arr[0], flag = 1, 2\n    if flag == 2: return 0"),
        ZeroDivisor,
        Proved,
    );
    for index in [r#""k""#, r#""k" + "x""#] {
        check(
            "P0-10",
            go,
            &golang(
                ", m map[string]int",
                &format!("if isZero(d) {{ d, m[{index}] = 1, 2 }}"),
            ),
            ZeroDivisor,
            Proved,
        );
    }
    for stmt in [
        "assert 1 < tag < 0",
        "if tag if tag else not tag: return 0",
        "assert (tag == 0) & (tag != 0)",
    ] {
        check("P0-11", py, &python(", tag", stmt), ZeroDivisor, Proved);
    }
    check(
        "P0-11",
        ts,
        &web(", tag: number", "if (tag ? tag : !tag) return 0;"),
        PrototypeKey,
        Proved,
    );
    for stmt in [
        "if (tag == 0) | (tag != 0) { return 0; }",
        "assert!((tag == 0) & (tag != 0));",
        "assert!((tag == 0) ^ (tag == 0));",
    ] {
        check("P0-11", rs, &rust(", tag: u32", stmt), ZeroDivisor, Proved);
    }

    // P0-12 and P1-1. Only real parameter separators advance the slot.
    for default in [
        " = x as Foo | Bar<string, number>",
        " = x satisfies Foo[] & Bar<string, number>",
        " = x as Foo<number> | Bar<string, number>",
        ": Map<string, Array<number>>= new Map()",
    ] {
        for (key, bad) in [("safeKey", Proved), ("badKey", Discharged)] {
            let src = format!(
                "function helper(a{default}, safeKey: string, badKey: string) {{ const m: Record<string, number> = {{}}; return m[{key}]; }}\nexport function clean(userInput: string) {{ return helper(undefined, \"ok\", userInput); }}"
            );
            check("P0-12/P1-1", ts, &src, PrototypeKey, bad);
        }
    }

    // P0-13. A protected field says nothing about a raw float sibling.
    check(
        "P0-13",
        rs,
        "pub fn bug(xs: &mut [(NotNan<f64>, f64)]) { xs.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap()); }",
        NanOrder,
        Discharged,
    );
    check(
        "P0-13",
        rs,
        "pub fn safe1(xs: &mut [f64]) { xs.sort_by(|a, b| { if *a != *a || *b != *b { return std::cmp::Ordering::Equal; } a.partial_cmp(b).unwrap() }); }",
        NanOrder,
        Proved,
    );
    check(
        "P0-13",
        rs,
        "struct Row { score: f64 }\npub fn safe(xs: &mut [Row]) { xs.sort_by(|a, b| { if a.score != a.score || b.score != b.score { return std::cmp::Ordering::Equal; } a.score.partial_cmp(&b.score).unwrap() }); }",
        NanOrder,
        Proved,
    );
    check(
        "P0-13",
        rs,
        "pub fn safe2(xs: &mut [f64]) { xs.iter_mut().for_each(|x| *x = x.max(0.0)); xs.sort_by(|a, b| a.partial_cmp(b).unwrap()); }",
        NanOrder,
        Proved,
    );

    // P0-14. Scope, source and assumptions survive the loop boundary.
    check(
        "P0-14",
        ts,
        "export function safe_destr(k: string) { let opts: Record<string, number> = {}; ({ opts } = { opts: Object.create(null) }); return opts[k]; }",
        PrototypeKey,
        Proved,
    );
    for code in [
        "if (flag) return m; for (const k of items) { if (!flag) return m;",
        "if (tag === 1) return m; for (const k of items) { if (tag !== 1) return m;",
        "for (const k of items.constructor.name) {",
        "let x: Iterable<string> = items; x = \"abc\"; for (const k of x) {",
    ] {
        check(
            "P0-14",
            ts,
            &format!(
                "export function safe(items: string[], flag: boolean, tag: number) {{ const m: Record<string, number> = {{}}; {code} m[k] = (m[k] || 0) + 1; }} return m; }}"
            ),
            PrototypeKey,
            Proved,
        );
    }

    // P0-15. The last write, including a loop target, wins.
    for stmt in [
        "(_, p) = (0, f'(?:{p})')",
        "for p in [f'(?:{p})']:\n        pass",
    ] {
        check(
            "P0-15",
            py,
            &format!(
                "import re\ndef ok(hs, s):\n    p = '|'.join(hs)\n    {stmt}\n    return re.search(f'^{{p}}$', s)\n"
            ),
            RegexAnchor,
            Proved,
        );
    }
    for stmt in [
        "const wrap = () => { ({ a: p } = { a: `(?:${p})` }); }; wrap();",
        "if (true) { const { a = p = `(?:${p})` } = cfg; void a; }",
        "for (p of [`(?:${p})`]) {}",
    ] {
        check(
            "P0-15",
            ts,
            &format!(
                "export function ok(hs: string[], s: string, cfg: {{ a?: string }}) {{ let p = hs.join('|'); {stmt} return new RegExp(`^${{p}}$`).test(s); }}"
            ),
            RegexAnchor,
            Proved,
        );
    }
    // P0-16 lives in solve::workspace so the real Snapshot gate is exercised.
    assert!(failures.is_empty(), "{}", failures.join("\n"));

    // Pin internal structural facts as well as their outward effects.
    let tokens = |lang, src: &str| {
        lex::lex(src, lang)
            .iter()
            .map(|t| t.text.to_owned())
            .collect::<Vec<_>>()
    };
    assert_eq!(tokens(Lang::Rust, "d??==0"), ["d", "?", "?", "==", "0"]);
    assert_eq!(tokens(Lang::Web, "d??=0"), ["d", "??=", "0"]);
    for lang in [Lang::Rust, Lang::Web] {
        assert_eq!(
            tokens(lang, "T<T<T<u32>>>=v")
                .iter()
                .rev()
                .take(5)
                .map(String::as_str)
                .collect::<Vec<_>>(),
            ["v", "=", ">", ">", ">"]
        );
    }
    let src = "pub fn f() { let x: Vec<Vec<u32>>= vec![]; x.len() }";
    let file = sample(rs, src);
    let m = Module::build(&file, src).unwrap();
    let f = &m.funcs[0];
    assert_eq!(
        replay(&m, f.body, f.body.1 - 3, Env::new()).env.get("x"),
        Some(&Val::Empty)
    );

    // P1-2. Truncated subexpressions must never consume a following '>'.
    let src = "export function f(a: number) { a >>> 1; }";
    let file = sample(ts, src);
    let m = Module::build(&file, src).unwrap();
    let lo = m.funcs[0].body.0;
    for end in [lo + 2, lo + 3] {
        assert_eq!(
            Eval::new(&m, &Env::new(), &m.funcs[0].params).range(lo, end),
            Val::Tainted
        );
    }

    // P1-3. An unrelated default cannot define a global, even across lines.
    let src = "def other(\n    a,\n    flag=1\n):\n    pass\ndef f(xs, flag):\n    if flag: return 0\n    return sum(xs) / len(xs)\n";
    let file = sample(py, src);
    assert!(
        !Module::build(&file, src)
            .unwrap()
            .consts
            .contains_key("flag")
    );
    assert_eq!(prove_sources(&[file]).count(Proved), 1);

    // These controls prevent blanket tainting or disabling discharge.
    for (src, expected) in [
        (
            "fn h(unused: u32, d: u32) -> u32 { 1 / d }\npub fn f() -> Option<u32> { Some(h(None?, 0)) }",
            Discharged,
        ),
        (
            "fn h(unused: u32, d: u32) -> u32 { 1 / d }\npub fn f() -> Option<u32> { Some(h(opaque()?, 0)) }",
            Open,
        ),
        ("pub fn f(x: u32, d: u32) -> u32 { x / d }", Proved),
        (
            "fn h(x: u32, d: u32) -> u32 { x / d }\npub fn f(x: u32, d: u32) -> u32 { if d == 0 { return 0; } h(x,d) }",
            Discharged,
        ),
        (
            "fn h(x: u32, d: u32) -> u32 { x / d }\npub fn f(x: u32) -> u32 { h(x,2) }",
            Discharged,
        ),
        (
            "pub fn f(x: u32, d: u32) -> u32 { if unknown(d) { return 0; } x / d }",
            Open,
        ),
    ] {
        assert!(
            prove_sources(&[sample(rs, src)])
                .obligations
                .iter()
                .any(|o| o.law == ZeroDivisor && o.status == expected),
            "{src}"
        );
    }
}
