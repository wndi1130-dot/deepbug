//! Counterexamples of the Pass-9 audit, grouped by finding. Every row is one program, one law and
//! the verdict the engine may give. Collect all misses before failing, so one run shows them all.
#![cfg(test)]
use super::*;
use Law::{
    FiniteResult, KeyInjectivity, MutableDefault, NanOrder, PathPrefix, PrototypeKey, RegexAnchor,
    SiblingSafeguard, UnsignedUnderflow, Utf8Slice, ZeroDivisor,
};
use Want::{Discharged, NotDischarged, NotProved, Open, Proved};

pub(super) const RS: &str = "rust";
pub(super) const PY: &str = "python";
pub(super) const TS: &str = "typescript";
pub(super) const GO: &str = "go";

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Want {
    Proved,
    Open,
    Discharged,
    NotProved,
    NotDischarged,
}

impl Want {
    fn accepts(self, found: Option<Status>) -> bool {
        match self {
            Proved => found == Some(Status::Proved),
            Open => found == Some(Status::Open),
            Discharged => found == Some(Status::Discharged),
            NotProved => found != Some(Status::Proved),
            NotDischarged => found.is_some_and(|s| s != Status::Discharged),
        }
    }
}

pub(super) fn file(path: &str, lang: &'static str, src: &str) -> SourceFile {
    SourceFile {
        rel_path: path.into(),
        lang,
        lines: src.lines().map(str::to_owned).collect(),
    }
}

/// The strongest verdict of `law` anywhere in the program.
fn verdict(lang: &'static str, src: &str, law: Law) -> Option<Status> {
    prove_sources(&[file("m", lang, src)])
        .obligations
        .iter()
        .filter(|o| o.law == law)
        .map(|o| o.status)
        .max()
}

pub(super) fn check(lang: &'static str, law: Law, rows: &[(&str, Want)]) {
    let misses: Vec<String> = rows
        .iter()
        .filter_map(|&(src, want)| {
            let found = verdict(lang, src, law);
            (!want.accepts(found)).then(|| format!("want {want:?}, found {found:?}: {src}"))
        })
        .collect();
    assert!(misses.is_empty(), "{law:?}\n{}", misses.join("\n"));
}

/// `x / d` with `d: u32` after `code`.
fn divide(rows: &[(&str, Want)]) {
    let rows: Vec<(String, Want)> = rows
        .iter()
        .map(|(code, want)| {
            let head = "pub fn f(x: u32, mut d: u32, n: u32, opt: Option<u32>) -> Option<u32>";
            (format!("{head} {{ {code} Some(x / d) }}"), *want)
        })
        .collect();
    let rows: Vec<(&str, Want)> = rows.iter().map(|(s, w)| (s.as_str(), *w)).collect();
    check(RS, ZeroDivisor, &rows);
}

/// `return m[k]` for an object literal `m` after `code`.
pub(super) fn lookup(rows: &[(&str, Want)]) {
    let rows: Vec<(String, Want)> = rows
        .iter()
        .map(|(code, want)| {
            let head = "export function f(k: string, a: boolean, other: any)";
            let map = "let m: Record<string, number> = {};";
            (format!("{head} {{ {map} {code}\nreturn m[k]; }}"), *want)
        })
        .collect();
    let rows: Vec<(&str, Want)> = rows.iter().map(|(s, w)| (s.as_str(), *w)).collect();
    check(TS, PrototypeKey, &rows);
}

/// `return sum(xs) / len(xs)` after the indented lines of `code`.
fn mean(rows: &[(&str, Want)]) {
    let rows: Vec<(String, Want)> = rows
        .iter()
        .map(|(code, want)| {
            let body = code.replace('\n', "\n    ");
            let tail = "return sum(xs) / len(xs)";
            (format!("def f(xs, ys):\n    {body}\n    {tail}\n"), *want)
        })
        .collect();
    let rows: Vec<(&str, Want)> = rows.iter().map(|(s, w)| (s.as_str(), *w)).collect();
    check(PY, ZeroDivisor, &rows);
}

// ---- P0-1: a finite probe never discharges -------------------------------------------------------

#[test]
fn p0_1_division_discharges_only_by_structure() {
    check(
        RS,
        ZeroDivisor,
        &[
            ("pub fn f(x: u32, n: u32) -> u32 { x / (n - 1) }", Open),
            (
                "pub fn f(x: u32, d: u32) -> u32 { if d == 0 { return 0; } x / (d / 2) }",
                Open,
            ),
            (
                "pub fn f(x: u32, d: u32) -> u32 { x / (d % 7) }",
                NotDischarged,
            ),
            (
                "pub fn f(x: u32, d: u32) -> u32 { if d == 0 { return 0; } x / (d % 7) }",
                Open,
            ),
            (
                "pub fn f(x: u32, d: u32) -> u32 { x / d.max(1) }",
                NotProved,
            ),
            ("pub fn f(x: u32, d: u32) -> u32 { x / (d | 1) }", NotProved),
            (
                "pub fn f(x: u32, d: u32) -> u32 { if d != 0 { x / d } else { 0 } }",
                Discharged,
            ),
            (
                "pub fn f(x: u32, d: u32) -> u32 { if d > 0 { x / d } else { 0 } }",
                Discharged,
            ),
            (
                "pub fn f(x: u32, d: u32) -> u32 { if d == 0 { return 0; } x / d }",
                Discharged,
            ),
        ],
    );
    divide(&[
        ("if d == 0 { return None; } d /= 2;", NotDischarged),
        (
            "if d == 0 { return None; } let r = &mut d; *r = 0;",
            NotDischarged,
        ),
        ("if d == 0 { return None; } shrink(&mut d);", NotDischarged),
    ]);
}

#[test]
fn p0_1_subtraction_discharges_only_by_order() {
    check(
        RS,
        UnsignedUnderflow,
        &[
            (
                "pub fn f(n: u32) -> u32 { if n == 0 { return 0; } n - 10 }",
                Open,
            ),
            (
                "fn helper(a: u32, b: u32) -> u32 { a - b }\npub fn f(a: u32, b: u32) -> u32 { if a == 0 { return 0; } helper(a, b) }",
                Open,
            ),
            (
                "fn helper(n: u32) -> u32 { n - 10 }\npub fn f(n: u32) -> u32 { if n == 0 { return 0; } helper(n) }",
                Open,
            ),
            (
                "fn helper(n: u32) -> u32 { n - 10 }\npub fn f(n: u32) -> u32 { if n < 10 { return 0; } helper(n) }",
                NotProved,
            ),
            (
                "pub fn f(a: u32, b: u32) -> u32 { if a < b { return 0; } a - b }",
                Discharged,
            ),
            (
                "pub fn f(a: u32, b: u32) -> u32 { if a > b { a - b } else { 0 } }",
                Discharged,
            ),
            (
                "pub fn f(n: u32) -> u32 { if n >= 10 { n - 10 } else { 0 } }",
                Discharged,
            ),
        ],
    );
}

#[test]
fn p0_1_slices_discharge_only_at_proven_boundaries() {
    check(
        RS,
        Utf8Slice,
        &[
            (
                "pub fn f(s: &str) -> &str { if s.len() < 300 { return \"\"; } &s[..1] }",
                Open,
            ),
            (
                "pub fn f(s: &str, i: usize) -> &str { if i <= s.len() && s.is_char_boundary(i) { &s[..i] } else { \"\" } }",
                Discharged,
            ),
            (
                "pub fn f(s: &str, i: usize) -> &str { if s.is_ascii() && i <= s.len() { &s[..i] } else { \"\" } }",
                Discharged,
            ),
            (
                "pub fn f(s: &str, i: usize) -> &str { if i <= s.len() { &s[..i] } else { \"\" } }",
                NotDischarged,
            ),
        ],
    );
}

#[test]
fn p0_1_prototype_lookups_need_a_complete_guard() {
    lookup(&[
        ("if (k === \"constructor\") return 0;", Open),
        (
            "if (k === \"constructor\" || k === \"__proto__\") return 0;",
            Open,
        ),
        ("if (!Object.hasOwn(m, k)) return 0;", Discharged),
        (
            "if (!Object.prototype.hasOwnProperty.call(m, k)) return 0;",
            Discharged,
        ),
        ("if (k !== \"a\" && k !== \"b\") return 0;", Discharged),
        ("if (!Object.hasOwn(other, k)) return 0;", NotDischarged),
    ]);
    check(
        TS,
        PrototypeKey,
        &[(
            "export function f(k: string) { const m: Record<string, number> = Object.create(null); return m[k]; }",
            NotProved,
        )],
    );
}

#[test]
fn p0_1_float_guards_must_exclude_infinity() {
    check(
        RS,
        FiniteResult,
        &[
            (
                "pub fn f(x: f64) -> f64 { if x.is_nan() { return 0.0; } let y = x * 2.0; assert!(y.is_finite()); y }",
                Open,
            ),
            (
                "pub fn f(x: f64) -> f64 { if !x.is_finite() { return 0.0; } let y = x * 2.0; assert!(y.is_finite()); y }",
                NotDischarged,
            ),
            (
                "pub fn f(x: f64) -> f64 { if !x.is_finite() { return 0.0; } assert!(x.is_finite()); x }",
                NotProved,
            ),
        ],
    );
    check(
        RS,
        NanOrder,
        &[
            (
                "use std::cmp::Ordering;\npub fn f(x: f64) -> Ordering { if x.is_nan() { return Ordering::Equal; } (x - x).partial_cmp(&0.0).unwrap() }",
                Open,
            ),
            (
                "use std::cmp::Ordering;\npub fn f(x: f64) -> Ordering { if x.is_nan() { return Ordering::Equal; } x.partial_cmp(&0.0).unwrap() }",
                Discharged,
            ),
            (
                "use std::cmp::Ordering;\npub fn f(x: f64) -> Ordering { x.partial_cmp(&0.0).unwrap() }",
                Proved,
            ),
        ],
    );
}

// ---- P0-2: the lexer does not lose code inside literals ------------------------------------------

#[test]
fn p0_2_literals_cannot_swallow_or_invent_a_guard() {
    lookup(&[
        // The template ends where it ends, so the guard below is code and covers one name only.
        (
            "const t = `${\"`\"}`; if (!Object.hasOwn(m, k)) return 0; // } `",
            Discharged,
        ),
        // Here the guard is text.
        (
            "const t = `${\"}\"} if (!Object.hasOwn(m, k)) return 0; `;",
            Proved,
        ),
    ]);
    mean(&[
        (
            "\"\"\"\\\"\"\"\"\"\"\nif not xs: return 0\n# \"\"\"",
            Discharged,
        ),
        ("\"\"\"\\\"\"\"\nif not xs: return 0\n\"\"\"", Proved),
    ]);
}

// ---- P0-3: a free value decides no branch --------------------------------------------------------

#[test]
fn p0_3_free_conditions_leave_the_path_open() {
    // No value of the other inputs reaches the division. Treating the conditions as free would.
    divide(&[
        ("if n < 5 { return None; } if n >= 5 { return None; }", Open),
        ("if n <= 5 { return None; } if n > 5 { return None; }", Open),
        (
            "if n == 5 { return None; } if n != 5 { return None; }",
            Open,
        ),
        (
            "if n > 1 && n < 5 { return None; } if n <= 1 || n >= 5 { return None; }",
            Open,
        ),
        ("if opaque(n) { return None; }", Open),
        ("if opaque(n) || n > 3 { return None; }", Open),
        ("if opt == Some(1) { return None; }", Open),
        // The type alone decides these.
        ("if n < 0 { return None; }", Proved),
        ("if !(n >= 0) { return None; }", Proved),
        ("if d > 5 { return None; }", Proved),
    ]);
    mean(&[
        ("if bool(ys): return 0\nif not ys: return 0", Open),
        ("if ys: return 0\nif not bool(ys): return 0", Open),
        ("if ys == 1: return 0\nif ys != 1: return 0", Open),
    ]);
    lookup(&[
        ("if (Boolean(other)) return 0; if (!other) return 0;", Open),
        ("if (other) return 0; if (!Boolean(other)) return 0;", Open),
        (
            "if (a && other) return 0; if (!a || !other) return 0;",
            Open,
        ),
    ]);
}

#[test]
fn p0_3_a_proof_names_every_input_that_decides_the_path() {
    for (condition, value) in [
        ("n < 5", "n=5"),
        ("n == 1", "n=0"),
        ("n != 7", "n=7"),
        ("n < 1 || n > 1", "n=1"),
    ] {
        let src = format!(
            "pub fn f(x: u32, d: u32, n: u32) -> u32 {{ if {condition} {{ return 0; }} x / d }}"
        );
        let report = prove_sources(&[file("m", RS, &src)]);
        let proof = report
            .obligations
            .iter()
            .find(|o| o.law == ZeroDivisor && o.status == Status::Proved);
        assert!(
            proof.is_some_and(|o| o.reason.contains(value)),
            "{condition}: {report:?}"
        );
        // The replay alone does not accept a free condition.
        let files = [file("m", RS, &src)];
        let texts = [src];
        let program = Program::build(&files, &texts);
        let m = &program.modules[0];
        let f = &m.funcs[0];
        let site = (f.body.0..f.body.1).find(|&i| m.text(i) == "/").unwrap();
        for n in [Val::Free, Val::Tainted] {
            let env = Env::from([("d", Val::Num(0.0, Num::Uint)), ("n", n)]);
            assert_eq!(
                replay(m, f.body, site, env).reach,
                Reach::Unknown,
                "{condition}"
            );
        }
    }
}

#[test]
fn p0_3_let_else_keeps_its_exit() {
    divide(&[
        (
            "let Some(_) = opt else { return None; }; let None = opt else { return None; };",
            Open,
        ),
        ("let Some(_) = opt else { return None; };", Open),
        (
            "let Some(_) = (if n > 3 { Some(1) } else { None }) else { return None; }; if n > 3 { return None; }",
            NotProved,
        ),
        (
            "let Some(_) = if d == 0 { None } else { Some(1) } else { return None; };",
            NotProved,
        ),
    ]);
}

// ---- P0-4: control flow --------------------------------------------------------------------------

#[test]
fn p0_4_expressions_can_diverge() {
    divide(&[
        ("let _ = if d == 0 { return None } else { 1 };", NotProved),
        ("let _ = match d { 0 => return None, _ => 1 };", NotProved),
        ("opaque(if d == 0 { return None } else { 1 });", NotProved),
        ("let _ = if d == 0 { todo!() } else { 1 };", NotProved),
        (
            "let _ = if d == 0 { unimplemented!() } else { 1 };",
            NotProved,
        ),
        (
            "let _ = if d == 0 { unreachable!() } else { 1 };",
            NotProved,
        ),
        (
            "let _ = opaque(if d == 0 { panic!(\"d\") } else { 1 });",
            NotProved,
        ),
        (
            "let _ = match opaque(d) { true => return None, _ => 1 };",
            NotProved,
        ),
    ]);
}

#[test]
fn p0_4_a_break_leaves_its_block_and_not_the_function() {
    lookup(&[
        (
            "do { if (k === \"constructor\") break; } while (false);",
            NotDischarged,
        ),
        (
            "lbl: { if (k === \"constructor\") break lbl; }",
            NotDischarged,
        ),
        (
            "lbl: { if (!Object.hasOwn(m, k)) break lbl; }",
            NotDischarged,
        ),
        (
            "sw: switch (k) { case \"constructor\": break sw; }",
            NotDischarged,
        ),
        ("switch (k) { case \"constructor\": break; }", NotDischarged),
        (
            "for (;;) { if (!Object.hasOwn(m, k)) break; }",
            NotDischarged,
        ),
    ]);
    divide(&[
        ("'blk: { if d == 0 { break 'blk; } }", NotDischarged),
        ("loop { if d == 0 { break; } }", NotDischarged),
    ]);
}

#[test]
fn p0_4_try_and_finally_keep_both_outcomes() {
    lookup(&[
        (
            "try { g(); m = Object.create(null); } catch { }",
            NotDischarged,
        ),
        (
            "try { g(); if (!Object.hasOwn(m, k)) return 0; } catch { }",
            NotDischarged,
        ),
        ("try { g(); } catch { return 0; }", NotProved),
        (
            "try { g(); } finally { m = Object.create(null); }",
            NotProved,
        ),
    ]);
    mean(&[
        (
            "try:\n    g()\n    if not xs: return 0\nexcept ValueError:\n    pass",
            NotDischarged,
        ),
        (
            "try:\n    check(ys)\nexcept ValueError:\n    return 0",
            NotProved,
        ),
        ("try:\n    g()\nexcept ValueError:\n    xs = [1]", NotProved),
        ("try:\n    g()\nfinally:\n    xs = [1]", NotProved),
    ]);
}

#[test]
fn p0_4_python_loop_else_with_and_comprehension_clauses() {
    mean(&[
        ("for x in xs:\n    pass\nelse:\n    return 0", NotProved),
        (
            "for x in ys:\n    if x: break\nelse:\n    return 0",
            NotDischarged,
        ),
        ("with make() as xs:\n    pass", NotProved),
        ("with make() as (a, xs):\n    pass", NotProved),
    ]);
    check(
        PY,
        ZeroDivisor,
        &[
            (
                "def f(xs, ys):\n    return [sum(xs) / len(xs) for y in ys if y if len(xs)]\n",
                NotProved,
            ),
            (
                "def f(xs, ys):\n    return [sum(xs) / len(xs) for y in ys if len(xs) if y]\n",
                NotProved,
            ),
        ],
    );
}

#[test]
fn p0_4_else_belongs_to_the_nearest_if() {
    lookup(&[
        // With `a` false neither branch runs.
        (
            "if (a) if (k === \"constructor\") return 0; else return 1;",
            NotDischarged,
        ),
        (
            "if (a) { if (k === \"constructor\") return 0; } else return 1;",
            NotProved,
        ),
    ]);
}

#[test]
fn p0_4_inner_scopes_shadow_and_run_their_operands_first() {
    check(
        RS,
        ZeroDivisor,
        &[
            (
                "pub fn f(x: u32, d: u32, o: Option<u32>) -> Option<u32> { if d == 0 { return None; } o.map(|d: u32| x / d) }",
                NotDischarged,
            ),
            (
                "pub fn f(x: u32, d: u32) -> Option<u32> { match opaque()? { _ => Some(x / d) } }",
                NotProved,
            ),
            (
                "pub fn f(x: u32, d: u32) -> Option<u32> { if opaque()? { None } else { Some(x / d) } }",
                NotProved,
            ),
        ],
    );
}

// ---- P0-5: expression semantics ------------------------------------------------------------------

#[test]
fn p0_5_expressions_follow_their_language() {
    mean(&[
        // `0 < len(xs) == False` is `0 < 0 and ..`, which is false, so nothing returns.
        ("if 0 < len(xs) == False: return 0", NotDischarged),
        ("if -2 ** 2 == 4: return 0", Proved),
        ("if 2 ** 3 ** 2 != 512: return 0", Proved),
        ("if {}.get('a', 1): return 0", NotProved),
    ]);
    lookup(&[
        ("if (+k === \"constructor\") return 0;", Open),
        ("if (k.startsWith(\"o\", 1)) return 0;", NotProved),
        ("if (k.includes(\"c\", 1)) return 0;", NotProved),
    ]);
    divide(&[
        (
            "let n: u8 = 250; if n.saturating_add(10) == 260 { return None; }",
            NotDischarged,
        ),
        (
            "let n: u8 = 250; if n.wrapping_add(10) == 4 { return None; }",
            NotProved,
        ),
    ]);
    check(
        GO,
        ZeroDivisor,
        &[(
            "package p\nfunc F(x, d uint) uint { var n uint8 = 255; if n + 1 == 256 { return 0 }; return x / d }",
            NotDischarged,
        )],
    );
}

// ---- P0-6: writes through aliases, closures and calls --------------------------------------------

#[test]
fn p0_6_aliases_and_closures_change_the_value() {
    divide(&[
        ("let r = &mut d; *r = 1;", Open),
        ("fix(&mut d);", Open),
        ("let mut set = || d = 1; set();", Open),
        ("let (d, ..) = pair();", NotProved),
        ("[d, ..] = list();", NotProved),
    ]);
    check(
        GO,
        ZeroDivisor,
        &[
            (
                "package p\nfunc F(x, d int) int { p := &d; *p = 1; return x / d }",
                Open,
            ),
            (
                "package p\nfunc F(x, d int) int { fix(&d); return x / d }",
                Open,
            ),
            (
                "package p\nfunc F(x, d int) int { set := func() { d = 1 }; set(); return x / d }",
                Open,
            ),
        ],
    );
    lookup(&[
        (
            "const fix = () => { m = Object.create(null); }; fix();",
            NotProved,
        ),
        (
            "function fix() { m = Object.create(null); } fix();",
            NotProved,
        ),
        ("({ a, ...m } = other);", NotProved),
        // The code of a template runs too.
        ("const t = `${m = Object.create(null)}`;", NotProved),
    ]);
    mean(&[
        ("def g():\n    nonlocal xs\n    xs = [1]\ng()", NotProved),
        ("*rest, xs = ys", NotProved),
    ]);
}

#[test]
fn p0_6_unknown_calls_may_change_a_container() {
    mean(&[
        ("xs.refill()", Open),
        ("fill(xs)", Open),
        ("zs = xs\nzs.append(1)", NotProved),
        ("s = f\"{fill(xs)}\"", NotProved),
        // These only read.
        ("n = len(xs)", Proved),
        ("t = sorted(xs)", Proved),
    ]);
}

// ---- P0-7: call graph and argument binding -------------------------------------------------------

#[test]
fn p0_7_spread_arguments_hide_every_later_parameter() {
    for (lang, src, name) in [
        (
            PY,
            "def h(a, b=2, c=3):\n    return a\ndef f(v):\n    return h(1, *v)\n",
            "h",
        ),
        (
            PY,
            "def h(a, b=2, c=3):\n    return a\ndef f(v):\n    return h(1, **v)\n",
            "h",
        ),
        (
            TS,
            "function h(a, b = 2, c = 3) { return a; }\nexport function f(v) { return h(1, ...v); }",
            "h",
        ),
        (
            GO,
            "package p\nfunc h(a, b, c int) int { return a }\nfunc F(v []int) int { return h(1, v...) }",
            "h",
        ),
    ] {
        let files = [file("m", lang, src)];
        let texts = [files[0].lines.join("\n")];
        let program = Program::build(&files, &texts);
        let callee = program.modules[0]
            .funcs
            .iter()
            .position(|g| g.name == name)
            .unwrap();
        let callers = program.callers(0, callee).unwrap();
        let args = program.arguments((0, callee), callers.sites[0]);
        assert!(matches!(args[0], Arg::Given(_)), "{src}");
        assert!(matches!(args[1], Arg::Unknown), "{src}");
        assert!(matches!(args[2], Arg::Unknown), "{src}");
    }
}

#[test]
fn p0_7_every_caller_counts() {
    check(
        RS,
        ZeroDivisor,
        &[
            // The explicit receiver runs first.
            (
                "struct S;\nimpl S { fn h(&self, d: u32) -> u32 { 1 / d } }\npub fn f() -> Option<u32> { Some(S::h(None?, 0)) }",
                NotProved,
            ),
            (
                "struct S;\nimpl S { fn h(&self, d: u32) -> u32 { 1 / d } }\npub fn f() -> Option<u32> { Some(S::h(&make()?, 0)) }",
                NotProved,
            ),
            // A recursive call is a caller.
            (
                "fn h(x: u32, d: u32) -> u32 { if x == 0 { return 0; } h(0, 0); x / d }\npub fn f(x: u32) -> u32 { h(x, 2) }",
                NotDischarged,
            ),
            (
                "fn h(x: u32, d: u32) -> u32 { if x == 0 { return 0; } h(x, d - 1); x / d }\npub fn f(x: u32) -> u32 { h(x, 2) }",
                NotDischarged,
            ),
            // A method call names another function.
            (
                "fn compute(d: u32) -> u32 { 1 / d }\npub fn f(ext: Ext) -> u32 { ext.compute(0) }",
                NotProved,
            ),
            // A function that is used as a value can be called from anywhere.
            (
                "fn h(d: u32) -> u32 { 1 / d }\npub fn g() -> u32 { h(2) }\npub fn leak() -> fn(u32) -> u32 { return h; }",
                NotDischarged,
            ),
            (
                "fn h(d: u32) -> u32 { 1 / d }\npub fn g() -> u32 { h(2) }\npub fn leak() -> Vec<fn(u32) -> u32> { vec![h] }",
                NotDischarged,
            ),
            (
                "fn h(d: u32) -> u32 { 1 / d }\npub fn g() -> u32 { h(2) }\npub fn leak(xs: Vec<u32>) -> Vec<u32> { xs.into_iter().map(h).collect() }",
                NotDischarged,
            ),
            (
                "fn h(d: u32) -> u32 { 1 / d }\npub fn g() -> u32 { h(2) }",
                Discharged,
            ),
            // The only caller sets the flag, and the flag does not protect the division.
            (
                "fn h(x: u32, d: u32, log: bool) -> u32 { if log { print(x); } x / d }\npub fn f(x: u32, d: u32) -> u32 { h(x, d, true) }",
                NotDischarged,
            ),
        ],
    );
}

#[test]
fn p0_7_one_file_does_not_show_every_caller() {
    let src = "fn h(d: u32) -> u32 { 1 / d }\npub fn g() -> u32 { h(2) }";
    let files = [file("m.rs", RS, src)];
    let status = |coverage| {
        prove(&files, coverage)
            .obligations
            .iter()
            .filter(|o| o.law == ZeroDivisor)
            .map(|o| o.status)
            .max()
    };
    assert_eq!(status(Coverage::Repository), Some(Status::Discharged));
    assert_eq!(status(Coverage::SingleFile), Some(Status::Open));
}

// ---- P0-8: heuristic laws ------------------------------------------------------------------------

#[test]
fn p0_8_path_prefixes() {
    check(
        PY,
        PathPrefix,
        &[
            (
                "import os\ndef f(root, p):\n    base = os.path.abspath(root).rstrip('/')\n    full = os.path.abspath(os.path.join(base, p))\n    return full.startswith(base)\n",
                NotDischarged,
            ),
            (
                "import os\ndef f(root, p):\n    base = os.path.abspath(os.path.join(root, 'sub/'))\n    full = os.path.abspath(os.path.join(base, p))\n    return full.startswith(base)\n",
                NotDischarged,
            ),
            (
                "import os\ndef f(root, p):\n    relative = os.path.abspath(root)\n    full = os.path.abspath(os.path.join(relative, p))\n    return full.startswith(relative)\n",
                NotDischarged,
            ),
            (
                "import os\ndef f(root, p):\n    base = os.path.abspath(root)\n    full = os.path.abspath(os.path.join(base, p))\n    if not full.startswith(base): return False\n    return len(full) == len(base) or full[len(base)] == os.sep\n",
                NotProved,
            ),
            (
                "import os\ndef f(root, p):\n    base = os.path.abspath(root) + os.sep\n    full = os.path.abspath(os.path.join(base, p))\n    return full.startswith(base)\n",
                NotProved,
            ),
        ],
    );
    for text in [
        "full.to_string_lossy().starts_with(&*base.to_string_lossy())",
        "full.display().to_string().starts_with(&base.display().to_string())",
        "full.into_os_string().into_string().unwrap().starts_with(&base.into_os_string().into_string().unwrap())",
    ] {
        let src = format!(
            "use std::path::Path;\npub fn f(root: &Path, p: &str) -> bool {{ let base = root.canonicalize().unwrap(); let full = base.join(p).canonicalize().unwrap(); {text} }}"
        );
        assert_ne!(
            verdict(RS, &src, PathPrefix),
            Some(Status::Discharged),
            "{src}"
        );
        assert!(verdict(RS, &src, PathPrefix).is_some(), "{src}");
    }
}

#[test]
fn p0_8_nan_elements() {
    let sort = "xs.sort_by(|a, b| a.partial_cmp(b).unwrap());";
    for (head, body, want) in [
        ("xs: &mut Vec<f64>", sort.to_string(), Proved),
        (
            "xs: &mut Vec<f64>",
            format!("if !is_clean(xs) {{ return; }} {sort}"),
            Open,
        ),
        (
            "xs: &mut Vec<f64>",
            format!("if false {{ {sort} }}"),
            NotProved,
        ),
        (
            "xs: &mut Vec<f64>",
            format!("for x in xs.iter_mut() {{ if x.is_nan() {{ *x = 0.0; }} }} {sort}"),
            NotProved,
        ),
        (
            "xs: &mut Vec<f64>",
            format!("xs.retain(|x| x == x); {sort}"),
            NotProved,
        ),
        (
            "xs: &mut Vec<OrderedFloat<f64>>",
            "xs.sort_by(|a, b| a.into_inner().partial_cmp(&b.into_inner()).unwrap());".into(),
            NotDischarged,
        ),
        (
            "xs: &mut Vec<OrderedFloat<f64>>",
            "xs.sort_by(|a, b| (*a).0.partial_cmp(&b.0).unwrap());".into(),
            NotDischarged,
        ),
        (
            "xs: &mut Vec<OrderedFloat<f64>>",
            sort.to_string(),
            NotProved,
        ),
        (
            "ys: &[f64]",
            format!("let mut xs: Vec<f64> = ys.iter().map(|_| 1.0).collect(); {sort}"),
            NotProved,
        ),
        (
            "ys: &[f64]",
            format!("let mut xs: Vec<f64> = ys.iter().map(|y| y.max(0.0)).collect(); {sort}"),
            NotProved,
        ),
        (
            "ys: &[f64]",
            format!("let mut xs: Vec<f64> = ys.iter().map(|y| (y.abs(), 1.0).1).collect(); {sort}"),
            NotProved,
        ),
        (
            "ys: &[f64]",
            format!(
                "let mut xs: Vec<f64> = ys.iter().map(|y| y.clamp(0.0, 1.0)).collect(); {sort}"
            ),
            Proved,
        ),
    ] {
        check(
            RS,
            NanOrder,
            &[(&format!("pub fn f({head}) {{ {body} }}"), want)],
        );
    }
}

#[test]
fn p0_8_mutable_defaults() {
    let program = |body: &str| {
        let body = body.replace('\n', "\n    ");
        format!("def f(x, cond=False, items=[]):\n    {body}\n    return 1\n")
    };
    for (body, want) in [
        ("items.append(x)", Proved),
        (
            "items = items if items is not None else []\nitems.append(x)",
            NotDischarged,
        ),
        ("alias = items\nalias.append(x)", NotDischarged),
        ("return [items]", NotDischarged),
        ("helper(buf=items)", NotDischarged),
        ("if False:\n    items.append(x)", NotProved),
        (
            "if cond:\n    items = []\nelse:\n    items = []\nitems.append(x)",
            NotProved,
        ),
        ("if cond:\n    items = []\nitems.append(x)", Proved),
        ("items = []\nitems.append(x)", Discharged),
        ("return len(items)", Discharged),
    ] {
        check(PY, MutableDefault, &[(&program(body), want)]);
    }
}

#[test]
fn p0_8_prototype_tests_that_the_prototype_passes() {
    lookup(&[
        ("if (typeof m[k] !== \"function\") return 0;", NotDischarged),
        (
            "if (typeof m[k] === \"undefined\") return 0;",
            NotDischarged,
        ),
        ("if (typeof m[k] !== \"number\") return 0;", NotProved),
        ("if (m[k] === undefined) return 0;", NotDischarged),
    ]);
    // `other.opts` is not the local `opts`.
    let src = "export function f(other: any, k: string) { const opts: Record<string, number> = {}; use(opts); return other.opts[k]; }";
    assert_ne!(verdict(TS, src, PrototypeKey), Some(Status::Proved));
}

#[test]
fn p0_8_sibling_arguments() {
    let verdict = |lang: &'static str, files: [&str; 3]| {
        let ext = if lang == RS { "rs" } else { "py" };
        let sources: Vec<SourceFile> = ["a", "b", "c"]
            .iter()
            .zip(files)
            .map(|(name, src)| file(&format!("api/{name}.{ext}"), lang, src))
            .collect();
        prove_sources(&sources)
            .obligations
            .iter()
            .filter(|o| o.law == SiblingSafeguard)
            .map(|o| o.status)
            .max()
    };
    let safe = "pub fn project(q:&str)->String { format!(\"/p?q={}\",urlencoding::encode(q)) }";
    let free = "fn search(q:&str)->String {format!(\"/s?q={q}\")}";
    let method = "struct S;\nimpl S { fn search(&self, q:&str)->String {format!(\"/s?q={q}\")} }";
    for (raw, call, proved) in [
        (free, "pub fn list(b:&str)->String { search(b) }", true),
        (
            free,
            "pub fn list(b:&str)->String { search(encode(b)) }",
            false,
        ),
        (
            method,
            "pub fn list(s:&S,b:&str)->String { S::search(s, encode(b)) }",
            false,
        ),
        (
            method,
            "pub fn list(s:&S,b:&str)->String { s.search(encode(b)) }",
            false,
        ),
    ] {
        let found = verdict(RS, [safe, raw, call]);
        assert_eq!(found == Some(Status::Proved), proved, "{call}: {found:?}");
    }
    // Encoding after the call does not protect the call.
    let late = "pub fn list(b:&str)->String { let mut v = b.to_string(); let r = search(&v); v = encode(&v); use_it(v); r }";
    assert_ne!(verdict(RS, [safe, free, late]), Some(Status::Discharged));

    let safe = "from urllib.parse import quote\ndef project(q):\n    return f\"/p?q={quote(q)}\"\n";
    let raw = "def _search(a, q):\n    return f\"/s?q={q}\"\n";
    for call in [
        "from urllib.parse import quote\ndef listing(b):\n    return _search(q=quote(b), a=1)\n",
        "from urllib.parse import quote\ndef listing(b):\n    return _search(b, q=quote(b))\n",
    ] {
        assert_ne!(
            verdict(PY, [safe, raw, call]),
            Some(Status::Proved),
            "{call}"
        );
    }
}

// ---- P1 ------------------------------------------------------------------------------------------

#[test]
fn p1_1_compound_guards_discharge() {
    check(
        RS,
        ZeroDivisor,
        &[
            (
                "pub fn f(x: u32, d: u32) -> u32 { if d == 0 || d == 1 { return 0; } x / d }",
                Discharged,
            ),
            (
                "pub fn f(x: u32, d: u32) -> u32 { if x > 1 && d != 0 { x / d } else { 0 } }",
                Discharged,
            ),
            (
                "pub fn f(x: u32, d: u32) -> u32 { if d == 0 && x > 1 { return 0; } x / d }",
                NotDischarged,
            ),
        ],
    );
    check(
        RS,
        Utf8Slice,
        &[(
            "pub fn f(s: &str) -> &str { if s.len() >= 2 && s.is_char_boundary(2) { &s[..2] } else { \"\" } }",
            Discharged,
        )],
    );
}

#[test]
fn p1_2_every_earlier_disjunct_guards_the_site() {
    check(
        RS,
        ZeroDivisor,
        &[
            (
                "pub fn f(x: u32, d: u32) -> bool { d == 0 || x > 3 || x / d > 1 }",
                Discharged,
            ),
            (
                "pub fn f(x: u32, d: u32) -> bool { x > 3 || d == 0 || x / d > 1 }",
                Discharged,
            ),
            (
                "pub fn f(x: u32, d: u32) -> bool { d != 0 && x > 3 && x / d > 1 }",
                Discharged,
            ),
        ],
    );
    check(
        PY,
        ZeroDivisor,
        &[(
            "def f(xs, ys):\n    return not xs or not ys or sum(xs) / len(xs) > 1\n",
            NotProved,
        )],
    );
}

#[test]
fn p1_3_only_a_relevant_panics_section_discharges() {
    check(
        RS,
        ZeroDivisor,
        &[
            (
                "/// Ratio.\n///\n/// # Panics\n///\n/// Panics if the log file is missing.\npub fn f(x: u32, d: u32) -> u32 { x / d }",
                NotDischarged,
            ),
            (
                "/// Ratio.\n///\n/// # Panics\n///\n/// Panics if `d` is zero.\npub fn f(x: u32, d: u32) -> u32 { x / d }",
                NotProved,
            ),
        ],
    );
}

#[test]
fn p1_4_and_p1_5_parameters_and_constants_keep_their_meaning() {
    // `self` is an ordinary parameter here, so `k` stays the second argument.
    check(
        TS,
        PrototypeKey,
        &[(
            "export function f(self: string, k: string) { const m: Record<string, number> = {}; return m[k]; }",
            Proved,
        )],
    );
    check(
        RS,
        ZeroDivisor,
        &[(
            "const LOW: u32 = 0;\npub fn f(x: u32, d: u32) -> u32 { if LOW < 0 { return 0; } x / d }",
            Proved,
        )],
    );
    check(
        GO,
        ZeroDivisor,
        &[(
            "package p\nconst (\n\tLow = 0\n\tHigh = 9\n)\nfunc F(x, d int) int { if d == Low { return 0 }; return x / d }",
            NotProved,
        )],
    );
}

#[test]
fn p1_6_control_characters_and_guarded_joins() {
    check(
        RS,
        KeyInjectivity,
        &[
            (
                r#"pub fn key(a: &str, b: &str) -> String { format!("{a}\0{b}") }"#,
                Open,
            ),
            (
                r#"pub fn key(a: &str, b: &str) -> String { format!("{a}\t{b}") }"#,
                Open,
            ),
            (
                r#"pub fn key(a: &str, b: &str) -> String { format!("{a}\n{b}") }"#,
                Open,
            ),
            (
                r#"pub fn key(a: &str, b: &str) -> String { format!("{a}:{b}") }"#,
                Proved,
            ),
        ],
    );
    let join = |guard: &str| {
        format!(
            "export function f(hs: string[], s: string) {{ {guard} const p = hs.join('|'); return new RegExp(`^${{p}}$`).test(s); }}"
        )
    };
    check(
        TS,
        RegexAnchor,
        &[
            (&join(""), Proved),
            (&join("if (hs.length < 2) return false;"), NotDischarged),
            (&join("if (hs.length > 1) return false;"), NotProved),
        ],
    );
}

#[test]
fn p0_4_a_handled_failure_is_not_a_defect() {
    let python = |body: &str| format!("def f(xs):\n{body}");
    let rows: Vec<(String, Want)> = [
        (
            "    try:\n        return sum(xs) / len(xs)\n    except ZeroDivisionError:\n        return 0",
            Open,
        ),
        (
            "    try:\n        return sum(xs) / len(xs)\n    except (TypeError, ArithmeticError) as e:\n        return 0",
            Open,
        ),
        (
            "    try:\n        return sum(xs) / len(xs)\n    except:\n        return 0",
            Open,
        ),
        (
            "    try:\n        return sum(xs) / len(xs)\n    except OWN_ERRORS:\n        return 0",
            Open,
        ),
        (
            "    try:\n        try:\n            return sum(xs) / len(xs)\n        except KeyError:\n            return 1\n    except Exception:\n        return 0",
            Open,
        ),
        (
            "    try:\n        return sum(xs) / len(xs)\n    finally:\n        return 0",
            Open,
        ),
        // None of these handlers sees a division by zero.
        (
            "    try:\n        return sum(xs) / len(xs)\n    except (KeyError, TypeError) as e:\n        return 0",
            Proved,
        ),
        (
            "    try:\n        return sum(xs) / len(xs)\n    finally:\n        print(1)",
            Proved,
        ),
        (
            "    try:\n        load()\n    except Exception:\n        return 0\n    else:\n        return sum(xs) / len(xs)",
            Proved,
        ),
    ]
    .iter()
    .map(|(body, want)| (python(body), *want))
    .collect();
    let rows: Vec<(&str, Want)> = rows.iter().map(|(s, w)| (s.as_str(), *w)).collect();
    check(PY, ZeroDivisor, &rows);
    check(
        PY,
        ZeroDivisor,
        &[
            (
                "def _mean(xs):\n    return sum(xs) / len(xs)\ndef f(xs):\n    try:\n        return _mean([])\n    except ZeroDivisionError:\n        return 0",
                NotProved,
            ),
            (
                "def _mean(xs):\n    return sum(xs) / len(xs)\ndef f(xs):\n    return _mean([])",
                Proved,
            ),
        ],
    );
    check(
        GO,
        ZeroDivisor,
        &[
            (
                "package p\nfunc F(x, d int) (r int) { defer func() { if e := recover(); e != nil { r = 0 } }(); return x / d }",
                Open,
            ),
            (
                "package p\nfunc guard() { recover() }\nfunc F(x, d int) int { defer guard(); return x / d }",
                Open,
            ),
            (
                "package p\nfunc F(x, d int) int { defer util.HandleCrash(); return x / d }",
                Open,
            ),
            (
                "package p\nfunc F(x, d int) int { mu.Lock(); defer mu.Unlock(); return x / d }",
                Proved,
            ),
            (
                "package p\nfunc F(x, d int) int { defer func() { done = true }(); return x / d }",
                Proved,
            ),
        ],
    );
    check(
        RS,
        ZeroDivisor,
        &[
            (
                "pub fn f(x: u32, d: u32) -> u32 { std::panic::catch_unwind(|| x / d).unwrap_or(0) }",
                NotProved,
            ),
            (
                "fn h(d: u32) -> u32 { 1 / d }\npub fn f() -> u32 { std::panic::catch_unwind(|| h(0)).unwrap_or(0) }",
                NotProved,
            ),
        ],
    );
}

#[test]
fn p0_4_a_call_on_the_way_may_not_come_back() {
    let head = "pub fn f(x: u32, d: u32) -> u32";
    let rows: Vec<(String, Want)> = [
        ("if d == 0 { fail(); } x / d", Open),
        ("if d == 0 { report::fatal(); } x / d", Open),
        ("match d { 0 => fail(), _ => {} } x / d", Open),
        ("let fail = || panic!(\"zero\"); if d == 0 { fail(); } x / d", Open),
        ("check(d); x / d", Open),
        ("let e = d; check(e); x / d", Open),
        ("let _ = check(d); x / d", Open),
        ("let y = checked(d); y + x / d", Open),
        ("let y = outer(d); y + x / d", Open),
        ("let y = std::num::NonZeroU32::new(d).unwrap(); y.get() + x / d", Open),
        ("external::check(d); x / d", Open),
        ("if d == 0 { println!(\"zero\"); } x / d", Proved),
        ("if d == 0 { log::warn(\"zero\"); } x / d", Proved),
        ("let y = harmless(d); y + x / d", Proved),
        ("setup(); x / d", Proved),
        // A guard still excludes the witness, whatever the call does.
        ("check(x); if d == 0 { return 0; } x / d", Discharged),
    ]
    .iter()
    .map(|(body, want)| {
        let helpers = "fn fail() -> ! { loop {} }\nfn check(d: u32) { assert!(d != 0); }\nfn checked(d: u32) -> u32 { if d == 0 { panic!(\"zero\") } d }\nfn outer(d: u32) -> u32 { checked(d) }\nfn harmless(d: u32) -> u32 { d + 1 }";
        (format!("{head} {{ {body} }}\n{helpers}"), *want)
    })
    .collect();
    let rows: Vec<(&str, Want)> = rows.iter().map(|(s, w)| (s.as_str(), *w)).collect();
    check(RS, ZeroDivisor, &rows);
    check(
        PY,
        ZeroDivisor,
        &[
            (
                "def f(xs):\n    if not xs:\n        abort(404)\n    return sum(xs) / len(xs)",
                Open,
            ),
            (
                "def fail():\n    raise ValueError\ndef f(xs):\n    if not xs:\n        fail()\n    return sum(xs) / len(xs)",
                Open,
            ),
            (
                "def f(xs):\n    first = xs[0]\n    return first / len(xs)",
                NotProved,
            ),
            (
                "def f(xs):\n    top = max(xs)\n    return top / len(xs)",
                NotProved,
            ),
            (
                "def f(xs):\n    first = xs[0] if xs else 0\n    return first / len(xs)",
                Proved,
            ),
            (
                "def f(xs):\n    if xs and xs[0] == 1:\n        print(1)\n    return sum(xs) / len(xs)",
                Proved,
            ),
            (
                "def f(xs):\n    if not xs:\n        logger.warning('empty')\n    return sum(xs) / len(xs)",
                Proved,
            ),
        ],
    );
    check(
        GO,
        ZeroDivisor,
        &[
            (
                "package p\nfunc F(x, d int) int { if d == 0 { klog.Fatalf(\"zero\") }; return x / d }",
                Open,
            ),
            (
                "package p\nfunc must(d int) { if d == 0 { panic(d) } }\nfunc F(x, d int) int { must(d); return x / d }",
                Open,
            ),
            (
                "package p\nfunc F(x int, xs []int) int { first := xs[0]; return first / len(xs) }",
                NotProved,
            ),
        ],
    );
    lookup(&[
        ("assertSafeKey(k);", Open),
        ("if (k === 'constructor') redirect('/');", Open),
        ("console.log(k);", Proved),
    ]);
    // The helper lives in another file.
    let files = [
        file(
            "src/a.rs",
            RS,
            "pub fn f(x: u32, d: u32) -> u32 { let y = vet(d); y + x / d }",
        ),
        file(
            "src/b.rs",
            RS,
            "pub fn vet(d: u32) -> u32 { assert!(d > 0); d }",
        ),
    ];
    let proved = prove_sources(&files)
        .obligations
        .iter()
        .any(|o| o.law == ZeroDivisor && o.status == Status::Proved);
    assert!(!proved, "a helper of another file was taken to return");
}

#[test]
fn p0_8_path_prefixes_with_a_late_separator_or_a_second_check() {
    let code = |body: &str| {
        format!(
            "import os\ndef f(root, p):\n{body}    full = os.path.realpath(os.path.join(root, p))\n"
        )
    };
    let joined = code("    root = os.path.join(os.path.realpath(root), \"\")\n")
        + "    return full.startswith(root)";
    let plain = code("    root = os.path.realpath(root)\n");
    let relative = plain.clone()
        + "    if not full.startswith(root):\n        raise ValueError\n    if os.path.relpath(full, root).startswith('..'):\n        raise ValueError\n    return full";
    let bare = plain + "    return full.startswith(root)";
    check(
        PY,
        PathPrefix,
        &[
            (&joined, NotProved),
            (&relative, NotProved),
            (&bare, Proved),
        ],
    );
}

/// Lines on which `law` is proved.
fn proved_lines(lang: &'static str, src: &str, law: Law) -> Vec<usize> {
    let mut lines: Vec<usize> = prove_sources(&[file("m", lang, src)])
        .obligations
        .iter()
        .filter(|o| o.law == law && o.status == Status::Proved)
        .map(|o| o.line)
        .collect();
    lines.sort_unstable();
    lines
}

#[test]
fn p0_3_only_the_first_failure_on_a_path_is_proved() {
    let cases: [(&'static str, &str, &[usize]); 9] = [
        (
            RS,
            "pub fn f(x: u32, d: u32) -> u32 {\n let q = 1 / d;\n q + x / d\n}",
            &[2],
        ),
        (
            RS,
            "pub fn f(x: u32, d: u32) -> u32 {\n let t = TABLE[d as usize - 1];\n t + x / d\n}",
            &[],
        ),
        (
            RS,
            "pub fn f(x: u32, d: u32) -> u32 {\n if d > 0 && x / d > 1 { log(x); }\n x / d\n}",
            &[3],
        ),
        // Float division by zero is a value, not a failure.
        (
            RS,
            "pub fn f(x: u32, d: u32) -> u32 {\n let r = 1.0 / d as f64;\n x / d\n}",
            &[3],
        ),
        (
            GO,
            "package p\nfunc F(x, d int) int {\n q := 1 % d\n return q + x / d\n}",
            &[3],
        ),
        (
            PY,
            "def f(xs):\n    it = iter(xs)\n    first = next(it)\n    return first / len(xs)",
            &[],
        ),
        (
            PY,
            "def f(xs):\n    first = next(iter(xs), 0)\n    return first / len(xs)",
            &[3],
        ),
        (
            PY,
            "def f(xs):\n    label = '%s' % len(xs)\n    return sum(xs) / len(xs)",
            &[3],
        ),
        (
            RS,
            "pub fn f(x: u32, d: u32) -> u32 {\n let e = scaled(d);\n check(e);\n x / d\n}\nfn scaled(d: u32) -> u32 { d * 2 }\nfn check(d: u32) { assert!(d != 0); }",
            &[],
        ),
    ];
    let misses: Vec<String> = cases
        .iter()
        .filter_map(|(lang, src, want)| {
            let law = ZeroDivisor;
            let found = proved_lines(lang, src, law);
            (found != *want).then(|| format!("want {want:?}, found {found:?}: {src}"))
        })
        .collect();
    assert!(misses.is_empty(), "{}", misses.join("\n"));
}

#[test]
fn p0_8_prototype_lookups_after_a_write_or_before_a_type_test() {
    lookup(&[
        ("m[k] = 1;", Open),
        ("if (other) m[k] = 1;", Open),
        ("if (!Object.hasOwn(m, k)) m[k] = 1;", Open),
        // The inherited member is neither missing nor falsy, so nothing is written for it.
        ("if (m[k] === undefined) m[k] = 1;", Proved),
        ("if (!(k in m)) { m[k] = 1; }", Proved),
        ("m[k] ??= 1;", Proved),
    ]);
    let code = |after: &str| {
        format!(
            "export function f(k: string) {{ const m: Record<string, number> = {{}}; const v = m[k]; {after} return v; }}"
        )
    };
    check(
        TS,
        PrototypeKey,
        &[
            (&code("if (typeof v !== 'number') return 0;"), Open),
            (&code("if (!Number.isFinite(v)) return 0;"), Open),
            (&code("if (v === undefined) return 0;"), Proved),
            (&code(""), Proved),
        ],
    );
}
