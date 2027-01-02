//! Counterexamples of the Pass-11 audit, grouped by finding. Each group also holds the code that
//! must still be decided, so that a proof rule cannot be made sound by switching it off.
#![cfg(test)]
use super::pass10::Want::{Discharged, NotDischarged, NotProved, Proved};
use super::pass10::{GO, PY, RS, TS, Want, check, lookup};
use super::*;
use Law::{
    FiniteResult, KeyInjectivity, MutableDefault, NanOrder, PathPrefix, PrototypeKey,
    UnsignedUnderflow, Utf8Slice, ZeroDivisor,
};

/// Every row with `head` in front of it and `tail` behind it.
fn around(lang: &'static str, law: Law, head: &str, rows: &[(&str, Want)], tail: &str) {
    let rows: Vec<(String, Want)> = rows
        .iter()
        .map(|(code, want)| (format!("{head}{code}{tail}"), *want))
        .collect();
    let rows: Vec<(&str, Want)> = rows.iter().map(|(s, w)| (s.as_str(), *w)).collect();
    check(lang, law, &rows);
}

// ---- P0-1: the operator that is applied last -----------------------------------------------------

#[test]
fn p0_1_a_bitwise_or_does_not_make_its_operand_a_condition() {
    around(
        RS,
        UnsignedUnderflow,
        "pub fn f(a: u32, b: u32) -> bool { ",
        &[
            ("true | (a >= b) && (a - b) > 0", NotDischarged),
            ("(true | (a >= b)) && (a - b) > 0", NotDischarged),
            ("a >= b && (a - b) > 0", Discharged),
            ("(a >= b) && (a - b) > 0", Discharged),
            ("a < b || (a - b) > 0", Discharged),
        ],
        " }",
    );
    check(
        PY,
        ZeroDivisor,
        &[
            (
                "def f(x, d: int):\n    return 1 | (d != 0) and x / d\n",
                NotDischarged,
            ),
            (
                "def f(x, xs):\n    return 1 | (len(xs) != 0) and x / len(xs)\n",
                NotDischarged,
            ),
            (
                "def f(x, xs):\n    return len(xs) != 0 and x / len(xs)\n",
                Discharged,
            ),
        ],
    );
    around(
        TS,
        PrototypeKey,
        "export function f(k: string) { const m: Record<string, number> = {}; return ",
        &[
            ("1 | Object.hasOwn(m, k) && m[k]", NotDischarged),
            ("x ^ Object.hasOwn(m, k) && m[k]", NotDischarged),
            ("Object.hasOwn(m, k) && m[k]", Discharged),
            ("Object.hasOwn(m, k) ? m[k] : 0", Discharged),
        ],
        "; }",
    );
}

#[test]
fn p0_1_a_bound_is_the_whole_operand() {
    check(
        RS,
        ZeroDivisor,
        &[
            (
                "pub fn f(x: u32, d: u32) -> u32 { x / (3 - d.max(1)) }",
                NotDischarged,
            ),
            (
                "pub fn f(x: u32, d: u32) -> u32 { x / (0 * d.max(1)) }",
                NotDischarged,
            ),
            (
                "pub fn f(x: u32, d: u32) -> u32 { x / (1 | d - 1) }",
                Discharged,
            ),
            (
                "pub fn f(x: u32, d: u32) -> u32 { x / d.max(1) }",
                Discharged,
            ),
            (
                "pub fn f(x: u32, d: u32) -> u32 { x / (d.max(1)) }",
                Discharged,
            ),
        ],
    );
    around(
        RS,
        UnsignedUnderflow,
        "pub fn f(a: u32, b: u32, c: u32) -> u32 { ",
        &[
            ("0 * a.max(b) - b", NotDischarged),
            ("c / a.max(b) - b", NotDischarged),
            ("a - (c + b.min(a))", NotDischarged),
            ("if (a << b) < c { return 0; } a << b - c", NotDischarged),
            ("a.max(b) - b", Discharged),
            ("a - b.min(a)", Discharged),
        ],
        " }",
    );
    around(
        RS,
        Utf8Slice,
        "pub fn f(s: &str, n: usize) -> &str { if !s.is_ascii() { return s; } ",
        &[
            ("&s[..100 + n.min(s.len())]", NotDischarged),
            ("&s[..n.min(s.len())]", Discharged),
        ],
        " }",
    );
}

#[test]
fn p0_1_only_a_replacing_call_on_the_whole_operand_removes_nan() {
    around(
        RS,
        NanOrder,
        "pub fn f(a: f64, b: f64) -> std::cmp::Ordering { ",
        &[
            ("(a + b.max(0.0)).partial_cmp(&0.0).unwrap()", NotDischarged),
            (
                "(a * 2.0 - b.min(0.0)).partial_cmp(&0.0).unwrap()",
                NotDischarged,
            ),
            ("b.max(0.0).partial_cmp(&0.0).unwrap()", Discharged),
            ("(-b.max(0.0)).partial_cmp(&0.0).unwrap()", Discharged),
        ],
        " }",
    );
    check(
        RS,
        FiniteResult,
        &[(
            "pub fn f(a: f64, b: f64) -> f64 { assert!(!(a + b.max(0.0)).is_nan()); a }",
            NotDischarged,
        )],
    );
}

// ---- P0-2: labels and the dictionary behind a check ----------------------------------------------

#[test]
fn p0_2_leaving_a_labelled_if_reaches_the_code_behind_it() {
    lookup(&[
        (
            "lbl: if (!Object.hasOwn(m, k)) { break lbl; }",
            NotDischarged,
        ),
        (
            "lbl: if (!Object.hasOwn(m, k)) { if (a) { break lbl; } return 0; }",
            NotDischarged,
        ),
        (
            "x: lbl: if (!Object.hasOwn(m, k)) { break x; }",
            NotDischarged,
        ),
        (
            "lbl: if (k === \"constructor\") { break lbl; }",
            NotDischarged,
        ),
        ("lbl: if (!Object.hasOwn(m, k)) { return 0; }", Discharged),
    ]);
    around(
        TS,
        PrototypeKey,
        "export function f(k: string, xs: string[]) { const m: Record<string, number> = {}; ",
        &[
            (
                "all: for (const x of xs) { if (!Object.hasOwn(m, k)) { continue all; } return m[k]; }",
                Discharged,
            ),
            (
                "lbl: { if (!Object.hasOwn(m, k)) { break lbl; } return m[k]; }",
                Discharged,
            ),
            (
                "switch (xs.length) { case 1: g(); if (!Object.hasOwn(m, k)) return 0; case 2: return m[k]; }",
                NotDischarged,
            ),
        ],
        " }",
    );
}

#[test]
fn p0_2_a_check_holds_only_for_the_object_it_tested() {
    let guard = "if (!Object.hasOwn(m, k)) return 0; ";
    let rows: Vec<(String, Want)> = [
        ("if (a) { m = {}; }", NotDischarged),
        ("if (a) { [m] = other; }", NotDischarged),
        ("Reflect.deleteProperty(m, k);", NotDischarged),
        ("clear(m);", NotDischarged),
        ("delete m[k];", NotDischarged),
        ("if (a) { delete m[k]; }", NotDischarged),
        ("`${clear(m)}`;", NotDischarged),
        ("const s = String(k).trim();", Discharged),
        ("", Discharged),
    ]
    .iter()
    .map(|(code, want)| (format!("{guard}{code}"), *want))
    .collect();
    let rows: Vec<(&str, Want)> = rows.iter().map(|(s, w)| (s.as_str(), *w)).collect();
    lookup(&rows);
    lookup(&[
        (
            "const n = m; if (!Object.hasOwn(m, k)) return 0; drop(n);",
            NotDischarged,
        ),
        (
            "const reset = () => { m = {}; }; if (!Object.hasOwn(m, k)) return 0; reset();",
            NotDischarged,
        ),
        (
            "if (!Object.hasOwn(m, k)) return 0; for (;;) { use(m[k]); if (a) { m = {}; } }",
            NotDischarged,
        ),
    ]);
    around(
        TS,
        PrototypeKey,
        "let m: Record<string, number> = {};\nfunction reset() { m = {}; }\nexport ",
        &[
            (
                "function f(k: string) { if (!Object.hasOwn(m, k)) return 0; reset(); return m[k]; }",
                NotDischarged,
            ),
            (
                "async function f(k: string) { if (!Object.hasOwn(m, k)) return 0; await 1; return m[k]; }",
                NotDischarged,
            ),
            (
                "function f(k: string) { if (!Object.hasOwn(m, k)) return 0; return m[k]; }",
                Discharged,
            ),
        ],
        "\n",
    );
}

// ---- P0-4: separators and path types -------------------------------------------------------------

#[test]
fn p0_4_a_definition_that_uses_itself_ends_the_search() {
    check(
        PY,
        PathPrefix,
        &[
            (
                "import os\ndef f(p, root):\n    full = os.path.realpath(p)\n    a = os.sep + a\n    return full.startswith(a)\n",
                NotDischarged,
            ),
            (
                "import os\ndef f(p, root):\n    full = os.path.realpath(p)\n    a = root + b\n    b = root + a\n    return full.startswith(a)\n",
                NotDischarged,
            ),
        ],
    );
    check(
        TS,
        PathPrefix,
        &[(
            "export function f(p: string, root: string) { const full = path.resolve(p); const a = path.sep + a; return full.startsWith(a); }",
            NotDischarged,
        )],
    );
    check(
        RS,
        PathPrefix,
        &[(
            "pub fn f(p: &str, root: &str) -> bool { let full = normalize(p).to_string(); let a = S + a; full.starts_with(&a) }",
            NotDischarged,
        )],
    );
    // Parentheses and sums of any depth.
    let deep = format!(
        "export function f(p: string, root: string) {{ return path.resolve(p).startsWith({}root{}); }}",
        "(root + ".repeat(3000),
        ")".repeat(3000)
    );
    check(TS, PathPrefix, &[(&deep, NotDischarged)]);
}

#[test]
fn p0_4_a_separator_ends_the_whole_expression() {
    around(
        PY,
        PathPrefix,
        "import os\ndef f(p, root, flag, sep):\n    full = os.path.realpath(p)\n    return full.startswith(",
        &[
            ("root if flag else os.sep", NotDischarged),
            ("root + (os.sep if flag else '')", NotDischarged),
            ("root + sep", NotDischarged),
            ("root + os.sep", Discharged),
            ("(root + os.sep)", Discharged),
            ("f\"{root}{os.sep}\"", Discharged),
            ("f\"{root}{sep}\"", NotDischarged),
            ("os.path.join(root, '')", Discharged),
        ],
        ")\n",
    );
    around(
        TS,
        PathPrefix,
        "export function f(p: string, root: string, flag: boolean, notsep: string, o: any) { return path.resolve(p).startsWith(",
        &[
            ("flag ? root : path.sep", NotDischarged),
            ("`${path.resolve(root)}${notsep}`", NotDischarged),
            ("`${path.resolve(root)}${o.sep}`", NotDischarged),
            ("`${path.resolve(root)}\\${path.sep}`", NotDischarged),
            ("root + o.sep", NotDischarged),
            ("`${path.resolve(root)}${path.sep}`", Discharged),
            ("`${path.resolve(root)}${path.posix.sep}`", Discharged),
            ("`${path.resolve(root)}/`", Discharged),
            ("path.resolve(root) + path.sep", Discharged),
        ],
        "); }",
    );
    check(
        GO,
        PathPrefix,
        &[(
            "package p\nfunc F(p string, root string) bool {\n\tfull := filepath.Clean(p)\n\treturn strings.HasPrefix(full, root+string(filepath.Separator))\n}\n",
            Discharged,
        )],
    );
}

#[test]
fn p0_4_components_are_compared_only_when_the_receiver_is_a_path() {
    check(
        RS,
        PathPrefix,
        &[
            (
                "fn normalize(p: &str) -> String { p.replace('\\\\', \"/\") }\npub fn f(p: &str, base: &str) -> bool { let full = normalize(p); full.starts_with(base) }",
                NotDischarged,
            ),
            (
                "pub fn f(p: &str, base: &str) -> bool { let full = resolve(p); full.starts_with(&base) }",
                NotDischarged,
            ),
            (
                "pub fn f(p: &Path, base: &str) -> bool { let full = fs::canonicalize(p).unwrap(); let full = render(full); full.starts_with(base) }",
                NotDischarged,
            ),
            (
                "pub fn f(p: &Path, base: &Path) -> bool { let full = fs::canonicalize(p).unwrap(); full.starts_with(base) }",
                Discharged,
            ),
            (
                "pub fn f(p: &str, base: &Path) -> std::io::Result<bool> { let full = base.join(p).canonicalize()?; Ok(full.starts_with(&base)) }",
                Discharged,
            ),
            (
                "fn normalize(p: &str) -> PathBuf { PathBuf::from(p) }\npub fn f(p: &str, base: &Path) -> bool { let full = normalize(p); full.starts_with(base) }",
                Discharged,
            ),
        ],
    );
}

// ---- P0-5: what the comparator compares ----------------------------------------------------------

#[test]
fn p0_5_a_comparator_may_replace_nan() {
    around(
        RS,
        NanOrder,
        "pub fn f(xs: &mut Vec<f64>) { xs.sort_by(|a, b| ",
        &[
            ("a.max(0.0).partial_cmp(&b.max(0.0)).unwrap()", NotProved),
            ("a.min(1.0).partial_cmp(&b.min(1.0)).unwrap()", NotProved),
            (
                "sanitize(*a).partial_cmp(&sanitize(*b)).unwrap()",
                NotProved,
            ),
            (
                "{ let x = a.max(0.0); let y = b.max(0.0); x.partial_cmp(&y).unwrap() }",
                NotProved,
            ),
            ("limit.partial_cmp(&limit).unwrap()", NotProved),
            ("a.partial_cmp(b).unwrap()", Proved),
            ("b.partial_cmp(a).unwrap()", Proved),
            ("a.abs().partial_cmp(&b.abs()).unwrap()", Proved),
            ("(a * 2.0).partial_cmp(&(b * 2.0)).unwrap()", Proved),
            (
                "{ let x = *a; let y = *b; x.partial_cmp(&y).unwrap() }",
                Proved,
            ),
        ],
        "); }",
    );
    around(
        RS,
        NanOrder,
        "pub fn f(xs: &mut Vec<(u32, f64)>) { xs.sort_by(|a, b| ",
        &[
            ("a.0.partial_cmp(&b.0).unwrap()", NotProved),
            ("a.1.partial_cmp(&b.1).unwrap()", Proved),
        ],
        "); }",
    );
}

#[test]
fn p0_5_only_the_wrapper_itself_is_totally_ordered() {
    around(
        RS,
        NanOrder,
        "pub fn f(xs: &mut Vec<OrderedFloat<f64>>) { ",
        &[
            (
                "xs.sort_by(|a, b| { let x = a.0; let y = b.0; x.partial_cmp(&y).unwrap() });",
                NotDischarged,
            ),
            (
                "xs.sort_by(|a, b| { let a = a.0; let b = b.0; a.partial_cmp(&b).unwrap() });",
                NotDischarged,
            ),
            (
                "xs.sort_by(|OrderedFloat(a), OrderedFloat(b)| a.partial_cmp(b).unwrap());",
                NotDischarged,
            ),
            (
                "xs.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap());",
                NotDischarged,
            ),
            (
                "let mut ys: Vec<f64> = xs.iter().map(|x| x.0).collect(); ys.sort_by(|a, b| a.partial_cmp(b).unwrap());",
                NotDischarged,
            ),
            (
                "let y = xs[0].0; xs.sort_by(|a, b| y.partial_cmp(&y).unwrap());",
                NotDischarged,
            ),
            ("xs.sort_by(|a, b| a.partial_cmp(b).unwrap());", Discharged),
        ],
        " }",
    );
}

// ---- P0-6: defaults that hold mutable objects ----------------------------------------------------

#[test]
fn p0_6_elements_of_a_default_are_shared_as_well() {
    check(
        PY,
        MutableDefault,
        &[
            ("def f(items=[[]]):\n    return items[0]\n", NotDischarged),
            (
                "def f(items=[[]]):\n    items[0].append(1)\n    return 0\n",
                NotDischarged,
            ),
            (
                "def f(items=[[]]):\n    items[0].append(1)\n    return len(items)\n",
                Proved,
            ),
            (
                "def f(items={'a': []}):\n    items['a'].append(1)\n    return len(items)\n",
                Proved,
            ),
            (
                "def f(k, items=[[], 1]):\n    items[k].append(1)\n    return len(items)\n",
                NotProved,
            ),
            (
                "def f(items=[[]]):\n    items[0][0] = 1\n    return len(items)\n",
                NotDischarged,
            ),
            (
                "def f(k, items={'a': []}):\n    items[k].append(1)\n    return 0\n",
                NotDischarged,
            ),
            (
                "def f(items=[[]]):\n    for x in items:\n        x.append(1)\n",
                NotDischarged,
            ),
            (
                "def f(items=[[]]):\n    return sorted(items)\n",
                NotDischarged,
            ),
            (
                "def f(items=[SHARED]):\n    return items[0]\n",
                NotDischarged,
            ),
            (
                "def f(items=[[]]):\n    x = items.copy()\n    x[0].append(1)\n",
                NotDischarged,
            ),
            ("def f(items=[1, 2]):\n    return items[0]\n", Discharged),
            ("def f(items=[[]]):\n    return len(items)\n", Discharged),
            (
                "def f(items=[('a', 1)]):\n    for x in items:\n        print(x)\n",
                Discharged,
            ),
            (
                "def f(flag, items=[]):\n    y = flag and items\n    y.append(1)\n",
                NotDischarged,
            ),
            (
                "def f(items=[]):\n    print(f\"{add(items)}\")\n",
                NotDischarged,
            ),
        ],
    );
}

#[test]
fn p0_6_every_augmented_assignment_changes_the_default() {
    for op in [
        "=", "+=", "-=", "*=", "/=", "//=", "%=", "**=", "&=", "|=", "^=", "<<=", ">>=", "@=",
    ] {
        // A list that is only written by index may be a deliberate counter.
        let keyed = format!("def f(x, items=[1]):\n    items[0] {op} x\n    return x\n");
        let other = format!("def f(x, items=[1]):\n    items[0] {op} x\n    return len(items)\n");
        check(
            PY,
            MutableDefault,
            &[(&keyed, NotDischarged), (&other, Proved)],
        );
    }
}

#[test]
fn p0_6_a_shallow_copy_keeps_the_elements() {
    for copy in [
        "list(items)",
        "items.copy()",
        "items[:]",
        "copy.copy(items)",
    ] {
        let rebound = |default: &str, change: &str| {
            format!("def f(items={default}):\n    items = {copy}\n    {change}\n    return 0\n")
        };
        let nested = rebound("[[]]", "items[0].append(1)");
        let flat = rebound("[1]", "items.append(1)");
        check(
            PY,
            MutableDefault,
            &[(&nested, NotDischarged), (&flat, Discharged)],
        );
    }
    check(
        PY,
        MutableDefault,
        &[
            (
                "def f(d={'a': []}):\n    d = dict(d)\n    d['a'].append(1)\n",
                NotDischarged,
            ),
            (
                "import copy\ndef f(items=[[]]):\n    items = copy.deepcopy(items)\n    items[0].append(1)\n    return 0\n",
                Discharged,
            ),
        ],
    );
}

// ---- P1 ------------------------------------------------------------------------------------------

#[test]
fn p1_1_a_name_says_nothing_about_the_characters_of_a_string() {
    for name in [
        "digest",
        "len",
        "size",
        "count",
        "repr",
        "quote",
        "urlencode",
        "length",
        "nan",
        "inf",
    ] {
        let rust = format!(
            "pub fn key({name}: &str, b: &str) -> String {{ format!(\"{{{name}}}:{{b}}\") }}"
        );
        check(RS, KeyInjectivity, &[(&rust, Proved)]);
    }
    around(
        TS,
        KeyInjectivity,
        "const cache = new Map<string, number>();\nexport function f(a: string, b: string, digest: string, n: number) { return cache.get(`",
        &[
            ("${digest}:${b}", NotDischarged),
            ("${a + a.length}:${b}", NotDischarged),
            ("${encodeURI(a)}:${b}", NotDischarged),
            ("${encodeURIComponent(a)}:${b}", Discharged),
            ("${JSON.stringify(a)}:${b}", Discharged),
            ("${a.length}:${b}", Discharged),
            ("${n}:${b}", Discharged),
        ],
        "`); }",
    );
}

#[test]
fn p1_1_numbers_need_a_gap_that_they_cannot_contain() {
    around(
        RS,
        KeyInjectivity,
        "pub fn key(s: &str, t: &str, a: u32, b: u32, n: i32) -> String { ",
        &[
            // 1 and 11 against 11 and 1.
            ("format!(\"{a}{b}\")", NotDischarged),
            ("format!(\"{a}-{b}\")", Discharged),
            // `x-` and 5 against `x` and -5.
            ("format!(\"{s}-{n}\")", NotDischarged),
            ("format!(\"{s}-{a}\")", Discharged),
            ("format!(\"{s}:{n}\")", Discharged),
            ("format!(\"{s}{a}\")", NotDischarged),
            // The local hides the numeric parameter.
            ("let a = s.to_string(); format!(\"{a}:{t}\")", NotDischarged),
            ("format!(\"{a}:{t}\")", Discharged),
        ],
        " }",
    );
}

#[test]
fn p1_2_a_length_plus_a_constant_is_positive_only_on_its_own() {
    around(
        RS,
        ZeroDivisor,
        "pub fn f(x: usize, a: usize, m: &[u8]) -> usize { ",
        &[
            ("x / (a - m.len() + 1)", NotDischarged),
            ("x / (0 * m.len() + 1 - 1)", NotDischarged),
            ("x / (m.len() + 1)", Discharged),
            ("x / (1 + m.len())", Discharged),
        ],
        " }",
    );
}

#[test]
fn p1_3_a_comparison_leaves_the_prefix_unchanged() {
    check(
        PY,
        PathPrefix,
        &[(
            "import os\ndef f(p, root):\n    base = os.path.realpath(root) + os.sep\n    full = os.path.realpath(p)\n    return full.startswith(base)\n",
            Discharged,
        )],
    );
    check(
        TS,
        PathPrefix,
        &[(
            "export function f(p: string, root: string) { const base = path.resolve(root) + path.sep; return path.resolve(p).startsWith(base); }",
            Discharged,
        )],
    );
    check(
        RS,
        PathPrefix,
        &[(
            "pub fn f(p: &Path, root: &str) -> bool { let full = p.canonicalize().unwrap().to_string_lossy().to_string(); let base = format!(\"{root}/\"); full.starts_with(&base) }",
            Discharged,
        )],
    );
}

#[test]
fn p1_3_an_array_of_length_zero_has_no_elements() {
    for (ty, want) in [
        ("[u32; 0]", NotProved),
        ("&[u32; 0]", NotProved),
        ("&[u32; 0usize]", NotProved),
        ("&[u32; 0x0]", NotProved),
        ("&[[u32; 4]; 0]", NotProved),
        ("&[u32]", Proved),
        ("&[u32; 4]", Proved),
    ] {
        let src =
            format!("pub fn f(xs: {ty}, d: u32) -> u32 {{ for x in xs {{ return 7 / d; }} 0 }}");
        check(RS, ZeroDivisor, &[(&src, want)]);
    }
    for (ty, want) in [("[]", NotProved), ("never[]", NotProved)] {
        let src = format!(
            "export function f(xs: {ty}, k: string) {{ const m: Record<string, number> = {{}}; for (const x of xs) {{ return m[k]; }} }}"
        );
        check(TS, PrototypeKey, &[(&src, want)]);
    }
}

// ---- P2-3 ----------------------------------------------------------------------------------------

#[test]
fn p2_3_nested_divisors_have_a_depth_limit() {
    for depth in [1, 30, 3000] {
        let src = format!(
            "pub fn f(x: u32, d: u32) -> u32 {{ x / {}d{} }}",
            "(".repeat(depth),
            ")".repeat(depth)
        );
        check(RS, ZeroDivisor, &[(&src, NotDischarged)]);
        let bits = format!(
            "pub fn f(x: u32, d: u32) -> u32 {{ x / {}d{} }}",
            "(d | ".repeat(depth),
            ")".repeat(depth)
        );
        check(RS, ZeroDivisor, &[(&bits, NotDischarged)]);
    }
}

// ---- P0-3: text around a site decides nothing ----------------------------------------------------

/// Proven and discharged certificates of the whole prover.
fn certified(lang: &'static str, src: &str) -> (usize, usize) {
    let report = crate::proof::analyze_files(&[super::pass10::file("m", lang, src)]);
    (report.proven_count, report.discharged_count)
}

#[test]
fn p0_3_callers_with_ascii_literals_do_not_bound_a_slice() {
    for (body, call) in [
        // Too short, and not ASCII behind its escape.
        ("&s[..10]", "\"a\""),
        ("&s[..1]", "\"\\u{d55c}\""),
        ("&s[..1]", "\"한\""),
    ] {
        let src = format!(
            "fn head(s: &str) -> &str {{ {body} }}\npub fn run() -> String {{ head({call}).to_string() }}"
        );
        check(RS, Utf8Slice, &[(&src, Proved)]);
        assert_eq!(certified(RS, &src), (1, 0), "{src}");
    }
    for call in ["\"abc\"", "\"a\\u{41}c\""] {
        let src = format!(
            "fn head(s: &str) -> &str {{ &s[..3] }}\npub fn run() -> String {{ head({call}).to_string() }}"
        );
        assert_eq!(certified(RS, &src).0, 0, "{src}");
    }
}

#[test]
fn p0_3_strings_behind_smart_pointers_are_strings() {
    for ty in [
        "Cow<'_, str>",
        "std::borrow::Cow<'_, str>",
        "&Cow<'static, str>",
        "Arc<str>",
        "Rc<str>",
        "Box<str>",
        "&String",
    ] {
        // The check of another offset excludes nothing.
        let bug = format!(
            "pub fn f(s: {ty}, n: usize) -> String {{ if !s.is_char_boundary(0) {{ return String::new(); }} s[..n].to_string() }}"
        );
        check(RS, Utf8Slice, &[(&bug, Proved)]);
        assert_eq!(certified(RS, &bug), (1, 0), "{bug}");
        for guard in [
            "if !s.is_char_boundary(n) { return String::new(); }",
            "if !s.is_ascii() || n > s.len() { return String::new(); }",
        ] {
            let safe =
                format!("pub fn f(s: {ty}, n: usize) -> String {{ {guard} s[..n].to_string() }}");
            check(RS, Utf8Slice, &[(&safe, Discharged)]);
            assert_eq!(certified(RS, &safe), (0, 1), "{safe}");
        }
    }
}

#[test]
fn p0_3_words_near_a_site_do_not_discharge_it() {
    for (lang, src) in [
        (
            RS,
            "pub fn f(s: &str, n: usize) -> String { let _ = \"is_char_boundary\"; let _ = s.is_char_boundary(0); s[..n].to_string() }",
        ),
        (
            RS,
            "pub fn f(a: f64, b: f64) -> bool { let _ = b.is_nan(); a.partial_cmp(&b).unwrap().is_lt() }",
        ),
        (
            RS,
            "pub fn f(x: u32, dd: u32) -> u32 { if dd == 0 { log(); } x / dd }",
        ),
        (
            PY,
            "import os\ndef resolve(root, p):\n    full = os.path.realpath(p)\n    print(os.sep)\n    return full.startswith(root)\n",
        ),
        (
            TS,
            "export function f(m: Record<string, number>, k: string) { Object.hasOwn({}, \"a\"); return m[k]; }",
        ),
    ] {
        assert_eq!(certified(lang, src).1, 0, "{src}");
    }
}

#[test]
fn p0_3_a_constructor_minimum_ends_with_a_compound_assignment() {
    let program = |change: &str| {
        format!(
            "pub struct W {{ width: u32 }}\nimpl W {{\n    pub fn new(w: u32) -> Self {{\n        Self {{ width: w.max(8) }}\n    }}\n    pub fn shrink(&mut self) {{\n        {change}\n    }}\n    pub fn inner(&self) -> u32 {{\n        self.width - 4\n    }}\n}}\n"
        )
    };
    assert_eq!(certified(RS, &program("touch();")).1, 1);
    for change in ["self.width -= 7;", "self.width /= 9;", "self.width >>= 3;"] {
        assert_eq!(certified(RS, &program(change)).1, 0, "{change}");
    }
}

#[test]
fn channels_and_callbacks_do_not_split_a_parameter() {
    let names = |lang: &'static str, src: &str| -> Vec<String> {
        let file = super::pass10::file("m", lang, src);
        let text = file.lines.join("\n");
        let m = Module::build(&file, &text).unwrap();
        let params = m.funcs[0].params.iter();
        params.map(|p| format!("{}:{}", p.name, p.ty)).collect()
    };
    let go = names(
        GO,
        "package p\nfunc Handle(done <-chan struct{}, m map[string]int, out chan<- string) { use(m) }",
    );
    assert_eq!(go.len(), 3, "{go:?}");
    assert_eq!(go[1], "m:map[string]int");
    let ts = names(
        TS,
        "export function f(opts: { cb: () => void, path: string }, base: string) { return base; }",
    );
    assert_eq!(ts.len(), 2, "{ts:?}");
    assert_eq!(ts[1], "base:string");
}

// ---- Pass-12 P0-1 & P2-1 regressions -------------------------------------------------------------

#[test]
fn pass12_ts_arrow_return_type_and_asi_do_not_hide_mutations() {
    let guard = "if (!Object.hasOwn(m, k)) return 0;\n";
    let rows: Vec<(String, Want)> = [
        (
            "(x: number): number => x / 1; k = \"__proto__\"; 1 / 1;",
            NotDischarged,
        ),
        (
            "let a: number\n(1) / 1; k = \"__proto__\"; 1 / 1;",
            NotDischarged,
        ),
        (
            "let a: number\n[1][0] / 1; k = \"__proto__\"; 1 / 1;",
            NotDischarged,
        ),
        (
            "let a: number\n+1 / 1; k = \"__proto__\"; 1 / 1;",
            NotDischarged,
        ),
        (
            "let a: number\n`1` / 1; k = \"__proto__\"; 1 / 1;",
            NotDischarged,
        ),
        (
            "a ? (x: number): number => (x) : 1 / 1; k = \"__proto__\"; 1 / 1;",
            NotDischarged,
        ),
        (
            "switch (other) { case a ? (x: number): number => x : {} / 1: k = \"__proto__\"; 1 / 1; }",
            NotDischarged,
        ),
        (
            "switch (other) { case a ? (x: number): (() => number) => () => x : {} / 1: k = \"__proto__\"; 1 / 1; }",
            NotDischarged,
        ),
        (
            "switch (other) { case a ? (x: number): { f: () => number } => ({ f: () => x }) : {} / 1: k = \"__proto__\"; 1 / 1; }",
            NotDischarged,
        ),
        (
            "switch (other) { case a ? (x: number): string => `${`;`}` : {} / 1: k = \"__proto__\"; 1 / 1; }",
            NotDischarged,
        ),
        (
            "global instanceof Object ? (x: number): number => x : 1\n/ 1; k = \"__proto__\"; 1 / 1;",
            NotDischarged,
        ),
        (
            "let a: number\n<any>(1)\n/ 1; k = \"__proto__\"; 1 / 1;",
            NotDischarged,
        ),
        ("(x: number): number => x / 1;", Discharged),
        ("let a: number\n(1) / 1;", Discharged),
    ]
    .iter()
    .map(|(code, want)| (format!("{guard}{code}"), *want))
    .collect();
    let rows: Vec<(&str, Want)> = rows.iter().map(|(s, w)| (s.as_str(), *w)).collect();
    lookup(&rows);
    check(
        TS,
        PathPrefix,
        &[
            (
                "export function f(p: string, root: string) { let base = path.resolve(root) + path.sep; (x: number): number => x / 1; base = root; 1 / 1; return path.resolve(p).startsWith(base); }",
                NotDischarged,
            ),
            (
                "export function f(p: string, root: string) { let base = path.resolve(root) + path.sep; let a: number\n(1) / 1; base = root; 1 / 1; return path.resolve(p).startsWith(base); }",
                NotDischarged,
            ),
            (
                "export function f(p: string, root: string) { let base = path.resolve(root) + path.sep; (x: number): number => x / 1; return path.resolve(p).startsWith(base); }",
                Discharged,
            ),
        ],
    );
}

#[test]
fn pass12_digest_requires_string_literal_hex() {
    around(
        TS,
        KeyInjectivity,
        "const cache = new Map<string, number>();\nexport function f(h: any, hex: string, b: string) { return cache.get(`",
        &[
            ("${h.digest(hex)}:${b}", NotDischarged),
            ("${h.digest(\"hex\")}:${b}", Discharged),
        ],
        "`); }",
    );
}
