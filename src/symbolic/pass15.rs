//! Pass-15 multi-lab mathematical soundness regression tests.
//! Covers all 13 Math Lab (`DEEPBUG_SOUNDNESS_REPORT.md` S-01..S-13),
//! 3 Cube-04 (`C-01..C-03`), 1 THERMO-v14 (`T-01`), and Lean 4.35 axiom-hygiene fixes.
#![cfg(test)]

use crate::bayesian::FormalStatus;
use crate::lean_bridge::{self, KernelState};
use crate::proof::{self, ProofLaw};
use crate::slicer::SourceFile;
use crate::symbolic::{Coverage, Law, Status, prove_sources};

fn file(rel_path: &str, lang: &'static str, src: &str) -> SourceFile {
    SourceFile {
        rel_path: rel_path.into(),
        lang,
        lines: src.lines().map(str::to_owned).collect(),
    }
}

#[test]
fn s01_s02_s03_constructor_invariants_reject_shorthand_compound_and_mut_borrow() {
    let src = r#"
pub struct ShorthandBox {
    width: usize,
}
impl ShorthandBox {
    pub fn new(w: usize) -> Self { Self { width: w.max(10) } }
    pub fn from_raw(width: usize) -> Self { Self { width } }
    pub fn pad(&self) -> usize { self.width - 4 }
}

pub struct PubCrateBox {
    pub(crate) width: usize,
}
impl PubCrateBox {
    pub fn new(w: usize) -> Self { Self { width: w.max(10) } }
    pub fn pad(&self) -> usize { self.width - 4 }
}

pub struct ExprBox {
    height: usize,
}
impl ExprBox {
    pub fn new(h: usize) -> Self { Self { height: h.max(10).min(0) } }
    pub fn shrink(&self) -> usize { self.height - 4 * 5 }
}

pub struct MulRhsBox {
    height: usize,
}
impl MulRhsBox {
    pub fn new(h: usize) -> Self { Self { height: h.max(10) } }
    pub fn shrink(&self) -> usize { self.height - 4 * 5 }
}

pub struct MutRefBox {
    depth: usize,
}
impl MutRefBox {
    pub fn new(d: usize) -> Self { Self { depth: d.max(10) } }
    pub fn reset(&mut self) {
        let r = &mut self.depth;
        *r = 0;
    }
    pub fn trim(&self) -> usize { self.depth - 4 }
}
"#;
    let f = file("repro1.rs", "rust", src);
    let rep = proof::analyze(&[f], Coverage::SingleFile);
    let ctor_discharges: Vec<_> = rep
        .certificates
        .iter()
        .filter(|c| {
            c.status == FormalStatus::Discharged
                && c.discharge_reason.starts_with("Constructor invariant")
        })
        .collect();
    assert!(
        ctor_discharges.is_empty(),
        "S-01..S-03 must NEVER discharge bogus constructor invariants: {ctor_discharges:?}"
    );
}

#[test]
fn s04_lean_bridge_rejects_vacuous_premises_unbound_vars_and_total_nat_partiality() {
    // Unbound variable `z` in `deepbug-ensures` must error cleanly in arithmetic_contracts
    let vacuous = file(
        "vac.rs",
        "rust",
        "// deepbug-ensures: z < 0 -> result = 0\npub fn crash(x: u8) -> u8 { x / 0 }\n",
    );
    assert!(
        crate::symbolic::arithmetic_contracts(&vacuous).is_err(),
        "S-04: unbound variable in deepbug-ensures must be rejected"
    );

    // Vacuous deepbug-invariant must be rejected at compile time
    for bad in ["z < 0 -> 1 = 2", "x <= 255 -> x > 300 -> 0 = 1"] {
        assert!(
            lean_bridge::parse_spec(&format!(r#"{{"invariant":"{bad}"}}"#)).is_err(),
            "S-04: vacuous invariant `{bad}` must fail compile"
        );
    }

    // Total-Nat `a / 0 = 0`, `a % 0 = a`, `0 - 1 = 0`, `a / b <= a` must fail Lean kernel
    if let Ok(obs) =
        lean_bridge::parse_spec(r#"["a / 0 = 0", "a % 0 = a", "0 - 1 = 0", "a / b <= a"]"#)
    {
        let rep = lean_bridge::verify(obs, std::time::Duration::from_secs(120)).unwrap();
        if rep.state != KernelState::Unavailable {
            assert_eq!(
                rep.state,
                KernelState::Failed,
                "S-04: total-Nat partial ops must fail kernel side-conditions: {}",
                rep.markdown()
            );
            assert!(!rep.gate_passed());
        }
    }

    // Axiom auditor must reject sorryAx, native_decide, Lean.ofReduceBool, missing/duplicate
    let (_, bad_native) = lean_bridge::audit_axioms_output(
        "'DeepBug0.t' depends on axioms: [DeepBug0.t._native.native_decide.ax_1_1]\n",
        "",
        &["DeepBug0.t".into()],
        true,
    );
    assert!(!bad_native.is_empty());

    let (_, bad_missing) = lean_bridge::audit_axioms_output("", "", &["DeepBug0.t".into()], true);
    assert!(
        bad_missing
            .iter()
            .any(|s| s.contains("missing_axiom_check"))
    );

    let (_, bad_dup) = lean_bridge::audit_axioms_output(
        "'DeepBug0.t' does not depend on any axioms\n'DeepBug0.t' does not depend on any axioms\n",
        "",
        &["DeepBug0.t".into()],
        true,
    );
    assert!(bad_dup.iter().any(|s| s.contains("duplicate_axiom_check")));

    let (ok_ax, ok_bad) = lean_bridge::audit_axioms_output(
        "'DeepBug0.t' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
        "",
        &["DeepBug0.t".into()],
        true,
    );
    assert!(ok_bad.is_empty(), "{ok_bad:?}");
    assert_eq!(ok_ax.len(), 3);
}

#[test]
fn s05_split_off_and_mut_methods_are_not_read_only() {
    let src = r#"
pub fn split_off_div_zero(x: usize, xs: &mut Vec<u8>) -> usize {
    if xs.is_empty() { return 0; }
    let _ = xs.split_off(0);
    x / xs.len()
}
pub fn split_off_underflow(xs: &mut Vec<u8>) -> usize {
    if xs.is_empty() { return 0; }
    let _ = xs.split_off(0);
    xs.len() - 1
}
pub fn split_off_utf8_oob(s: &mut String, n: usize) -> String {
    if !s.is_char_boundary(n) { return String::new(); }
    let _ = s.split_off(0);
    s[..n].to_string()
}
"#;
    let f = file("repro2.rs", "rust", src);
    let results = prove_sources(&[f]).obligations;
    // Note: `s.split_off(0)` itself at constant offset `0` on line 14 is legitimately a valid
    // char boundary (`0` is always a char boundary); the dangerous post-truncation operations
    // (`x / xs.len()`, `xs.len() - 1`, and `s[..n]` on line 15) must NEVER be discharged!
    let bad_discharges: Vec<_> = results
        .iter()
        .filter(|r| {
            r.status == Status::Discharged && !(r.symbol == "split_off_utf8_oob" && r.line == 14)
        })
        .collect();
    assert!(
        bad_discharges.is_empty(),
        "S-05: split_off must NOT allow false DISCHARGED on post-truncation ops: {bad_discharges:?}"
    );
}

#[test]
fn s06_s07_checked_rem_min_and_u64_as_usize_do_not_false_discharge() {
    let src = r#"
pub fn checked_rem_min_div_zero(x: i8, d: i8) -> i8 {
    if (-128i8).checked_rem(-1i8).is_some() {
        return 0;
    }
    x / d
}

pub fn u64_as_usize_trunc_div_zero(x: usize, d: u64) -> usize {
    if d == 0 {
        return 0;
    }
    x / (d as usize)
}
"#;
    let f = file("repro3.rs", "rust", src);
    let results = prove_sources(&[f]).obligations;
    let discharged: Vec<_> = results
        .iter()
        .filter(|r| r.law == Law::ZeroDivisor && r.status == Status::Discharged)
        .collect();
    assert!(
        discharged.is_empty(),
        "S-06/S-07: checked_rem(-128,-1) and u64 as usize must NOT false DISCHARGED: {discharged:?}"
    );
}

#[test]
fn s08_s09_python_dict_key_ternary_and_json_dumps_non_str() {
    let src = r#"
def dict_key_div_zero(xs):
    return {sum(xs) / len(xs): 1 if len(xs) != 0 else 2}

import json
cache = {}
def py_json_key_collision(a, b: str):
    return cache.get(f"{json.dumps(a)}.{b}")
"#;
    let f = file("repro6.py", "python", src);
    let results = prove_sources(&[f]).obligations;
    let discharged: Vec<_> = results
        .iter()
        .filter(|r| r.status == Status::Discharged)
        .collect();
    assert!(
        discharged.is_empty(),
        "S-08/S-09: Python dict-key ternary & untyped json.dumps must NOT false DISCHARGED: {discharged:?}"
    );
}

#[test]
fn s09_s10_ts_alias_paren_or_and_json_stringify_number() {
    let src = r#"
export function alias_paren_proto(k: string, other: any) {
    const m: Record<string, number> = {};
    const n = (m);
    if (!Object.hasOwn(m, k)) return 0;
    clear(n);
    return m[k];
}
export function alias_or_proto(k: string, other: any) {
    const m: Record<string, number> = {};
    const n = other || m;
    if (!Object.hasOwn(m, k)) return 0;
    clear(n);
    return m[k];
}
const cache = new Map<string, number>();
export function ts_json_key_collision(a: number, b: string) {
    return cache.get(`${JSON.stringify(a)}.${b}`);
}
"#;
    let f = file("repro8.ts", "typescript", src);
    let results = prove_sources(&[f]).obligations;
    let discharged: Vec<_> = results
        .iter()
        .filter(|r| r.status == Status::Discharged)
        .collect();
    assert!(
        discharged.is_empty(),
        "S-09/S-10: TS paren/or alias & numeric JSON.stringify must NOT false DISCHARGED: {discharged:?}"
    );
}

#[test]
fn s11_python_paren_and_ternary_aliases_never_false_prove() {
    let src = r#"
def safe_paren_alias(xs: list[int]):
    zs = (xs)
    zs.append(1)
    return sum(xs) / len(xs)

def safe_ternary_alias(xs: list[int]):
    zs = xs if True else []
    zs.append(1)
    return sum(xs) / len(xs)
"#;
    let f = file("repro12.py", "python", src);
    let results = prove_sources(&[f]).obligations;
    let proved: Vec<_> = results
        .iter()
        .filter(|r| r.status == Status::Proved)
        .collect();
    assert!(
        proved.is_empty(),
        "S-11: safe Python paren/ternary aliases must NEVER emit False PROVEN: {proved:?}"
    );
}

#[test]
fn s12_s13_comparator_and_post_fallible_rollback_scoping() {
    let src = r#"
pub fn sort_find_pivot(xs: &[i32]) -> i32 {
    if xs.len() <= 1 { return -1; }
    0
}

pub struct Writer {
    unrelated: Vec<u8>,
    pending: Vec<u8>,
    pending_len: usize,
}
impl Writer {
    pub fn flush(&mut self, out: &mut dyn std::io::Write) -> std::io::Result<()> {
        let _ = std::mem::take(&mut self.unrelated);
        let n = self.pending_len;
        out.write_all(&self.pending[..n])?;
        self.pending_len = 0;
        Ok(())
    }
}

pub fn sort_scores_buggy(xs: &mut [f64]) {
    let _ = 0.0_f64.is_nan();
    xs.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
}
"#;
    let f = file("repro11.rs", "rust", src);
    let rep = proof::analyze(&[f], Coverage::SingleFile);
    // S-12: sort_find_pivot must NOT be flagged
    assert!(
        !rep.certificates
            .iter()
            .any(|c| c.symbol == "sort_find_pivot" && c.status == FormalStatus::Proven),
        "S-12: sort_find_pivot must NOT emit False PROVEN: {rep:?}"
    );
    // S-13a: Writer::flush must be PROVEN (not false DISCHARGED via unrelated mem::take)
    assert!(
        rep.certificates.iter().any(|c| {
            c.symbol == "flush"
                && c.law == ProofLaw::PostFallibleStateCommit
                && c.status == FormalStatus::Proven
        }),
        "S-13a: Writer::flush must be PROVEN: {rep:?}"
    );
    // S-13b: sort_scores_buggy must be PROVEN despite dead `let _ = 0.0_f64.is_nan();`
    assert!(
        rep.certificates.iter().any(|c| {
            c.symbol == "sort_scores_buggy"
                && c.law == ProofLaw::ComparatorAxiomViolation
                && c.status == FormalStatus::Proven
        }),
        "S-13b: sort_scores_buggy must be PROVEN: {rep:?}"
    );
}

#[test]
fn c01_c02_t01_cube04_and_thermo_v14_dogfooding_fp_fixes() {
    // C-01: bare entry precondition `assert!(x.is_finite())` must NOT emit False PROVEN
    let c01 = file(
        "rk4.rs",
        "rust",
        "pub fn rk4(t_end: f64) -> f64 { assert!(t_end.is_finite() && t_end >= 0.0); t_end }\n",
    );
    let c01_res = prove_sources(&[c01]).obligations;
    assert!(
        !c01_res.iter().any(|r| r.status == Status::Proved),
        "C-01: entry precondition assert!(t_end.is_finite()) must NOT emit PROVEN: {c01_res:?}"
    );

    // C-02: integer `(x as isize).clamp(lo, hi)` in a function mentioning f64 must NOT emit float NEUTRAL
    let c02 = file(
        "grid.rs",
        "rust",
        "pub fn idx(x: f64, lo: isize, hi: isize) -> isize { (x as isize).clamp(lo, hi) }\n",
    );
    let c02_rep = proof::analyze(&[c02], Coverage::SingleFile);
    assert!(
        c02_rep.certificates.is_empty(),
        "C-02: integer isize::clamp must NOT emit float NaN clamp NEUTRAL: {c02_rep:?}"
    );

    // T-01: 2-lag shift register (`self.prev2 = self.prev; self.prev = Some(v);`) with no restore
    let t01 = file(
        "lag.rs",
        "rust",
        r#"
pub struct Lag { prev2_r_a: Option<f64>, prev_r_a: Option<f64> }
impl Lag {
    pub fn push(&mut self, r_a: f64) {
        self.prev2_r_a = self.prev_r_a;
        self.prev_r_a = Some(r_a);
    }
}
"#,
    );
    let t01_rep = proof::analyze(&[t01], Coverage::SingleFile);
    assert!(
        !t01_rep
            .certificates
            .iter()
            .any(|c| c.law == ProofLaw::IdempotenceViolation),
        "T-01: 2-lag shift register must NOT emit IdempotenceViolation: {t01_rep:?}"
    );
}

#[test]
fn wr_s4_s5_int_min_rem_and_inverted_nan_clamp_do_not_produce_unreachable_proven() {
    // WR-S4: `(-128i8) % (-1i8)` panics in Rust before reaching subsequent division!
    let s4 = file(
        "wr_s4.rs",
        "rust",
        "pub fn rem_panic_guard(x: i8, d: i8) -> i8 { if (-128i8) % (-1i8) == 0 { return x / d; } 0 }\n",
    );
    let s4_res = prove_sources(&[s4]).obligations;
    assert!(
        !s4_res.iter().any(|r| r.status == Status::Proved),
        "WR-S4: (-128i8) % (-1i8) panics in Rust and must NOT emit unreachable PROVEN: {s4_res:?}"
    );

    // WR-S5: `x.clamp(1.0, 0.0)` panics BEFORE returning NaN (`assert!(min <= max)` runs first!)
    let s5 = file(
        "wr_s5.rs",
        "rust",
        "pub fn inverted_clamp(x: f64) -> f64 { let y = x.clamp(1.0, 0.0); assert!(y.is_finite()); y }\n",
    );
    let s5_res = prove_sources(&[s5]).obligations;
    assert!(
        !s5_res.iter().any(|r| r.status == Status::Proved),
        "WR-S5: NaN.clamp(1.0, 0.0) panics on min > max and must NOT reach assert!(y.is_finite()) as PROVEN: {s5_res:?}"
    );
}

#[test]
fn gift3_all_nine_additional_p0_p1_soundness_fixes() {
    // G3-S02: `let s = Self { width }; s` inside let binding must invalidate constructor invariant
    let g3_s02 = file(
        "g3_s02.rs",
        "rust",
        r#"
pub struct BoxB { width: u32 }
impl BoxB {
    pub fn new(w: u32) -> Self { Self { width: w.max(8) } }
    pub fn make_zero() -> Self { let width = 0; let s = Self { width }; s }
    pub fn shrink(&self) -> u32 { self.width - 4 }
}
"#,
    );
    let rep_s02 = proof::analyze(&[g3_s02], Coverage::SingleFile);
    assert!(
        !rep_s02
            .certificates
            .iter()
            .any(|c| c.status == FormalStatus::Discharged
                && c.discharge_reason.starts_with("Constructor")),
        "G3-S02: let-bound struct shorthand must invalidate ctor invariant: {rep_s02:?}"
    );

    // G3-S04: JS/TS `if (a = flag || true && Object.hasOwn(m, k))` and comma `if (Object.hasOwn(m, k) && true, flag)`
    let g3_s04 = file(
        "g3_s04.ts",
        "typescript",
        r#"
export function lookupAssign(k: string, flag: boolean): number {
    const m: Record<string, number> = {};
    let a: boolean;
    if (a = flag || true && Object.hasOwn(m, k)) { return m[k]; }
    return 0;
}
export function lookupComma(k: string, flag: boolean): number {
    const m: Record<string, number> = {};
    if (Object.hasOwn(m, k) && true, flag) { return m[k]; }
    return 0;
}
"#,
    );
    let res_s04 = prove_sources(&[g3_s04]).obligations;
    assert!(
        !res_s04.iter().any(|r| r.status == Status::Discharged),
        "G3-S04: JS/TS assignment/comma && must NOT false DISCHARGED: {res_s04:?}"
    );

    // G3-S05: Rust `P: AsRef<Path> + Deref<Target = str>` resolves `p.starts_with` to `str::starts_with`
    let g3_s05 = file(
        "g3_s05.rs",
        "rust",
        r#"
use std::ops::Deref;
use std::path::Path;
pub fn check_path<P: AsRef<Path> + Deref<Target = str>>(
    mut p: P, base: &str, clean: bool, normalize: fn(P) -> P,
) -> bool {
    if clean { p = normalize(p); }
    p.starts_with(base)
}
"#,
    );
    let res_s05 = prove_sources(&[g3_s05]).obligations;
    assert!(
        !res_s05.iter().any(|r| r.status == Status::Discharged),
        "G3-S05: AsRef<Path> + Deref<Target = str> must NOT false DISCHARGED: {res_s05:?}"
    );

    // G3-S06: `path.join(root, "../")` parent traversal must NOT discharge PathContainmentEscape
    let g3_s06 = file(
        "g3_s06.ts",
        "typescript",
        r#"
import path from "path";
export function checkEscape(p: string, root: string): boolean {
    return path.resolve(p).startsWith(path.join(root, "../"));
}
"#,
    );
    let res_s06 = prove_sources(&[g3_s06]).obligations;
    assert!(
        !res_s06.iter().any(|r| r.status == Status::Discharged),
        "G3-S06: path.join(root, '../') must NOT false DISCHARGED: {res_s06:?}"
    );

    // G3-S07: Go `url.PathEscape` leaves `,`/`;` unescaped; `%x` prints `-` for negative ints
    let g3_s07 = file(
        "g3_s07.go",
        "go",
        r#"
package p
import ("fmt"; "net/url")
func KeyComma(a string, b string) string { return fmt.Sprintf("%s,%s", url.PathEscape(a), url.PathEscape(b)) }
func KeySemi(a string, b string) string  { return fmt.Sprintf("%s;%s", url.PathEscape(a), url.PathEscape(b)) }
func KeyNegHex(s string, n int) string   { return fmt.Sprintf("%s-%x", s, n) }
"#,
    );
    let res_s07 = prove_sources(&[g3_s07]).obligations;
    assert!(
        !res_s07.iter().any(|r| r.status == Status::Discharged),
        "G3-S07: Go url.PathEscape ,/; and negative %x must NOT false DISCHARGED: {res_s07:?}"
    );

    // G3-S08 + WR-4 S2: integer `&mut [i32]` comparator and valid `&&` sign-partition comparator must NOT false PROVEN
    let g3_s08 = file(
        "g3_s08.rs",
        "rust",
        r#"
use std::cmp::Ordering;
pub fn sort_integers(xs: &mut [i32]) {
    xs.sort_by(|a, b| a.partial_cmp(b).unwrap_or(Ordering::Equal));
}
pub fn sort_positive_first(xs: &mut [i32]) {
    xs.sort_by(|a, b| {
        if *a <= 0 && *b > 0 { return Ordering::Less; }
        a.cmp(b)
    });
}
pub fn cmp_sign_partition(a: i32, b: i32) -> Ordering {
    if a >= 0 && b < 0 { return Ordering::Greater; }
    if a < 0 && b >= 0 { return Ordering::Less; }
    a.cmp(&b)
}
"#,
    );
    let rep_s08 = proof::analyze(&[g3_s08], Coverage::SingleFile);
    assert_eq!(
        rep_s08.proven_count, 0,
        "G3-S08/WR-4 S2: valid i32 comparators must emit 0 PROVEN: {rep_s08:?}"
    );

    // G3-S09: unrelated `structuredClone(other)` must NOT discharge ShallowMutationEscape
    let g3_s09 = file(
        "g3_s09.ts",
        "typescript",
        r#"
export function mutateNested(opts: { cfg: { flag: boolean } }, other: unknown) {
    const _unrelated = structuredClone(other);
    const copy = { ...opts };
    copy.cfg.flag = true;
    return copy;
}
"#,
    );
    let rep_s09 = proof::analyze(&[g3_s09], Coverage::SingleFile);
    assert!(
        rep_s09.certificates.iter().any(|c| {
            c.law == ProofLaw::ShallowMutationEscape && c.status == FormalStatus::Proven
        }),
        "G3-S09: unrelated structuredClone(other) must NOT discharge ShallowMutationEscape: {rep_s09:?}"
    );

    // G3-S10b: `lean_bridge::from_sources` must NEVER drop a PROVEN DomainEmptiness cert
    let g3_s10b = file(
        "g3_s10b.rs",
        "rust",
        "// deepbug-ensures: x >= 1 -> result <= x\npub fn dec_ok(x: u8) -> u8 { x - 1 }\n",
    );
    let rep_s10b = proof::analyze(std::slice::from_ref(&g3_s10b), Coverage::SingleFile);
    assert!(rep_s10b.proven_count >= 1);
    let obs_s10b = lean_bridge::from_sources(&[g3_s10b], &rep_s10b).unwrap();
    assert!(
        obs_s10b
            .iter()
            .any(|o| o.conclusion == FormalStatus::Proven),
        "G3-S10b: lean_bridge must preserve PROVEN DomainEmptiness so gate_passed is false: {obs_s10b:?}"
    );

    // G3-S11: non-stdlib `from my_shallow_mod import deepcopy` must NOT discharge MutableDefault
    let g3_s11 = file(
        "g3_s11.py",
        "python",
        r#"
from my_shallow_mod import deepcopy
def mutate_nested(items=[[]]):
    items = deepcopy(items)
    items[0].append(1)
    return 0
"#,
    );
    let res_s11 = prove_sources(&[g3_s11]).obligations;
    assert!(
        !res_s11.iter().any(|r| r.status == Status::Discharged),
        "G3-S11: non-stdlib deepcopy import must NOT false DISCHARGED: {res_s11:?}"
    );
}

#[test]
fn gift4_and_wr4_w2_all_delta_and_pass14_regex_regressions() {
    // N-01a/b/c/d: scale * self.width - 4, other.width = 0, cross-struct width, self.width - 4 - 4
    let n01 = file(
        "n01.rs",
        "rust",
        r#"
pub struct SafeBox { width: u32 }
impl SafeBox {
    pub fn new(w: u32) -> Self { Self { width: w.max(8) } }
    pub fn mul_under(&self, scale: u32) -> u32 { scale * self.width - 4 }
    pub fn double_sub(&self) -> u32 { self.width - 4 - 4 }
    pub fn reset_other(other: &mut SafeBox) { other.width = 0; }
}
"#,
    );
    let rep_n01 = proof::analyze(&[n01], Coverage::SingleFile);
    assert!(
        !rep_n01
            .certificates
            .iter()
            .any(|c| c.status == FormalStatus::Discharged
                && c.discharge_reason.starts_with("Constructor")),
        "N-01a/b/d: scale*width-4, double sub, other.width=0 must NOT discharge: {rep_n01:?}"
    );

    // N-02: `&mut self` ExactSizeIterator `.nth(0)` and `split_to` must NOT be read-only
    let n02 = file(
        "n02.rs",
        "rust",
        r#"
pub fn iter_nth_underflow(xs: Vec<u8>) -> usize {
    let mut it = xs.into_iter();
    if it.len() == 0 { return 0; }
    let _ = it.nth(0);
    it.len() - 1
}
"#,
    );
    let res_n02 = prove_sources(&[n02]).obligations;
    assert!(
        !res_n02.iter().any(|r| r.status == Status::Discharged),
        "N-02: ExactSizeIterator::nth(0) mutates len() and must NOT discharge: {res_n02:?}"
    );

    // N-03: `evil.keys(m, k)` must NOT masquerade as `Object.keys(m)` in TS keeps()
    let n03 = file(
        "n03.ts",
        "typescript",
        r#"
export function evilKeys(k: string, evil: any): number {
    const m: Record<string, number> = {};
    if (!Object.hasOwn(m, k)) return 0;
    evil.keys(m, k);
    return m[k];
}
"#,
    );
    let res_n03 = prove_sources(&[n03]).obligations;
    assert!(
        !res_n03.iter().any(|r| r.status == Status::Discharged),
        "N-03: evil.keys(m, k) must NOT false DISCHARGED PrototypeLookup: {res_n03:?}"
    );

    // W2-S1: Python `if (items).append(1):` parenthesized mutation must NOT discharge MutableDefault
    let w2_s1 = file(
        "w2_s1.py",
        "python",
        "def paren_mutate(items=[]):\n    if (items).append(1):\n        pass\n    return len(items)\n",
    );
    let res_w2_s1 = prove_sources(&[w2_s1]).obligations;
    assert!(
        !res_w2_s1.iter().any(|r| r.status == Status::Discharged),
        "W2-S1: (items).append(1) must NOT false DISCHARGED MutableDefault: {res_w2_s1:?}"
    );

    // W2-S3: `import urllib; from shlex import quote` must NOT classify `shlex.quote` as `urllib.parse.quote`
    let w2_s3 = file(
        "w2_s3.py",
        "python",
        "import urllib\nfrom shlex import quote\ncache = {}\ndef cache_key(a: str, b: str):\n    return cache[f\"{quote(a)}:{quote(b)}\"]\n",
    );
    let res_w2_s3 = prove_sources(&[w2_s3]).obligations;
    assert!(
        !res_w2_s3.iter().any(|r| r.status == Status::Discharged),
        "W2-S3: shlex.quote must NOT false DISCHARGED InjectivityViolation: {res_w2_s3:?}"
    );

    // W2-S5 (CRITICAL Pass-14 regression): `if (a) /}/;` inside TS arrow inside `case` ternary
    // must NOT hide `k = "__proto__"` (PrototypeLookup) or `process.exit(0)` (anticheat)!
    let w2_s5 = file(
        "w2_s5.ts",
        "typescript",
        r#"
export function f(k: string, x: any) {
  let m: Record<string, number> = {};
  if (!Object.hasOwn(m, k)) return 0;
  switch (x) {
    case true ? (a: number): number => { if (a) /}/; return a; } : {} / 1: k = "__proto__"; 1 / 1;
  }
  return m[k];
}
"#,
    );
    let res_w2_s5 = prove_sources(&[w2_s5]).obligations;
    assert!(
        !res_w2_s5.iter().any(|r| r.status == Status::Discharged),
        "W2-S5: arrow `if (a) /}}/;` must NOT swallow `k = \"__proto__\"` into phantom regex: {res_w2_s5:?}"
    );

    // S-14b: `#[inline]` between `// deepbug-ensures:` and `pub fn` must attach cleanly
    let s14b = file(
        "s14b.rs",
        "rust",
        "// deepbug-ensures: result <= x\n#[inline]\npub fn sat(x: u8) -> u8 { x.saturating_sub(1) }\n",
    );
    assert!(
        crate::symbolic::arithmetic_contracts(&s14b).is_ok_and(|v| !v.is_empty()),
        "S-14b: #[inline] between deepbug-ensures and fn must attach cleanly"
    );

    // N-05: Satisfiable midpoint sum `x > 3 -> y > 3 -> x + y == 11 -> x <= 11` must find witness
    assert!(
        lean_bridge::parse_spec(r#"{"invariant":"x > 3 -> y > 3 -> x + y == 11 -> x <= 11"}"#)
            .is_ok(),
        "N-05: satisfiable sum constraint must find concrete Nat witness"
    );
}

#[test]
fn pass15_wr4_w3_soundness_and_math_core() {
    // W3-S1: Same-core non-symmetric regex `/^admin|admin/` and `/^admin$|admin/` must NOT discharge!
    let w3_s1 = file(
        "w3_s1.js",
        "javascript",
        "export const a = (s) => /^admin|admin/.test(s);\nexport const b = (s) => /^admin$|admin/.test(s);\nexport const ok = (s) => /^\\s+|\\s+$/.test(s);\n",
    );
    let res_s1 = prove_sources(&[w3_s1]).obligations;
    assert!(
        res_s1
            .iter()
            .any(|r| r.line == 1 && r.status == Status::Proved),
        "W3-S1: /^admin|admin/ must be PROVEN, got: {res_s1:?}"
    );
    assert!(
        !res_s1
            .iter()
            .any(|r| r.line == 2 && r.status == Status::Discharged),
        "W3-S1: /^admin$|admin/ must NOT be falsely DISCHARGED, got: {res_s1:?}"
    );
    assert!(
        res_s1
            .iter()
            .any(|r| r.line == 3 && r.status == Status::Discharged),
        "W3-S1: true opposite-edge /^\\s+|\\s+$/ must remain DISCHARGED, got: {res_s1:?}"
    );

    // W3-S2: Go POSIX classes `[[:digit:]]` vs `[[:punct:]]` must NOT collapse to Item::Other!
    let w3_s2 = file(
        "w3_s2.go",
        "go",
        "package p\nimport \"regexp\"\nfunc f(s string) bool {\n\t_ = regexp.MustCompile(\"^[[:digit:]]+|[[:punct:]]+\").MatchString(s)\n\treturn regexp.MustCompile(\"^foo|[[:digit:]]+\").MatchString(s)\n}\n",
    );
    let res_s2 = prove_sources(&[w3_s2]).obligations;
    let line4 = res_s2
        .iter()
        .find(|r| r.line == 4)
        .expect("W3-S2 line 4 obligation");
    assert_ne!(
        line4.status,
        Status::Discharged,
        "W3-S2: ^[[:digit:]]+|[[:punct:]]+ must NOT be falsely DISCHARGED: {line4:?}"
    );
    let line5 = res_s2
        .iter()
        .find(|r| r.line == 5)
        .expect("W3-S2 line 5 obligation");
    assert_eq!(line5.status, Status::Proved);
    assert!(
        line5.witness.chars().any(|c| c.is_ascii_digit()),
        "W3-S2: witness for ^foo|[[:digit:]]+ must contain an actual ASCII digit, got: {line5:?}"
    );

    // Vanguard PACK#9-10 Hard-TN controls (v4 FPs #11-#15): v5 symbolic engine must emit 0 PROVEN!
    let v4_fp11_yaml = file(
        "stringifyString.ts",
        "typescript",
        "export function plainString(value: string): boolean {\n  return /^[\\n\\t ,[\\]{}#&*!|>'\"%@`]|^[?-]$|^[?-][ \\t]|[\\n:][ \\t]|[ \\t]\\n|[\\n\\t ]#|[\\n\\t :]$/.test(value);\n}\n",
    );
    assert!(
        !prove_sources(&[v4_fp11_yaml])
            .obligations
            .iter()
            .any(|r| r.status == Status::Proved),
        "PACK#9 FP#11: intentional YAML denylist regex must NOT emit PROVEN"
    );
    let v4_fp15_cookie = file(
        "cookie.rs",
        "rust",
        "pub fn trim_quotes(s: &str) -> &str {\n    if s.len() < 2 { return s; }\n    let bytes = s.as_bytes();\n    match (bytes.first(), bytes.last()) {\n        (Some(b'\"'), Some(b'\"')) => &s[1..(s.len() - 1)],\n        _ => s,\n    }\n}\n",
    );
    assert!(
        !prove_sources(&[v4_fp15_cookie])
            .obligations
            .iter()
            .any(|r| r.status == Status::Proved),
        "PACK#10 FP#15: cookie trim_quotes ASCII quote guard must NOT emit PROVEN"
    );
    let v4_fp12_data_url = file(
        "data_url.rs",
        "rust",
        "pub fn split_comma(after_colon: &str) -> Option<(&str, &str)> {\n    for (i, byte) in after_colon.bytes().enumerate() {\n        if byte == b',' { return Some((&after_colon[..i], &after_colon[i + 1..])); }\n    }\n    None\n}\n",
    );
    assert!(
        !prove_sources(&[v4_fp12_data_url])
            .obligations
            .iter()
            .any(|r| r.status == Status::Proved),
        "PACK#10 FP#12: data-url ASCII delimiter slice must NOT emit PROVEN"
    );

    // W3-S3: Closure `for (const _ of [1]) { k = "safe"; }` mutates outer captured `k` -> unstable -> NO FALSE PROVEN!
    let w3_s3 = file(
        "w3_s3.ts",
        "typescript",
        "export function getSafe(k: string): number | undefined {\n  const m: Record<string, number> = { safe: 1 };\n  const fix = () => { for (const _ of [1]) { k = \"safe\"; } };\n  fix();\n  return m[k];\n}\n",
    );
    let res_s3 = prove_sources(&[w3_s3]).obligations;
    assert!(
        !res_s3.iter().any(|r| r.status == Status::Proved),
        "W3-S3: outer `k` overwritten inside closure `for` must NOT emit FALSE PROVEN: {res_s3:?}"
    );

    // W3-S4 + W3-S5: Unconditional panics (`None::<()>.unwrap()`, `"a".split_at(5)`,
    // `let _ = m % -1;` for `m: i8 = -128`, `let _ = x.clamp(1.0, 0.0);`) make downstream `10 / d` unreachable!
    let w3_s4 = file(
        "w3_s4.rs",
        "rust",
        r#"
pub fn div_after_none_unwrap(d: i32) -> i32 {
    if d == 0 {
        None::<()>.unwrap();
    }
    100 / d
}
pub fn div_after_split_at_panic(d: i32) -> i32 {
    if d == 0 {
        let _ = "a".split_at(5);
    }
    100 / d
}
pub fn div_after_discarded_min_rem(d: i8) -> i8 {
    let m: i8 = -128;
    let _ = m % -1;
    10 / d
}
pub fn div_after_discarded_bad_clamp(x: f64, d: i32) -> i32 {
    let _ = x.clamp(1.0, 0.0);
    10 / d
}
"#,
    );
    let res_s4 = prove_sources(&[w3_s4]).obligations;
    assert!(
        !res_s4.iter().any(|r| r.status == Status::Proved),
        "W3-S4/W3-S5: code unreachable after unconditional panic must NOT emit FALSE PROVEN: {res_s4:?}"
    );

    // W3-S6: NaN EvoiPolicy thresholds must NOT bypass Discharged pruning or Alibi-D4 comment ceiling into AutoConfirm!
    let nan_policy = crate::bayesian::EvoiPolicy {
        prior_bug_prob: 0.25,
        confirm_prob_threshold: f64::NAN,
        prune_prob_threshold: f64::NAN,
        escalate_entropy_threshold: f64::NAN,
    };
    let corr = crate::bayesian::CorrelationMatrix::empirical_default();
    let llm_yes = crate::bayesian::DetectorSignal::with_confidence(
        crate::bayesian::default_profile_for_label("glm-5.4"),
        true,
        10,
    );
    let cal_discharged = crate::bayesian::calibrate_with_confounder(
        std::slice::from_ref(&llm_yes),
        crate::bayesian::FormalStatus::Discharged,
        &corr,
        nan_policy,
        false,
        None,
    );
    assert_eq!(
        cal_discharged.action,
        crate::bayesian::EvoiAction::AutoPruneFp,
        "W3-S6: NaN thresholds must NOT bypass Discharged pruning: {cal_discharged:?}"
    );
    let cal_comment = crate::bayesian::calibrate_with_confounder(
        &[llm_yes],
        crate::bayesian::FormalStatus::Neutral,
        &corr,
        nan_policy,
        true,
        None,
    );
    assert_eq!(
        cal_comment.action,
        crate::bayesian::EvoiAction::EscalateFalsifier,
        "W3-S6: NaN thresholds must NOT bypass Alibi-D4 comment ceiling: {cal_comment:?}"
    );

    // W3-S7: JSD must reject Inf and stay scale-invariant without overflow on `[1e308, 1e308, 0.0]` vs `[0.0, 0.0, 1.0]`!
    let jsd_large =
        crate::entropy::jensen_shannon_divergence(&[1e308, 1e308, 0.0], &[0.0, 0.0, 1.0]);
    assert!(
        (jsd_large - 1.0).abs() < 1e-12,
        "W3-S7: finite disjoint large-scale JSD must be 1.0 bit, got {jsd_large}"
    );
    let jsd_inf = crate::entropy::jensen_shannon_divergence(&[f64::INFINITY, 1.0], &[1.0, 0.0]);
    assert_eq!(
        jsd_inf, 0.0,
        "W3-S7: non-finite Inf JSD input must return 0.0, got {jsd_inf}"
    );
}

#[test]
fn pass15_wr4_w4_policy_slicer_anticheat() {
    // W4-S1 + W4-S2: Policy relative-pronoun unmaintained, 80-col wrapped ban, titled md link, and co-author ban.
    let tmp_root = std::env::temp_dir().join(format!("deepbug_w4_policy_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_root);

    // W4-S1: Whole-repo relative clause must HARD_BLOCK, while external-dep relative stays WIDE_OPEN.
    let p_rel = tmp_root.join("s1_rel");
    std::fs::create_dir_all(&p_rel).unwrap();
    std::fs::write(
        p_rel.join("CONTRIBUTING.md"),
        "This project, which is no longer maintained, does not accept external PRs.\n",
    )
    .unwrap();
    assert_eq!(
        crate::policy::audit_repo(&p_rel).eligibility,
        crate::policy::Eligibility::HardBlocked,
        "W4-S1: whole-repo relative unmaintained notice must HARD_BLOCK"
    );

    // W4-S2A: 80-col wrapped autonomous-agent ban must HARD_BLOCK.
    let p_wrap = tmp_root.join("s2_wrap");
    std::fs::create_dir_all(&p_wrap).unwrap();
    std::fs::write(
        p_wrap.join("CONTRIBUTING.md"),
        "We do not allow autonomous\nagents to open pull requests.\n",
    )
    .unwrap();
    assert_eq!(
        crate::policy::audit_repo(&p_wrap).eligibility,
        crate::policy::Eligibility::HardBlocked,
        "W4-S2A: line-wrapped autonomous agent ban must HARD_BLOCK"
    );

    // W4-S2B: Markdown link with title `[AI Policy](./docs/custom_ai_policy.md "AI Policy")` must be followed.
    let p_link = tmp_root.join("s2_link");
    std::fs::create_dir_all(p_link.join("docs")).unwrap();
    std::fs::write(
        p_link.join("CONTRIBUTING.md"),
        "See [AI Policy](./docs/custom_ai_policy.md \"AI Policy\") before opening a PR.\n",
    )
    .unwrap();
    std::fs::write(
        p_link.join("docs/custom_ai_policy.md"),
        "Contributions must not include content generated by large language models.\n",
    )
    .unwrap();
    assert_eq!(
        crate::policy::audit_repo(&p_link).eligibility,
        crate::policy::Eligibility::HardBlocked,
        "W4-S2B: titled Markdown link to custom AI policy must be followed and HARD_BLOCK"
    );

    // Vanguard PACK#5 bonus: `Do not add Co-Authored-By` must set `no_llm_coauthor = true`.
    let p_coauthor = tmp_root.join("coauthor");
    std::fs::create_dir_all(&p_coauthor).unwrap();
    std::fs::write(
        p_coauthor.join("AGENTS.md"),
        "Do not add Co-Authored-By trailers to commits.\n",
    )
    .unwrap();
    assert!(
        crate::policy::audit_repo(&p_coauthor).no_llm_coauthor,
        "PACK#5: AGENTS.md Co-Authored-By ban must set no_llm_coauthor=true"
    );
    let _ = std::fs::remove_dir_all(&tmp_root);

    // W4-S3: Raw string containing `#[cfg(test)]\nmod tests {}` AND mid-file `#[cfg(test)] mod test_helpers {}`
    // must NOT truncate production code below them!
    let w4_s3_dir = std::env::temp_dir().join(format!("deepbug_w4_s3_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&w4_s3_dir);
    std::fs::create_dir_all(&w4_s3_dir).unwrap();
    let raw_str_rs = w4_s3_dir.join("raw_str.rs");
    std::fs::write(
        &raw_str_rs,
        "pub const SAMPLE: &str = r#\"\n#[cfg(test)]\nmod tests {}\n\"#;\npub fn boom(d: i32) -> i32 { 100 / d }\n",
    )
    .unwrap();
    let mid_mod_rs = w4_s3_dir.join("mid_mod.rs");
    std::fs::write(
        &mid_mod_rs,
        "#[cfg(test)]\nmod test_helpers { pub fn h() {} }\npub fn boom_after(d: i32) -> i32 { 100 / d }\n",
    )
    .unwrap();
    let f_raw = crate::slicer::read_source_file(&raw_str_rs).unwrap();
    let f_mid = crate::slicer::read_source_file(&mid_mod_rs).unwrap();
    let r_raw = prove_sources(&[f_raw]).obligations;
    let r_mid = prove_sources(&[f_mid]).obligations;
    let _ = std::fs::remove_dir_all(&w4_s3_dir);
    assert!(
        r_raw.iter().any(|r| r.status == Status::Proved),
        "W4-S3: raw string #[cfg(test)] must NOT truncate following div-by-zero: {r_raw:?}"
    );
    assert!(
        r_mid.iter().any(|r| r.status == Status::Proved),
        "W4-S3: mid-file #[cfg(test)] mod test_helpers must NOT truncate following div-by-zero: {r_mid:?}"
    );

    // Pass-15 Neon P0-1: 0-based `Tok::line` in `strip_rust_cfg_test` must preserve the production
    // line IMMEDIATELY above `#[cfg(test)]` AND strip both single-line and multi-line test mods.
    let p0_1_dir = std::env::temp_dir().join(format!("deepbug_p15_p01_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&p0_1_dir);
    std::fs::create_dir_all(&p0_1_dir).unwrap();
    let p0_1_a = p0_1_dir.join("above.rs");
    std::fs::write(
        &p0_1_a,
        "pub fn bug(a: u32, b: u32) -> u32 { a / b }\n#[cfg(test)]\nmod tests {\n    #[test] fn t() {}\n}\n",
    )
    .unwrap();
    let p0_1_b = p0_1_dir.join("inline_test.rs");
    std::fs::write(
        &p0_1_b,
        "pub fn ok() {}\n#[cfg(test)] mod tests { fn t(d: i32) -> i32 { 100 / d } }\n",
    )
    .unwrap();
    let fa = crate::slicer::read_source_file(&p0_1_a).unwrap();
    let fb = crate::slicer::read_source_file(&p0_1_b).unwrap();
    let _ = std::fs::remove_dir_all(&p0_1_dir);
    assert_eq!(
        fa.lines.len(),
        1,
        "P0-1: trailing #[cfg(test)] mod must be trimmed cleanly: {:?}",
        fa.lines
    );
    assert!(
        prove_sources(&[fa])
            .obligations
            .iter()
            .any(|o| o.status == Status::Proved),
        "P0-1: production fn immediately above #[cfg(test)] must survive and be proved"
    );
    assert_eq!(
        fb.lines.len(),
        1,
        "P0-1: single-line #[cfg(test)] mod must be stripped: {:?}",
        fb.lines
    );
    assert!(
        !prove_sources(&[fb])
            .obligations
            .iter()
            .any(|o| o.status == Status::Proved),
        "P0-1: single-line #[cfg(test)] mod div-by-zero must NOT fire as production code"
    );

    // Pass-15 Neon P0-2: `function g() {} /}/`, `class A {} /}/`, and `try {} catch (e) {} /}/`
    // inside a switch-case ternary arrow body must NOT swallow `d = 0;` or `process.exit(0);`!
    let p0_2_ts = file(
        "p0_2.ts",
        "typescript",
        r#"
export function divFn(d: number, n: any, c: boolean): number {
    if (d === 0) return 0;
    switch (n) {
        case c ? (x: number): number => { function g() {} /}/ return x } : {} / 1: d = 0; 1 / 1;
    }
    return 1 / d;
}
export function divClass(d: number, n: any, c: boolean): number {
    if (d === 0) return 0;
    switch (n) {
        case c ? (x: number): number => { class A {} /}/ return x } : {} / 1: d = 0; 1 / 1;
    }
    return 1 / d;
}
export function divTry(d: number, n: any, c: boolean): number {
    if (d === 0) return 0;
    switch (n) {
        case c ? (x: number): number => { try {} catch (e) {} /}/ return x } : {} / 1: d = 0; 1 / 1;
    }
    return 1 / d;
}
"#,
    );
    let r_p0_2 = prove_sources(&[p0_2_ts]).obligations;
    assert!(
        !r_p0_2.iter().any(|o| o.status == Status::Discharged),
        "P0-2: function/class/try + regex inside switch-case arrow must NOT hide `d = 0`: {r_p0_2:?}"
    );

    // Pass-15 Neon P0-3: Multi-statement lines (`let x = 0; self.width = x;`,
    // `self.other = 1; self.width = 0;`) and same-line dual struct literals must NOT discharge!
    for (name, src) in [
        (
            "p0_3a.rs",
            "pub struct W { width: u32 }\nimpl W {\n    pub fn new(w: u32) -> Self { Self { width: w.max(8) } }\n    pub fn reset(&mut self) { let x = 0; self.width = x; }\n    pub fn inner(&self) -> u32 { self.width - 4 }\n}\n",
        ),
        (
            "p0_3b.rs",
            "pub struct W2 { other: u32, width: u32 }\nimpl W2 {\n    pub fn new(w: u32) -> Self { Self { other: 0, width: w.max(8) } }\n    pub fn reset(&mut self) { self.other = 1; self.width = 0; }\n    pub fn inner(&self) -> u32 { self.width - 4 }\n}\n",
        ),
        (
            "p0_3c.rs",
            "pub struct W3 { width: u32 }\nimpl W3 {\n    pub fn new(w: u32, ok: bool) -> Self {\n        if ok { Self { width: w.max(8) } } else { Self { width: 0 } }\n    }\n    pub fn inner(&self) -> u32 { self.width - 4 }\n}\n",
        ),
        (
            "p0_r2_shr.rs",
            "pub struct W4 { width: u32 }\nimpl W4 {\n    pub fn new(w: u32) -> Self { Self { width: w.max(8) } }\n    pub fn shrink(&mut self) { self.width >>= 3; }\n    pub fn inner(&self) -> u32 { self.width - 4 }\n}\n",
        ),
        (
            "p0_r2_2a.rs",
            "pub struct W5 { width: u32 }\nimpl W5 {\n    pub fn new(w: u32) -> Self { Self { width: w.max(8) } }\n    pub fn shrink(&mut self, w: u32) { self.width = w.max(2); }\n    pub fn inner(&self) -> u32 { self.width - 4 }\n}\n",
        ),
        (
            "p0_r2_2b.rs",
            "pub struct W6 { width: u32 }\nimpl W6 {\n    pub fn new(w: u32) -> Self { Self { width: w.max(8) } }\n    pub fn make_small(w: u32) -> Self { Self { width: w.max(2) } }\n    pub fn inner(&self) -> u32 { self.width - 4 }\n}\n",
        ),
        (
            "p0_r2_2c.rs",
            "pub struct W7<T> { width: u32, _p: T }\nimpl<T> W7<T> {\n    pub fn new(w: u32, p: T) -> Self { Self { width: w.max(8), _p: p } }\n    pub fn zero() -> W7<u8> { W7::<u8> { width: 0, _p: 0 } }\n    pub fn inner(&self) -> u32 { self.width - 4 }\n}\n",
        ),
    ] {
        let rep = crate::proof::analyze_files(&[file(name, "rust", src)]);
        assert!(
            !rep.certificates
                .iter()
                .any(|c| c.status == FormalStatus::Discharged),
            "P0-3 ({name}): multi-stmt / multi-struct-literal mutation must NOT discharge: {:?}",
            rep.certificates
        );
    }
}
