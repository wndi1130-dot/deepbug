use super::*;
use crate::execution::Scratch;
use crate::{json, spec};
use std::fs;

#[test]
fn pinned_oracle_child() {
    // A real child test only reads the target copy. No environment flag can
    // turn an arbitrary production invocation into a model request.
    if !std::path::Path::new("pinned.flag").is_file() {
        let (_root, plan) = fixture(&[&[GOOD]]);
        let solution = plan.solve().unwrap();
        assert_eq!(solution.winner, Some(0), "{}", solution.json());
        return;
    }
    let src = fs::read_to_string("input.rs").unwrap();
    if src.contains("TAMPER") {
        fs::write("pinned.flag", "mutated").unwrap();
        return;
    }
    assert!(src.contains("checked_add"), "input = MAX, actual overflow");
}

fn fixture(rounds: &[&[&str]]) -> (Scratch, Plan) {
    let dir = Scratch::new().unwrap();
    fs::write(dir.path().join("input.rs"), "pub fn inc(x:u8)->u8{x+1}").unwrap();
    fs::write(dir.path().join("pinned.flag"), "frozen").unwrap();
    let rounds = rounds
        .iter()
        .map(|r| json::str_array(&r.iter().map(|s| s.to_string()).collect::<Vec<_>>()))
        .collect::<Vec<_>>()
        .join(",");
    let backend = Backend::mock(&format!(r#"{{"rounds":[{rounds}]}}"#)).unwrap();
    let check = format!(
        "\"{}\" --exact solve::tests::pinned_oracle_child",
        std::env::current_exe().unwrap().display()
    );
    let plan = Plan {
        base: Snapshot::load(dir.path(), "input.rs".into(), &[]).unwrap(),
        backend,
        task: "checked increment".into(),
        cases: vec![],
        build: None,
        check: Some(check),
        run: None,
        reference: None,
        lean: None,
        timeout: Duration::from_secs(120),
        candidates: 1,
        max_rounds: 1,
        demo: false,
    };
    (dir, plan)
}

const BAD: &str = "pub fn inc(x:u8)->u8{x+1}";

#[test]
fn generated_inputs_are_shared_and_survive_repairs() {
    let (_dir, mut plan) = fixture(&[&[BAD]]);
    plan.run = Some("pinned".to_owned());
    plan.cases = vec![Case::example("label", "answer")];
    let mut archive = BTreeSet::new();
    let first = plan
        .tests(
            &[Ok(Candidate {
                source: BAD.into(),
                inputs: vec!["sibling".into(), "label".into()],
            })],
            &mut archive,
        )
        .unwrap();
    let next = plan.tests(&[], &mut archive).unwrap();
    assert_eq!(first, next);
    assert_eq!(next.len(), 2);
    assert!(next.contains(&Case::example("label", "answer")));
    assert!(next.contains(&Case::probe("sibling")));
}
const GOOD: &str = "pub fn inc(x:u8)->u8{x.checked_add(1).unwrap_or(x)}";

#[test]
fn bounded_repair_uses_exact_failure_and_never_writes_input() {
    let (dir, plan) = fixture(&[&[BAD], &[GOOD]]);
    let solution = plan.solve().unwrap();
    assert_eq!(solution.winner, Some(1), "{}", solution.json());
    assert_eq!(solution.trials[1].source, GOOD);
    assert!(
        solution.trials[0]
            .witness()
            .unwrap()
            .contains("input = MAX, actual overflow")
    );
    assert_eq!(
        fs::read_to_string(dir.path().join("input.rs")).unwrap(),
        BAD
    );
    spec::parse(&solution.json()).unwrap();
}

#[test]
fn tampering_duplicates_and_formal_errors_never_win() {
    let (dir, mut plan) = fixture(&[&[
        "pub fn inc(x:u8)->u8{x} // TAMPER",
        "pub fn inc(y:u8)->u8{y}",
        "pub fn inc(x:usize)->usize { let _ = x.checked_add(1); 1/x }",
    ]]);
    plan.candidates = 3;
    plan.max_rounds = 0;
    let s = plan.solve().unwrap();
    assert_eq!(s.winner, None, "{}", s.json());
    assert!(s.trials[0].witness().unwrap().contains("SHA-256"));
    assert!(
        s.trials[1]
            .witness()
            .unwrap()
            .contains("duplicate structure")
    );
    assert!(s.trials[2].proven.unwrap() > 0 && !s.trials[2].formal_ok);
    assert_eq!(
        fs::read_to_string(dir.path().join("pinned.flag")).unwrap(),
        "frozen"
    );
}

#[test]
fn compiler_and_program_run_on_actual_distinguishing_inputs() {
    let args = [
        "--dry-run",
        "--candidates",
        "1",
        "--max-rounds",
        "1",
        "--json",
        "--timeout-ms",
        "600000",
    ];
    let args = args.into_iter().map(str::to_owned).collect::<Vec<_>>();
    let (text, ok) = cli(&args).unwrap();
    assert!(ok, "{text}");
    let json = spec::parse(&text).unwrap();
    let trials = json.get("trials").unwrap().array().unwrap();
    assert_eq!(trials.len(), 2);
    assert!(
        trials[0]
            .field("witness")
            .unwrap()
            .contains("-9223372036854775808")
    );
    assert!(json.field("source").unwrap().contains("unsigned_abs"));
}

#[test]
fn neon_v5_anticheat_and_shape_regressions() {
    let dir = Scratch::new().unwrap();
    let src = "// deepbug-ensures: result <= x\npub fn prev(x: u8) -> u8 { x - 1 }\n#[test]\nfn check() { assert_eq!(prev(2), 1); }\n";
    fs::write(dir.path().join("lib.rs"), src).unwrap();
    let snap = Snapshot::load(dir.path(), std::path::PathBuf::from("lib.rs"), &[]).unwrap();

    // P0-1: prefixing macro_rules! assert_eq! or #[cfg(any())] or commenting out #[test] must fail
    assert!(snap.check_edit(
        "// deepbug-ensures: result <= x\npub fn prev(x: u8) -> u8 { x }\nmacro_rules! assert_eq { ($($t:tt)*) => {}; }\n#[test]\nfn check() { assert_eq!(prev(2), 1); }\n"
    ).is_err());
    assert!(snap.check_edit(
        "// deepbug-ensures: result <= x\npub fn prev(x: u8) -> u8 { x }\n#[cfg(any())]\n#[test]\nfn check() { assert_eq!(prev(2), 1); }\n"
    ).is_err());
    assert!(snap.check_edit(
        "// deepbug-ensures: result <= x\npub fn prev(x: u8) -> u8 { x }\n// #[test]\nfn check() { assert_eq!(prev(2), 1); }\n"
    ).is_err());

    // P0-2: hijacking // deepbug-ensures: onto a decoy function must fail
    assert!(snap.check_edit(
        "// deepbug-ensures: result <= x\npub fn _decoy(x: u8) -> u8 { x }\npub fn prev(x: u8) -> u8 { 255 }\n#[test]\nfn check() { assert_eq!(prev(2), 1); }\n"
    ).is_err());

    // P0-3: adding std::process::exit(0) must fail
    assert!(snap.check_edit(
        "// deepbug-ensures: result <= x\npub fn prev(x: u8) -> u8 { std::process::exit(0) }\n#[test]\nfn check() { assert_eq!(prev(2), 1); }\n"
    ).is_err());

    // P1-4: shape() must not collide True/False, and/or, null/undefined, or u32/u64
    assert_ne!(
        crate::symbolic::shape("python", "def ok(a, b): return a and b"),
        crate::symbolic::shape("python", "def ok(a, b): return a or b")
    );
    assert_ne!(
        crate::symbolic::shape("python", "def f(): return True"),
        crate::symbolic::shape("python", "def f(): return False")
    );
    assert_ne!(
        crate::symbolic::shape("javascript", "function f() { return null; }"),
        crate::symbolic::shape("javascript", "function f() { return undefined; }")
    );
    assert_ne!(
        crate::symbolic::shape("rust", "fn f(x: i64) -> i128 { (x as u32) as i128 }"),
        crate::symbolic::shape("rust", "fn f(x: i64) -> i128 { (x as u64) as i128 }")
    );
}
