# `deepbug` — Deterministic Verification Contract (`verify.md`)

Run these commands after every change; all gates must exit `0` before commit or release.

```bash
cargo fmt --all -- --check
cargo clippy --all-targets -- -D warnings
cargo test
cargo build --release
```

## Smoke & Hygiene Verification
```bash
./target/release/deepbug --version
./target/release/deepbug doctor
./target/release/deepbug prove .
./target/release/deepbug entropy . --top 10
./target/release/deepbug calibrate --signals "glm-5.4:1:9,deepseek:1:8" --formal proven
./target/release/deepbug policy-gate .
./target/release/deepbug bench data/telemetry.jsonl
```

## Release Invariants
- Zero `unsafe` code (`#![forbid(unsafe_code)]`), zero external crate dependencies in `Cargo.toml`.
- Every bug fix or new gate adds a Fail-First regression test (`F -> P`).
- Zero leaked local paths, secrets, or personal identifiers in `src/`, `docs/`, `data/`, or generated reports.
- Independent review gate passes with `P0 = 0` and `P1 = 0`.
