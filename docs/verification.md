# deepbug 5.0 verification

## Proof boundary

| Entry point | Evidence | Limit |
|---|---|---|
| `proof::analyze_files` | Legacy typestate, constructor, helper and caller summaries merged with `symbolic::prove_sources` | The count is over supported sites in indexed production sources. Zero findings do not establish total correctness. |
| `symbolic::Program` | Concrete values plus free and tainted dependencies. Boolean assignments are held fixed through replay. Caller chains have depth 3, up to 24 callers and 256 replay steps per search. | Unsupported flows and exhausted searches remain open. Name resolution is conservative for ambiguous callees. |
| `symbolic::rx` | Construct an AST, synthesize a string, and run both the original and grouped matcher with the host's implicit anchors | Limited regex dialect. A rejected matcher must finish within its work budget. Ambiguous intent is open. |
| `symbolic::laws` | Recheck both collision tuples, trace the specific URL argument through callers, compare escaped peers and replay NaN consumers | A naked IEEE NaN propagation is an observation. Tuple checks require independent inputs. URL peers are grouped by directory, language and component type. |
| `symbolic::math_lift` | Compute a bounded SSA trace, branch conditions, typed input edges and return-path disjunctions | Calls are uninterpreted. Loops and unmodelled effects produce UNKNOWN. |
| `lean_bridge` | Generate closed obligations or universal Nat theorems. Include a SHA-256 of the exact emitted file, version, raw streams and exit. | Kernel acceptance is about the stated model. Connecting an arbitrary source program to that model remains a separate obligation. |
| `solve` | Compare actual executions in private temporary repository copies. Only trusted tests, labelled answers, executable properties, formal evidence and distinct candidate outputs affect selection. | One editable source per request. A scratch directory is not an OS security boundary. Use external isolation for untrusted compilers, projects and programs. |

## Lean

```text
deepbug lean-verify . --json
deepbug lean-verify spec.json --emit replay.lean --timeout-ms 300000
lean -j1 replay.lean
```

Use a new output path for `--emit`. No user-supplied Lean, tactics or command lines are accepted in a spec.

```json
{"obligations":[
  {"invariant":"x >= d -> x - d + d = x"},
  {"invariant":"max(x,4)-4+4 = max(x,4)"},
  {"law":"collision"},
  {"law":"length-prefix"}
]}
```

Natural-number variables are universally quantified. The grammar supports `+ - * / %`, `min`, `max`, comparisons and implication chains. Subtraction on Nat saturates. A Rust `// deepbug-ensures: result <= x` annotation immediately before a straight-line unsigned expression function also generates the intermediate machine bounds, no-wrap and divisor conditions. For example, replacing `x.saturating_sub(1)` with `x - 1` introduces a separate `x >= 1` goal. The host word size is used for `usize`. A standalone `// deepbug-invariant: ...` or `# deepbug-law: ...` declares an independent mathematical assertion.

The built-in models are `collision`, `length-prefix`, `path-prefix`, `bounds`, `nan-order`, `overwrite`, `idempotence`, `lift` and `pass-at-two`. A successful counterexample theorem yields PROVEN and blocks repair. A successful safety theorem yields DISCHARGED. A failed batch certifies nothing. A failing tactic alone does not refute its goal. Missing Lean and an empty batch are reported explicitly and cannot satisfy a requested repair gate.

## S* repair

```text
deepbug slice . --math-lift --out tasks.jsonl
deepbug solve --dry-run --candidates 3 --max-rounds 1 --json
deepbug solve . --file src/lib.rs --task "Preserve the public API" --check "cargo test" --mock candidates.json --out proposed.rs --json
deepbug solve . --file main.rs --build "rustc main.rs -o program.exe" --run "./program.exe" --cases cases.json --mock candidates.json --lean --json
```

A candidate file is an array of objects with `source` and optional `inputs`. For iterative replay use `{"rounds":[[{"source":"...","inputs":["x"]}],[{"source":"..."}]]}`. With an explicit endpoint select `--provider custom --base-url URL --model ID --api-key-env ENV` or a configured provider preset. Select `--ds-fast PATH --model ID` for the JSONL adapter. HTTPS inherits the existing provider's system curl requirement. No endpoint is needed for mock replay. A target-free dry run executes a Rust magnitude example. Local rewrites on user targets are limited to supported arithmetic shapes.

```json
[
  {"input":"  x  ","expected":"x"},
  {"input":"a","property":"idempotent"},
  {"input":"  a","property":"equal","other":"a"},
  {"input":"a:b|c","property":"distinct","other":"a|b:c"},
  {"input":"é"}
]
```

Inputs and stdout are exact UTF-8, including trailing newlines. `--domain` accepts comma-separated `i64,float,text,path,pair,alias,state` or `all`. The alias protocol uses a heap array and indexing arguments. The pinned driver must materialize sharing. Idempotence feeds the first stdout back to the program. An independent `--oracle CMD` can label raw probes. All slots see the same union of probes, including earlier rounds. Unlabelled ties block acceptance. Code shapes are deduplicated before voting. Consensus cannot override an expected value or replace a trusted test.

The verifier never applies a patch in place. It pins the fixture files, configuration, candidate bytes, inline tests and external test/spec inputs with SHA-256. It rejects symbolic links, test edits, new test/configuration files and known skip directives. Inputs up to 64 MiB and 8192 files are supported. Build outputs and dependency caches such as `target` and `node_modules` are excluded. Checks run without a shell. The timeout owns the direct child and does not provide a process-tree sandbox. Run generated code inside an appropriate external sandbox. At most eight slots and sixteen repairs after initial synthesis are allowed. A new `--out` file is written only for a verified winner.

## Reproduction

```text
cargo fmt --all -- --check
cargo clippy --all-targets -- -D warnings
cargo test
cargo build --release
.\target\release\deepbug.exe prove . --json
.\target\release\deepbug.exe lean-verify . --json
```

A strict lift follows only if an oracle resolves a nonempty subset of residual errors without introducing new ones. For residual error rate `e`, even an ideal repair gives `0 ≤ lift ≤ e`. The bound excludes a uniform positive guarantee as `e` tends to zero.
