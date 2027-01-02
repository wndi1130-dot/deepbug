<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/brand/hero-dark.svg">
  <img src=".github/brand/hero-light.svg" alt="deepbug. Slice a repo, keep only the bugs that hold up. A code base is cut into many shards, each gate lets fewer through, and one verified shard stays lit in amber." width="100%">
</picture>

# deepbug

[![CI](https://github.com/wndi1130-dot/deepbug/actions/workflows/ci.yml/badge.svg)](https://github.com/wndi1130-dot/deepbug/actions/workflows/ci.yml)

English · [한국어](README.ko.md)

If you ask one language model to "find bugs in this file", you get a pile of confident guesses. And a lot of open-source projects don't want automated pull requests in the first place. I built deepbug to hunt bugs in other people's repositories with open-weight models and pure-Rust formal proofs, keeping both problems in mind. It reads the project's contribution rules first, runs a zero-token formal prover (`deepbug prove`, `<5ms` per RME witness) and dual-entropy hotspot ranker (`deepbug entropy`), cuts code into shards with callers and callees, and calibrates multi-model signals with correlated Kish Bayesian EVOI (`deepbug calibrate`). Then it tries to knock down every remaining candidate with comment-stripped Alibi-D4 falsification before you see it, and once you have a fix it checks that your test failed before the patch and passes after it.

[How it works](docs/architecture.md) · [CLI reference](docs/cli.md) · [Results log](docs/results.md) · [Tool survey](docs/BENCHMARKS_AND_SURVEY.md)

## At a glance

- One binary written against the Rust standard library only. There are no crates in `Cargo.toml`, and `unsafe` code is forbidden at the crate level (`#![forbid(unsafe_code)]`).
- Reads Rust, TypeScript, JavaScript, Python and Go in the same repository.
- **v5.0.0 Closed-World Symbolic Prover (`deepbug prove`) & Lean 4.35 Kernel Bridge (`deepbug lean-verify`)**: 15 `ProofLaw` variants (12 `symbolic::Law` rules, typestate laws, shallow-mutation escape, and `HelperInvariantDischarge`) checked by path-sensitive symbolic replay + `<5ms` concrete RME witness verification at zero LLM token cost, exportable to standalone Lean 4.35 (`Init`-only, zero `sorry`, zero `Lean.ofReduceBool`) proof certificates.
- **v5.0.0 Fail-First Neuro-Symbolic Synthesis Loop (`deepbug solve`)**: Hoare strongest-postcondition boundary extraction (`∂P`), pinned-SHA256 oracle execution, multi-model consensus, and AST/token anti-cheat filtering (blocking `sys.exit`, `os._exit`, dynamic `getattr`/`[][k]`, and config/hook tampering).
- **Dual-Entropy Hotspot Ranking (`deepbug entropy`) & Correlated Kish Bayesian EVOI (`deepbug calibrate`)**: ranks shards by structural Shannon entropy + 2-state Bernoulli peer-group Jensen-Shannon divergence, discounts correlated LLM families while treating deterministic formal proofs as orthogonal (`φ = 0.0` in the Kish matrix; empirically measured `φ = -0.169` vs DeepSeek on `DeepBugBench-24`), and enforces Alibi-D4 comment-stripped verification.
- Calls open-weight and frontier models directly. Presets cover Ollama, vLLM and SGLang running locally, plus DeepSeek, Zhipu GLM, OpenRouter, Together, Fireworks, Groq and OpenAI; `--base-url` takes any other OpenAI-compatible server. HTTPS requests go through your system `curl` with the API key passed on stdin, so it never shows up in the process list.
- Writes SARIF 2.1.0 (the format GitHub code scanning and many editors read), a Markdown report, a single-file HTML report that loads nothing from the network, and a `decision_trail.tsv` log of every step.
- CI runs format, Clippy (`-D warnings`), **278 unit tests** and a smoke run of the release binary (including `prove`, `solve --dry-run`, `policy-gate`, `entropy`, `calibrate`, `ablate --dry-run`) on Ubuntu and Windows.

## What I've measured

### SHA-256 Locked Multi-Dimension Small-to-Frontier Audit (`v5.0.0`)

Every number below is recomputed by an independent zero-dependency Rust receipt auditor (`bench-audit 0.3.0`, manifest SHA-256 `9ce8eba5edaa6b77ea88feafdd6b37e32cd478284990bdde913dab43eb0ae81d`, 156 entries / 111 digest-verified files / 121 comparisons; single-run public splits unless noted):

| Dimension & Locked Benchmark | Model | Raw Baseline | With `deepbug` / Kernel Loop | Notes / Controls |
|---|---|---:|---:|---|
| **D1 · Formal Proofs** (`FrontierHard-40 Lean`, 16 items) | Gemini Helium (XHigh) | `9/16` (`56.3%`) | **`16/16` (`100.0%`)** | `24/24` full-suite tasks reject naive tactics; 0 forbidden axioms |
| **D1 · Formal Proofs** (`FrontierHard-40 Lean`, 16 items) | Gemini Neon (XHigh) | `8/16` (`50.0%`) | **`16/16` (`100.0%`)** | Solved in 2 kernel rounds; 0 forbidden axioms |
| **D1 · Formal Proofs** (`FrontierHard-40 Lean`, 16 items) | DeepSeek-Flash (high) | `0/16` (`0.0%`) | **`8/16` (`50.0%`)** | `nothink` arm stayed `0/16` (reasoning budget matters) |
| **D1 · Formal Proofs** (`Lean4-18`, 18 files) | DeepSeek-Flash | `0/18` (`0.0%`) | **`12/18` (`66.7%`)** | Decomposed hybrid; exact McNemar `p = 0.0005` (Holm-adjusted `p = 0.0542`) |
| **D2 · Systems Synthesis** (`FrontierHard-40 Systems`, 10 items) | DeepSeek-Flash (high) | `5/10` (`50.0%`) | **`9/10` (`90.0%`)** | `10/10` planted traps rejected; `522/577` hidden cases |
| **D4 · Real Repo Repair** (`ProdBugHunt-36`, 24 defects) | Gemini Helium | `12/24` (`50.0%`) | **`24/24` (`100.0%`)** | `deepbug-exec`, exact McNemar `p = 0.0005` (Holm-adjusted `p = 0.0542`), 0 regressions; raw `repo1_rust_wal` hit `DIFF_INTEGRITY_FAILED` |
| **D5 · Open-Weight Edge** (`EdgeQuantBench-30`, 20 items) | GLM-5.4 | `13/20` (`65.0%`) | **`19/20` (`95.0%`)** | `deepbug-exec`, 0 baseline regressions |
| **D5 · Open-Weight Edge** (`EdgeQuantBench-30`, 20 items) | DeepSeek-Flash | `15/20` (`75.0%`) | **`18/20` (`90.0%`)** | `deepbug-exec`, 0 baseline regressions |
| **D5 · Open-Weight Edge** (`EdgeQuantBench-30`, 20 items) | Qwen-27B FP8 | `0/20` (`0.0%`) | **`9/20` (`45.0%`)** | `M1-hygiene 8/20 -> M2-slicer 9/20` (see negative ablations below) |

**Honest Negative Ablations & Voided Runs**:
- Prose-only prompt overlays without executable/formal feedback degraded accuracy on several open-weight arms (`-4.2pp` to `-16.7pp`), and over-complex multi-step scaffolds (`M3-witness` / `M4-tournament` on Qwen-27B FP8) dropped from `9/20` back to `6/20`.
- Small 27B FP8 models remained at `0/18` on whole-file `Lean4-18` (lifting to `15/61` theorem-level with hybrid decomposition), showing that bare small models still hit reasoning ceilings on multi-lemma induction without decomposition.
- 15 historical voided run entries (9 grouped `VOIDED_RUN` warnings in `REPORT.md`) affected by runner CLI flag bugs, omitted thinking-budget configs, provider/browser outages, or incomplete responses are explicitly logged and excluded rather than omitted or scored as zero.

### SHA-256 Locked Multi-Tool & Multi-Model Benchmark (`DeepBugBench-24` + Unseen `Sealed-6`)

| Tool / Stack | `DeepBugBench-24` F1 / MCC / FPR | Unseen `Sealed-6` F1 / MCC / FPR | LLM Cost |
|---|---:|---:|---:|
| `bandit` / `oxlint` | `0.000 / 0.000 / 0.0%` | `0.000 / 0.000 / 0.0%` | `$0` |
| `cargo clippy --pedantic` | `0.400 / 0.000 / 33.3%` | `0.400 / 0.000 / 33.3%` | `$0` |
| `ruff` / `ast-grep` (best static) | `0.667 / +0.430 / 16.7%` | `0.500 / +0.447 / 0.0%` | `$0` |
| Raw `DeepSeek-1214` | `0.759 / +0.458 / 50.0%` | `0.750 / +0.447 / 66.7%` | free |
| Raw `GLM-5.4` | `0.880 / +0.753 / 16.7%` | `0.857 / +0.707 / 33.3%` | free |
| **`deepbug v4.0.0 prove` (pure Rust, 0 tokens)** | **`0.800 / +0.707 / 0.0%`** | **`0.800 / +0.707 / 0.0%`** | **`$0`** |
| **`deepbug v4.0.0` + Bayesian EVOI (`DeepSeek` / `GLM+DS`)** | **`1.000 / +1.000 / 0.0%`** | **`1.000 / +1.000 / 0.0%`** | **free** |

### Self-Dogfooding & Telemetry

On 2026-12-30 I ran `deepbug ablate` on deepbug's own code: the same model (DeepSeek-1214) on the same 8 shards, once with a plain single-file prompt and once with deepbug's shards.

| Prompt | Shards with no findings | Findings | Median time per shard |
|---|---:|---:|---:|
| Plain prompt (`--raw`) | 1 of 8 | 14 | 54.2 s |
| deepbug v3.0.0 | 8 of 8 | 0 | 35.4 s |

In v5.0.0 self-dogfooding, `deepbug prove src/` reports **`0 PROVEN / 80 DISCHARGED`** across all 45 production source files, and `deepbug lean-verify src/` returns **`KERNEL_PROVEN (gate_passed: true)`** on Lean 4.35 with only standard axioms (`propext`, `Quot.sound`). Earlier self-dogfooding caught 5 real `f64::NAN.clamp()` defects in `src/bayesian.rs` (v4.0.0, fixed with `clamp_finite` + regression tests) and a `curl` timeout HTTP `000` retry-skip bug in `src/provider.rs` (v3.0.0, fixed with a regression test).

My hunting runs are logged in [`data/telemetry.jsonl`](data/telemetry.jsonl) (309 events across 170 repositories, swarm runs numbered up to 157). Three pull requests were merged in large projects: [nushell#20381](https://github.com/nushell/nushell/pull/20381), [skim#1263](https://github.com/skim-rs/skim/pull/1263) and [ouch#1188](https://github.com/ouch-org/ouch/pull/1188). My total PR and merge counts are in the [results log](docs/results.md), next to a table of which ones the log can back up.

## Get started

You need Rust 1.85 or later (edition 2024). HTTPS providers need `curl` on your `PATH`. The GitHub CLI `gh` is optional; with it, the policy check also reads the owner's organization-wide rules and recent PRs, and `hunt` searches for existing PRs that might already cover the top candidates.

```bash
git clone https://github.com/wndi1130-dot/deepbug
cd deepbug
cargo build --release

# Check git, gh, curl, toolchains, a local Ollama and API keys (key values are never printed)
./target/release/deepbug doctor .

# 0-token pure-Rust formal prover, Lean 4.35 kernel verification & offline solve demo
./target/release/deepbug prove /path/to/repo --json
./target/release/deepbug lean-verify /path/to/repo --json
./target/release/deepbug solve --dry-run
./target/release/deepbug entropy /path/to/repo --top 15
./target/release/deepbug calibrate --signals glm-5.4:1:9,deepseek:1:8 --formal neutral

# Policy gate + slicing only: no model calls, no GitHub calls
./target/release/deepbug hunt /path/to/repo --slug owner/repo --out-dir out --dry-run --no-github

# Full run on a local Ollama model, with the falsifier
./target/release/deepbug hunt /path/to/repo --slug owner/repo --out-dir out \
  --provider ollama --model qwen3-coder:30b --falsify --no-github

# Two model families through OpenRouter
export OPENROUTER_API_KEY="sk-or-..."
./target/release/deepbug hunt /path/to/repo --slug owner/repo --out-dir out \
  --provider openrouter --model deepseek/deepseek-chat --model-b qwen/qwen3-coder --falsify
```

Open `out/report.html` to go through the candidates. When you have a failing test and a fix for one of them, `verify-loop` checks the pair:

```bash
./target/release/deepbug verify-loop /path/to/repo --repro-test tests/repro.rs \
  --test-cmd "cargo test --test repro" --patch-cmd "git apply fix.patch" --full-suite "cargo test"
```

There's also a GitHub Action (`uses: wndi1130-dot/deepbug@v5.0.0`). Its inputs and an example workflow are in the [CLI reference](docs/cli.md#github-action), along with all subcommands and provider presets.

## How it works

1. `policy-gate` reads `CONTRIBUTING.md`, `AI_POLICY.md`, `AGENTS.md`, PR templates and the policy pages they link to. If the project bans automated or AI-written PRs, or says it's no longer maintained, the run stops with `HARD_BLOCKED` or `HUMAN_DESC_ONLY` before any model is called.
2. `prove` & `entropy` run zero-token formal proof/discharge checks (`<5ms` per RME witness; 15 `ProofLaw` variants backed by 12 `symbolic::Law` rules) and rank shards by structural Shannon entropy + peer-guard Bernoulli JSD.
3. `slice` builds a symbol index and gives each function its formal proof certificates, callers, callees, and short excerpts of `SECURITY.md`, `PRODUCT.md`, `DESIGN.md` and `verify.md`.
4. `hunt` sends the shards to one or two models in parallel, strips `<think>` blocks and repairs broken JSON in the answers. `consensus` and `calibrate` combine multi-model votes with Kish correlation discounting and orthogonal formal proofs (`φ = 0.0` clamped via `max(0, φ)`).
5. `falsify` drops hallucinated paths and formally discharged candidates at 0 tokens, then runs comment-stripped Alibi-D4 adversarial verification on high-entropy uncertain candidates. One "no" kills the candidate, and killed candidates are left out of `report.sarif`.
6. `verify-loop` records SHA-256 hashes of your repro test and the project's test configs, confirms fail-first (`F -> P`), checks that tests actually ran and that the diff didn't add `skip` or `ignore` markers.
7. Someone still reviews the diff before it goes upstream. deepbug doesn't open pull requests.

The full stage diagram and the nine kinds of false positive behind the eight questions are in [How it works](docs/architecture.md) and the [results log](docs/results.md).

## Limits

- If you don't pass `--provider` or `--base-url`, `hunt` and `ablate` fall back to an external `ds-fast` runner that isn't in this repository. Its model names (`glm-5.4`, `flash`) match my setup.
- With a single model, the falsifier is that same model checking its own findings. Checking across model families needs `--model-b`; the `openrouter` and `together` presets add a second model by default only when you omit `--model`.
- Inside `hunt`, the falsifier looks at the top 10 candidates. Candidates it can't decide on, and any past the top 10, stay in the SARIF as warnings.
- `verify-loop` doesn't write fixes. Its commands run without a shell, so `|`, `&&` and `;` are rejected. Put longer steps in a script.
- Functions are found with syntax heuristics, not a full compiler frontend for each language.
- The policy gate reads files and, with `gh`, GitHub metadata. It can miss rules written somewhere else, so read the project's contribution guide yourself.
- The GitHub Action builds deepbug from source on every run, and it doesn't upload the SARIF or fail the job when it finds something.
- In a sparse checkout, run tests with `cargo test --locked` or use a full worktree. Otherwise `Cargo.lock` can be rewritten with workspace members missing.

## More

- [How it works](docs/architecture.md): why the tool exists, the stage diagram and the design principles
- [CLI reference](docs/cli.md): every subcommand and flag, provider presets, output files and the GitHub Action
- [Results log](docs/results.md): the ablation, benchmark waves, the false-positive taxonomy and the list of upstream PRs
- [Tool survey](docs/BENCHMARKS_AND_SURVEY.md): comparison with other bug-hunting tools and research
- Contracts the project holds itself to: [`docs/PRODUCT.md`](docs/PRODUCT.md), [`docs/SECURITY.md`](docs/SECURITY.md), [`verify.md`](verify.md)

## License

No license has been chosen yet. Until a license file is added, standard copyright applies.

<sub>Made by [Gwijebi](https://wndi1130-dot.github.io/).</sub>
