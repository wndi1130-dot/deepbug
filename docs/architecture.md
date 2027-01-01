# How deepbug works

Moved from the README (v3.0.0, with the v2.8.0 material kept below). In v3.0.0 the `deepbug` binary covers Stages 0 to 6 itself: it can call open-weight models directly, run the 8-gate falsifier, and check a fix with `verify-loop`. Two things stay with you: `verify-loop` runs the patch command you give it rather than writing the fix, and the independent diff review in Stage 5 is still a human (or separate agent) step.

## Why `deepbug` Exists

Single-model "dump a file into an LLM and find bugs" scripts fail in Tier-0 open-source repositories for three empirically measured reasons:

1. **Governance Violation Risk (`arXiv:2609.07542`)**: ~14% of major repos explicitly ban autonomous/AI PRs (`typst`, `yazi`, `ruff`, `pydantic`, `clap`, `uv`, `mise`, `starship`, `alacritty`, `ripgrep`, `zellij`, `watchexec`), hide rules behind Windows 1-line git symlink stubs (`pydantic/CONTRIBUTING.md` -> `docs/contributing.md`), wrap bans in Markdown emphasis (`alacritty` `**must not**`), link policies via relative `.md` paths (`hyper` `./docs/AI_POLICY.md`), embed honeypot traps (`biome` `🤖🤖🤖`), or require GPG signing (`tauri`). `deepbug v1.4.0 policy-gate` defeats all of these deterministically before spending a single swarm token (**0 policy violations across 20+ Tier-0 repos**).
2. **Correlated LLM False Positives (`arXiv:2605.29800`)**: Across 9 frontier models, pairwise FP correlation averages $\bar{\phi} = 0.391$ ($n_{\text{eff}} = 2.18$). Even unanimous multi-model verdicts suffer real FPs (`bat/src/error.rs:93` shallow-clone Chesterton's fence, `dust/src/display.rs:405` out-of-window same-file helper, `gitoxide/breadthfirst.rs` trait-vs-impl shadowing).
3. **Missing Sibling Variants & Public-Issue Races**: Finding 1 real bug manually misses sibling bugs across parallel modules (e.g., 1 `gitlab.rs` URL-encoding bug → **4 remotes** in `git-cliff#1725`; 2 port-trim bugs → **5 sites** in `procs#1031`), while hunting public GitHub issues suffers upstream races (4 races observed in one day vs **0 races on `deepbug`-discovered zero-days**).

## End-to-End Architecture (Stages 0 -> 6, v3.0.0)

From the v3.0.0 README:

```text
Stage 0: `deepbug policy-gate`
         Windows symlink stubs + Markdown emphasis/link normalization + 1-hop policy crawler
         + org-level `<owner>/.github` & `<owner>/organization` scan + auto-close bot detector
         + joint multi-clause unmaintained guard -> HARD_BLOCKED / HUMAN_DESC_ONLY aborts at 0 tokens
   │
Stage 1: `deepbug slice`
         Multi-language (Rust / TS / JS / Python / Go) O(1) callsite & callee index
         + cross-language import-alias resolution + concrete `impl` body priority
         + `SECURITY.md`/`PRODUCT.md`/`verify.md` threat-model injection + SZZ git hotspots
   │
Stage 2: `deepbug hunt` (Native Open-Weight Swarm OR `--ds-fast`)
         Calibrated asymmetric open-weight ensemble (e.g. GLM-5 max 16k ∩ DeepSeek high 8k / Qwen3-Coder)
         + `<think>` stripping + JSON repair + crash-safe `--resume` -> `deepbug consensus`
   │
Stage 2.5: `deepbug variant` (Window-scoped `-5..+20` sibling-bug & safeguard scanner)
   │
Stage 3: `deepbug falsify` (Automated 8-Gate Funnel G0..G8 + Alibi D4 comment stripping)
         Cross-family `1 NO = KILL` verifier + `G7-BlameHistory` + `--state all` dupe-PR check
   │
Stage 4: `deepbug verify-loop` (Immutable SHA-256 Fail-First `F -> P` Anti-Cheat Loop)
         Locks repro test + config hashes -> proves F -> verifies honest P -> bounded retry stop
   │
Stage 5: Evidence Artifacts & Independent Review
         Zero-noise `report.sarif` (SARIF 2.1.0) + `report.html` + `report.md` + `decision_trail.tsv`
   │
Stage 6: `deepbug bench` & `deepbug ablate`
         Open-weight leaderboard (`--markdown`/`--json`) + reproducible `--raw` vs `v3` ablation
```

Notes checked against the v3.0.0 source (commit `6326b5e`):

- There is no `--resume` flag. `hunt` always calls the native swarm with resume on, so re-running into the same `--out-dir` skips shards that already have a complete result line (`src/hunt.rs`, `src/provider.rs` `load_completed_ids_crash_safe`).
- "Zero-noise" SARIF means `KILLED_FP` candidates are dropped. `CONFIRMED_BUG` is written as `DEEPBUG-CONFIRMED` (level `error`); `NEEDS_REVIEW` and any candidates past the falsifier limit stay in as `DEEPBUG-CONSENSUS` warnings (`src/hunt.rs` `falsified_to_sarif`). Without `--falsify`, every consensus candidate goes into the SARIF.
- Inside `hunt --falsify`, the verifier is the second model when one is set, otherwise the primary model, with `max_tokens` capped at 2048 and the top 10 candidates checked.
- `falsify --deterministic-only` (and `falsify` with no provider) runs only `G0` path containment; everything that passes is marked `NEEDS_REVIEW`.
- Slicer contract injection reads `SECURITY.md`, `docs/SECURITY.md`, `PRODUCT.md`, `docs/PRODUCT.md`, `DESIGN.md` and `verify.md` and clips each excerpt to a character budget (`src/slicer.rs`). `slice --no-contracts` turns it off.

## What's New in `v3.0.0` (Autonomous + Open-Weight-First)

Moved verbatim from the v3.0.0 README:

1. **Native OpenAI-Compatible Open-Weight Engine (`src/provider.rs`)**:
   - Works out-of-the-box with **Ollama (`127.0.0.1:11434`), vLLM (`8000`), SGLang (`30000`), DeepSeek API, Zhipu GLM, OpenRouter, Together, Fireworks, Groq, OpenAI, and custom `--base-url`** — plus 100% backward compatibility with `--ds-fast` / `DEEPBUG_SWARM_BIN`.
   - **Pure-Rust HTTP/1.1 (`http://`)** with `Transfer-Encoding: chunked` decoding & `100 Continue` handling; **stdin-config `curl` (`https://`)** so API keys never appear in `ps`/argv.
   - **Open-Weight Output Hardening**: strips `<think>`/`<thought>`/`<reasoning>` & `<｜DSML｜>` blocks, unwraps markdown fences, removes trailing commas, handles `reasoning_content` fallback, normalizes confidence (`0.9` -> `9`, `"8"` -> `8`), retries `429`/`5xx`/transport failures with deterministic worker jitter, and supports crash-safe `--resume` JSONL.
2. **Automated Stage 3 8-Gate Alibi-D4 Falsifier (`deepbug falsify`, `src/falsify.rs`)**:
   - Deterministic `G0` repo-contained file existence check (kills hallucinated/traversal paths with 0 tokens) + Alibi-D4 comment-stripped 8-Gate cross-family verification (`1 NO = KILL`), filtering `KILLED_FP` out of `report.sarif` automatically.
3. **Nomos-Inspired Immutable Fail-First (`F -> P`) Verification Loop (`deepbug verify-loop`, `src/autopilot.rs`)**:
   - Pure-Rust FIPS 180-4 **SHA-256** locks both the Fail-First reproduction test AND project build/test configs (`Cargo.toml`, `pytest.ini`, `conftest.py`, `package.json`, `verify.md`), rejects shell injection / `--skip` / `--no-run` flags, scans `git diff` for cheat tokens (`#[ignore]`, `.skip(`, `pytest.mark.skip`, `assert!(true)`), blocks zero-test silent passes, and halts after **2 consecutive identical failure signatures** (`@poteto` bounded-loop invariant).
4. **Repo Threat-Model & Durable Contract Injection (`src/slicer.rs`)**:
   - Automatically injects compact, `canon_root`-confined excerpts of `SECURITY.md`, `PRODUCT.md`, `DESIGN.md`, and `verify.md` into Stage 1 shards (`@bcherny` Tip #8) so open-weight scouts respect the repository's actual threat model.
5. **Standout Visibility (`report.html`, `decision_trail.tsv`, `deepbug bench`, `deepbug ablate`, `action.yml`)**:
   - **Self-contained editorial HTML evidence dashboard (`report.html`)**: zero external CDN/JS, inline SVG Stage 0->5 funnel, filterable candidate cards, 1-click **"Copy as Issue / PR Comment"**, and embedded **`decision_trail.tsv`** audit log (`/show-me-your-work`).
   - **Drop-in Advisory GitHub Action (`action.yml`)**: 5-line CI workflow producing SARIF 2.1.0 + `report.html` + `decision_trail.tsv`.

The full list of configs `verify-loop` hashes is longer than item 3 says: `Cargo.toml`, `.cargo/config.toml`, `package.json`, `vitest.config.ts`, `vitest.config.js`, `jest.config.js`, `jest.config.ts`, `pyproject.toml`, `pytest.ini`, `conftest.py`, `go.mod` and `verify.md`, whichever exist (`src/autopilot.rs` `detect_verify_profile`). `--max-iters` is clamped to 1..5.

## Earlier Stage Diagram (v2.8.0)

Kept because it lists the Stage 0 and Stage 1 details the v3.0.0 diagram shortens. Stages 4 and 5 here describe the v2.8.0 workflow, when patching and review were outside the tool.

```text
Stage 0: `deepbug policy-gate` (v2.8.0)
         Windows `\\?\` verbatim-safe relative & git-symlink stub resolver + Markdown emphasis/link normalization (`*`, `` ` ``, `[`, `]`)
         + 1-hop relative & root-relative `.md`/`.mdx` policy link crawler (`canon_root`-bounded)
         + org-level `<owner>/.github` & `<owner>/organization` community health policy scan via canonical slug
         + sparse-checkout remote `docs/CONTRIBUTING.md` fallback + external-PR openness check (`gh api`)
         + undocumented anti-automation auto-close bot detector (`check_autoclose_bot` via closed unmerged PR labels)
         + clause/word-boundary-scoped unmaintained & end-of-maintenance repo guard + `ai_policy_file_unmatched` advisory hint
         + anti-honeypot / vouch / human-attestation / auto-close / human-opened / signed-commit / `pr_template_headings` / `test_hints` extractor
         -> HARD_BLOCKED / HUMAN_DESC_ONLY aborts before spending a single token
   │
Stage 1: `deepbug slice` (v2.8.0: cross-language import-alias resolution with Python backslash continuations & TS `type as as` + `ScopeTracker` multiline-string & generic anonymous `class<T>` + O(1) inverted callsite index + concrete `impl` body prioritization + demo/sandbox/benchmark exclusion)
         Repo-wide symbol index + bare-call import-alias resolution (Python `from ... import a as b`, TS/JS `import { a as b }` skipping type-only imports, Rust brace-grouped `use ... as b`)
         + module-qualified & out-of-window same-file callee injection + cross-file caller sites + SZZ git-log hotspot signals + RFCScan `disproof_attempt`
   │
Stage 2: Asymmetric Multi-Model Cloud Swarm (`deepbug hunt` -> pluggable JSONL swarm runner via `DEEPBUG_SWARM_BIN` / `--ds-fast`)
         `GLM-5.4 (effort=max, max_tokens=16384)` ∩ `DeepSeek 1214 (effort=high, max_tokens=8192)`
         -> `deepbug consensus` ranks `[BOTH]` cross-model matches first
   │
Stage 2.5: `deepbug variant` (Trail-of-Bits Variant Analysis, window-scoped -5..+20 lines)
         Dual signal: `guarded >= 1 && unguarded >= 1` => sibling multiplier (4x-5x impact)
                      `guarded == 0 && unguarded >= 50` => strong FP-1 red flag (callee guard)
   │
Stage 3: `deepbug falsify-packet` (8-Gate Funnel G1..G8 + Alibi D4 comment stripping)
         Cross-model adversarial falsifier (Gemini 3 Flash 6-Gate: 9/9 = 100% @ ~$0.01/bug)
         + canonical `nameWithOwner` slug resolution + TS `snake_case`/`camelCase` dupe expansion
         + per-candidate `--state all` (`[OPEN]`/`[CLOSED]`/`[MERGED]`) `gh` PR deduplication + `G7-BlameHistory`
   │
Stage 4: Execution-Grounded Patch Loop (Compile-Time Typestate `pipeline.rs`)
         Fail-first reproduction (`F -> P`) -> surgical minimal fix -> tests + clippy + fmt
   │
Stage 5: Independent Diff Review Gate + SARIF 2.1.0 Export
         High-reasoning independent diff review (P0=0 & P1=0) + `deepbug sarif` (SARIF 2.1.0)
   │
Stage 6: `deepbug bench` (`telemetry.jsonl` -> Precision, FP Taxonomy, Latency, Merge Rate)
```

The legacy `ds-fast` path in v3.0.0 still runs `glm-5.4` (max_tokens 16384) and `flash` (max_tokens 8192) side by side, as in this diagram (`src/hunt.rs`).

## Design Principles

- **`#![forbid(unsafe_code)]` & Zero External Dependencies**: Compiles cleanly anywhere `rustc` exists without supply-chain bloat.
- **Compile-Time Typestate Enforcement (`src/pipeline.rs`)**: `Candidate<RawScouted> -> Candidate<GovernanceCleared> -> Candidate<FailFirstReproduced> -> Candidate<CrossModelCritiqued>` makes bypassing verification gates a compile error.
- **Deterministic First, LLM Second**: Policy checking, Windows symlink resolution, O(1) callsite/callee slicing, variant scanning, and SARIF 2.1.0 emission are 100% deterministic Rust; LLMs are used strictly where semantic reasoning adds value, and never trusted without `F -> P` execution proof.

The durable contracts for v3.0.0 are [`PRODUCT.md`](PRODUCT.md), [`SECURITY.md`](SECURITY.md) and [`verify.md`](../verify.md).
