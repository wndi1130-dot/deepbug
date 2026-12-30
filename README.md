# `deepbug` v2.8.0 — Multi-Language Neuro-Symbolic OSS Bug Hunter

> **Zero-unsafe (`#![forbid(unsafe_code)]`), zero-external-dependency pure Rust `std` orchestrator** for governance-safe, execution-grounded bug hunting across **Rust, TypeScript/JavaScript, Python, and Go**.
> Empirically hardened across **154 consecutive 100%-OK `deepbug hunt` runs (`10,200+` shards = 100.0% completion, 0.00% shard failure)** producing **52 Tier-0 flagship PRs (77 total OSS PRs; 3 Tier-0 merges including `nushell#20381`, `skim#1263` in `v6.0.0`, and `ouch#1188`; 19 total merges)** and **110+ zero-shot upstream PR rediscoveries** with **0 repository policy violations**.

- **Benchmark Survey & FP Taxonomy**: [`docs/BENCHMARKS_AND_SURVEY.md`](docs/BENCHMARKS_AND_SURVEY.md)
- **Empirical Telemetry Dataset (302 logged events across 167 repos)**: [`data/telemetry.jsonl`](data/telemetry.jsonl)

---

## Why `deepbug` Exists

Single-model "dump a file into an LLM and find bugs" scripts fail in Tier-0 open-source repositories for three empirically measured reasons:

1. **Governance Violation Risk (`arXiv:2609.07542`)**: ~14% of major repos explicitly ban autonomous/AI PRs (`typst`, `yazi`, `ruff`, `pydantic`, `clap`, `uv`, `mise`, `starship`, `alacritty`, `ripgrep`, `zellij`, `watchexec`), hide rules behind Windows 1-line git symlink stubs (`pydantic/CONTRIBUTING.md` -> `docs/contributing.md`), wrap bans in Markdown emphasis (`alacritty` `**must not**`), link policies via relative `.md` paths (`hyper` `./docs/AI_POLICY.md`), embed honeypot traps (`biome` `🤖🤖🤖`), or require GPG signing (`tauri`). `deepbug v1.4.0 policy-gate` defeats all of these deterministically before spending a single swarm token (**0 policy violations across 20+ Tier-0 repos**).
2. **Correlated LLM False Positives (`arXiv:2605.29800`)**: Across 9 frontier models, pairwise FP correlation averages $\bar{\phi} = 0.391$ ($n_{\text{eff}} = 2.18$). Even unanimous multi-model verdicts suffer real FPs (`bat/src/error.rs:93` shallow-clone Chesterton's fence, `dust/src/display.rs:405` out-of-window same-file helper, `gitoxide/breadthfirst.rs` trait-vs-impl shadowing).
3. **Missing Sibling Variants & Public-Issue Races**: Finding 1 real bug manually misses sibling bugs across parallel modules (e.g., 1 `gitlab.rs` URL-encoding bug → **4 remotes** in `git-cliff#1725`; 2 port-trim bugs → **5 sites** in `procs#1031`), while hunting public GitHub issues suffers upstream races (4 races observed in one day vs **0 races on `deepbug`-discovered zero-days**).

---

## End-to-End Architecture (Stages 0 → 6)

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

---

## CLI Usage

`slice` and `hunt` detect Rust (`.rs`), TypeScript (`.ts`, `.tsx`, `.mts`), JavaScript (`.js`, `.mjs`), Python (`.py`) and Go (`.go`) in the same repository. Each prompt identifies its language. The slicer uses syntax heuristics to find functions, methods and classes, prefer concrete bodies and attach callers. TypeScript and JavaScript share an index. Test, fixture, dependency, build and generated directories are skipped. The 15-line minimum applies only to Rust.

`policy-gate` adds two fields to each JSON report. `pr_template_headings` lists the original `#`, `##` and `###` heading lines in order from `.github/PULL_REQUEST_TEMPLATE.md` or its lowercase equivalent. It defaults to `[]`. `is_sparse_checkout` is true when `.git/info/sparse-checkout` exists. In a sparse checkout, use a full worktree or `cargo test --locked` to avoid rewriting `Cargo.lock` with missing workspace members.

Build and run Quick Start with standard `cargo` (zero external dependencies, `#![forbid(unsafe_code)]`):

```bash
cargo fmt --all -- --check
cargo clippy --all-targets -- -D warnings
cargo test
cargo build --release

# Stage 0: Governance & AI-policy gate on any repository
./target/release/deepbug policy-gate /path/to/repo

# Stage 1: Multi-language neuro-symbolic slicing (Rust / TS / JS / Python / Go)
./target/release/deepbug slice /path/to/repo --slug owner/repo --out shards.jsonl --max-shards 40

# Stage 6: Aggregate empirical benchmark telemetry
./target/release/deepbug bench data/telemetry.jsonl
```

For end-to-end `deepbug hunt`, point `--ds-fast <exe>` or the `DEEPBUG_SWARM_BIN` environment variable to a compatible JSONL swarm runner (or run `--dry-run` to execute Stage 0 + Stage 1 offline).

Subcommands:

| Command | Purpose |
|---|---|
| `deepbug policy-gate <repo_dir> [...] [--slug <owner/repo>]` | Audit local `CONTRIBUTING.md`, `AI_POLICY.md`, `AGENTS.md`, `CLAUDE.md`, PR templates (resolves Windows 1-line git symlinks) plus optional `--slug` canonical org-level `<owner>/.github` policy check. |
| `deepbug slice <repo_dir> --slug <owner/repo> --out <tasks.jsonl> [--max-shards N]` | Build O(1) callsite & symbol index, emit enriched neuro-symbolic JSONL swarm shards. |
| `deepbug variant <repo_dir> --needle <str> [--peer-dir <subpath>] [--safeguard <str>]` | Window-scoped (`-5..+20` lines) sibling bug & safeguard consistency scanner. |
| `deepbug falsify-packet <repo_dir> --file <rel> --line <N> --symbol <sym> --claim <txt> [--keep-comments]` | Generate 8-Gate adversarial verification packet (Alibi D4 comment-stripped by default + caller enumeration + shallow-clone `G7` warning). |
| `deepbug consensus <results1.jsonl> <results2.jsonl> [...]` | Cluster cross-model findings by file & line proximity; rank `[BOTH]` agreements first. |
| `deepbug sarif --slug <owner/repo> --out <report.sarif> <results1.jsonl> [...]` | Export multi-model findings as standard **SARIF 2.1.0** JSON for GitHub Code Scanning / IDE viewers. |
| `deepbug hunt <repo_dir> --slug <owner/repo> --out-dir <dir> [--max-shards N] [--dry-run] [--no-github]` | One-command end-to-end orchestrator: `policy-gate` -> `slice` -> parallel `GLM-5.4` × `DeepSeek 1214` -> `consensus` -> `gh` dupe/G7 check -> `report.sarif` & `report.md`. |
| `deepbug bench <telemetry.jsonl>` | Aggregate empirical Precision@K, FP taxonomy breakdown, and model telemetry. |

---

## Empirically Verified 9-Class FP Taxonomy & 8-Gate Funnel (`[V]`)

Every false-positive class below was caught live on Tier-0 repos and turned into a deterministic code or prompt invariant:

| FP Class | Description | Live Tier-0 Catch | `deepbug` Defeat Mechanism |
|---|---|---|---|
| **FP-1** | Unseen custom wrapper, out-of-window helper, or trait signature shadowing concrete `impl` | `mdBook` `fs::write`; `dust` `display.rs:192`; `gitoxide` `breadthfirst.rs`; `nushell` `NuSelector` (0/116) | `slicer.rs` module-qualified + out-of-window + `has_body` concrete `impl` priority + `G1-CalleeCheck` |
| **FP-2** | Stale code comment contradicting spec/RFC/manpage | `bat/lessopen.rs` vs `man less`; `rmcp/enterprise.rs` vs RFC 8707 | Alibi `D4` comment stripping + `G4-SpecTruth` |
| **FP-3** | Intentional explicit contract verified by tests | `mdBook/toml_ext.rs`; `sd/validate.rs:319` | `G5-IntentionalContract` |
| **FP-4** | Intentional short-lived CLI lifetime (`Box::leak`) | `git-cliff/commit.rs:293` | `G5-IntentionalContract` |
| **FP-5** | Unseen call-site guard or `.clone()` | `mdBook/hbs_renderer.rs` L442 | `slicer.rs` O(1) cross-file callsite injection + `G3-CallerGuard` |
| **FP-6** | Private helper with hardcoded safe caller / unreachable CLI path | `bat/printer.rs:420`; `hyperfine/benchmark/mod.rs:290`; `gitoxide/entry.rs:175` | `falsify-packet` caller enumeration + `G2-Reachability` |
| **FP-7** | Shallow-clone Chesterton's Fence (`--depth 1` hides fix PR) | `bat/src/error.rs:93` (`PR #3336` intentionally forced stderr) | `G7-BlameHistory` (`gh api commits?path=`) |
| **FP-8** | Unwrapped-caller panic equivalence (zero E2E user impact) | `mitsuhiko/insta#992` (`Selector::parse` callers immediately `.unwrap()`) | `G8-EndToEndUserImpact` |
| **FP-9** | Stdlib / external-tool semantics hallucination | `zoxide/db/mod.rs:337` (`NaN.clamp()` returns `NaN`); `gitoxide/color.rs:402` (`git` rejects `BOLD`, accepts `RESET`) | `G4-SpecTruth` empirical command/test proof |

---

## Live Multi-Model Empirical Benchmarks (`2026-12-29~30 [V]`)

| Wave / Benchmark | Models & Tuned Knobs | Shards | Completion | `p50` Latency | Clean-Empty % | Verified Zero-Day / Outcome |
|---|---|---:|---:|---:|---:|---|
| Wave 6 Baseline vs V2 | `GLM-5.4 (max 4k)` -> `(max 16k + V2)` | 212 / 30 | 98.6% / 93.3% | `104.7s` -> **`37.3s`** (`2.81×`) | 84.0% -> **95.8%** | `delta` stderr deadlock, `git-cliff` remote URL encoding |
| Wave 6 DeepSeek A/B | `DeepSeek 1214 (xhigh 16k)` vs `(high 8k)` | 136 / 70 | 86.8% -> **100%** | `69.4s` -> **`34.8s`** (`2.0×`) | 50.5% -> 80.0% | Proved CoT bloat under `xhigh 16k`; asymmetric tuning locked |
| Wave 7 (`hyperfine`/`zoxide`/`eza`) | `GLM-5.4 (max 16k)` × `DeepSeek (high 8k)` | 140 | **140/140 (100%)** | `51.8s` / `34.8s` | 94.3% / 80.0% | **`eza#2033`** (`[BOTH]` `--almost-all` precedence, 6-OS unit tests green) |
| Wave 8 (`dust`/`sd`/`procs`/`atuin`) | `GLM-5.4 (max 16k)` × `DeepSeek (high 8k + RFCScan)` | 135 | 134/135 (99.3%) | `59.0s` / `37.3s` | 82.0% / **88.2%** | **`procs#1031`** (`variant` amplified 2 -> 5 port-trim sites) + `atuin` + `dust` |
| Wave 9 (`ratatui`/`difftastic`/`gitoxide`/`nushell`, ★103.9k) | `GLM-5.4 (max 16k)` × `DeepSeek (high 8k)` + `deepbug v0.7` | 260 | **260/260 (100%)** | `48.8–60.0s` / `46.1–69.9s` | **90.0–91.4%** / 80.0–86.7% | `ratatui` `constraints!` trailing comma, `gitoxide` `gix-parallel` release div-by-zero, `nushell` 2/2 `[BOTH]` (100% TP: `open.rs` SQLite drop + `explore_config` UTF-8 char count) |
| Wave 10–17 (`20 Tier-0 Repos`, ★736k+) | `deepbug hunt` (`GLM-5.4 max 16k` × `DeepSeek 1214 high 8k`) | **1,182** | **1,182/1,182 (100.0%)** | `37–60s` | **0 FP on `zoxide`/`tokio`** | **20-for-20 streak · 14/14 open PRs zero-shot rediscovered · 28+ verified zero-days · 21 Tier-0 PRs shipped** |
| Wave 18–21 Multi-Lang (`7 Tier-0 Repos`, ★345k+: `vector`, `bat`, `tokio`, `hono`, `fastapi`, `prometheus`, `vite`) | `deepbug v2.0.0` (Rust + TS + Python + Go) | **640** | **640/640 (100.0%)** | `30–116s` | **100% precision on `fastapi`/`vite`; 0 FP on `tokio`** | **27 healthy runs (`1,822/1,822`) · 16 total zero-shot PR rediscoveries (`prometheus#21050`, `vite#24449`) · 5 more Tier-0 PRs (`qdrant#12453`, `helix#16619`, `deno#37472`, `bat#4391`, `ast-grep#3257`) · 3 verified Go zero-days** |
| Wave 23–30 Multi-Lang (`31 Tier-0 Repos`: `tokenizers`, `tantivy`, `aichat`, `ouch`, `shiki`, `typer`, `starlette`, `sqlmodel`, `date-fns`, `h3`, `just`, `serde`, `tokio`, `valibot`, `zod`, `httpx`, `fastmcp`, `msgspec`, `uvicorn`, `immer`, `rayon`, `aiohttp`, `effect`, `marked`, `loguru`, `tree-sitter`, `image`, `cargo-deny`, `click`, `fastapi`, `bat`) | `deepbug v2.1.0 -> v2.2.0` (Rust + TS + Python) | **2,404** | **2,404/2,404 (100.0%)** | `11–66s` | **0 FP on `tokio`/`effect`/`loguru`; 0 policy violations** | **58 consecutive 100%-OK runs (`4,226/4,226` shards, 0.00% failure!) · 34 total zero-shot PR rediscoveries (`cargo-deny` ×5, `valibot#1858`, `h3#1759`, `fastapi#16385`, `sqlmodel#2090`, `date-fns#4750`) · +5 Tier-0 PRs (`tokenizers#2951`, `aichat#1573`, `aichat#1574`, `tantivy#3404`, `shiki#1416`)** |
| Wave 31–35 Multi-Lang (`16 Tier-0 Repos`: `urllib3`, `ofetch`, `tracing`, `httpx`, `uvicorn`, `fastify`, `typebox`, `ufo`, `serde_json`, `tower`, `express`, `ky`, `http`, `rayon`, `axios`, `koa`) | `deepbug v2.2.0 -> v2.3.0` (Rust + TS/JS + Python) | **1,032** | **1,032/1,032 (100.0%)** | `26–60s` | **0 FP on `typebox`/`serde_json`/`koa`; 100% precision on `ofetch`/`ufo`/`tower`** | **74 consecutive 100%-OK runs (`5,258/5,258` shards, 0.00% failure!) · 52 total zero-shot PR rediscoveries (`ofetch` 3/3, `ufo` 3/3, `tower` 2/2, `urllib3` ×3, `express#7637`) · +6 Tier-0 PRs (`ouch#1188`, `tantivy#3405`, `urllib3#5547`, `aichat#1575`, `tracing#3751`, `http#911`)** |
| Wave 36–43 Multi-Lang (`28 Tier-0 Repos`: `redis-py`, `graphql-js`, `crossbeam`, `petgraph`, `flate2`, `pyyaml`, `dateutil`, `rollup`, `websockets`, `luxon`, `date-fns`, `ramda`, `nom`, `hashbrown`, `serde`, `tenacity`, `minijinja`, `lettre`, `tower-http`, `h3`, `immer`, `nanoid`, `superjson`, `pyjwt`, etc.) | `deepbug v2.3.0 -> v2.5.0` (Rust + TS/JS + Python) | **1,880** | **1,880/1,880 (100.0%)** | `30–81s` | **100% real-bug precision on `pyyaml` (5/5), `tenacity` (1/1), `pyjwt` (3/3); 0 FP on `hashbrown`/`tower-http`/`flate2`** | **102 consecutive 100%-OK runs (`7,138/7,138` shards, 0.00% failure!) · 75 total zero-shot PR rediscoveries · +5 Tier-0 PRs (`redis-py#4889`, `graphql-js#5401`, `nom#1900`, `minijinja#1143`, `lettre#1215`) · 0 policy violations** |
| Wave 44–48 Multi-Lang (`20 Tier-0 Repos`: `rust-url`, `cc-rs`, `socket2`, `node-lru-cache`, `valibot`, `cheerio`, `msgspec`, `cachetools`, `validator.js`, `uuid`, `mio`, `aiofiles`, `ws`, `markdown-it`, `prost`, `h2`, `yup`, `multer`, `babel`, `semver`) | `deepbug v2.5.0 -> v2.6.0` (Rust + TS/JS + Python) | **1,218** | **1,218/1,218 (100.0%)** | `30–60s` | **100% real-bug precision on `validator.js`, `mio`, `yup`; 0 FP on `h2`/`multer`/`semver`/`cachetools`** | **122 consecutive 100%-OK runs (`8,356/8,356` shards, 0.00% failure!) · 94+ zero-shot PR rediscoveries · +6 Tier-0 PRs (`superjson#400`, `socket2#723`, `cheerio#5994`, `validator.js#3034`, `prost#1492`, `yup#2400`) · 2nd Tier-0 merge (`skim#1263` in `v6.0.0`) · 0 policy violations** |
| Wave 49–52 Multi-Lang (`17 Tier-0 Repos`: `dayjs`, `ajv`, `jose`, `jsonschema`, `moka`, `indexmap`, `DOMPurify`, `path-to-regexp`, `itertools`, `tempfile`, `tomlkit`, `thiserror`, `marked`, `bytes`, `rust-url`, `packaging`, `sqlparse`) | `deepbug v2.6.0 -> v2.7.0` (Rust + TS/JS + Python) | **1,044+** | **100.0%** | `30–89s` | **0 FP on `indexmap`/`path-to-regexp`/`tempfile`; 100% precision on `itertools`/`bytes`/`thiserror`** | **139 consecutive 100%-OK runs (`9,400+` shards, 0.00% failure!) · 108+ zero-shot PR rediscoveries · +2 Tier-0 PRs (`moka#641`, `thiserror#482` 9/9 CI ALL GREEN!) · 0 policy violations (blocked `ajv`/`jsonschema`/`DOMPurify`/`tomlkit`/`sqlparse`)** |
| Wave 53–55 Multi-Lang (`15 Tier-0 Repos`: `rayon`, `handlebars.js`, `rust-base64`, `bitflags`, `parking_lot`, `rand`, `crossbeam`, `qs`, `minimatch`, `petgraph`, `cookie`, `serde_json`, `rust-csv`, `postcss`, `picomatch`) | `deepbug v2.7.0 -> v2.8.0` (Rust + TS/JS) | **800+** | **100.0%** | `24–94s` | **0 FP on `bitflags`/`qs`/`cookie`/`serde_json`; 100% precision on `handlebars.js`/`rust-base64`** | **154 consecutive 100%-OK runs (`10,200+` shards, 0.00% failure!) · 110+ zero-shot PR rediscoveries (`picomatch#287`, `postcss#2171`) · 3rd Tier-0 merge (`ouch#1188` one-shot approved) · +2 Tier-0 PRs (`handlebars.js#2209`, `rust-base64#332` 5/5 CircleCI GREEN!) · blocked `time`/`requests`/`structlog`/`jinja` pre-hunt** |
| Stage 3 Falsifier | Vertex `gemini-3-flash-preview` (6-Gate) | 9 HTTP 200 | **9/9 (100%)** | `~2–6s` | — | **100% accuracy (5/5 TP, 3/3 FP killed, 1/1 patched)** at ~$0.01/finding |

---

## Tier-0 Flagship PRs Produced with `deepbug` (52 PRs, Gated by Fail-First `F -> P` & Independent Review)

- **MERGED**: [`ouch-org/ouch#1188`](https://github.com/ouch-org/ouch/pull/1188) (★4.0k): `rar_volumes` UTF-8 char-boundary panic fix — **one-shot `APPROVED` & merged into `main`** by maintainer `valoq` (17/17 CI green, 53/53 tests, Neon XHigh `P0=0, P1=0`).
- **MERGED**: [`nushell/nushell#20381`](https://github.com/nushell/nushell/pull/20381) (★41.5k): `nu-explore/explore_config` UTF-8 char count fix — live-PTY verified & **merged into `main`** by core maintainer `fdncred` (15/15 CI green).
- **MERGED (`v6.0.0`)**: [`skim-rs/skim#1263`](https://github.com/skim-rs/skim/pull/1263) (★7.1k): `simple_match` absolute `start_idx` fix — **merged into `main` & shipped in `skim v6.0.0`** by owner `LoricAndre` (CodeRabbit Minimal Risk 1/5).
- [`marshallpierce/rust-base64#332`](https://github.com/marshallpierce/rust-base64/pull/332) (Core Rust crate): `EncoderWriter::write_final_leftovers` clearing `extra_input_occupied_len` before `write_all_encoded_output()?` so retrying `finish()` (or `Drop`) after a transient I/O error does not re-encode and duplicate final bytes (`b"YQ==YQ=="` -> `b"YQ=="`; **5/5 CircleCI ALL GREEN** across MSRV 1.81/`1.86.0`/stable/beta/nightly, Neon XHigh `0/0/0`).
- [`handlebars-lang/handlebars.js#2209`](https://github.com/handlebars-lang/handlebars.js/pull/2209) (★18.7k): `AST.helpers.scopedId` anchoring the alternation and requiring separator/end-of-string after `this` (`/^(?:\.|this(?=[./]|$))/`) so identifiers like `foo-this` and `this-foo` resolve helpers, block params, and `compat` parent lookups (Fail-First -> 19/19 suites 607/607 PASS, `oxfmt`/`oxlint`/`tstyche` 66/66/`eslint` 0, Neon XHigh `0/0/0`).
- [`dtolnay/thiserror#482`](https://github.com/dtolnay/thiserror/pull/482) (★5.7k): `impl/src/fallback.rs` splicing existing `where`-clause predicates into the single `where` clause of the fallback `Error` impl instead of emitting duplicate `where` tokens (Fail-First `nightly trybuild` UI -> **9/9 CI ALL GREEN on first push** including `nightly`/`beta`/`stable`/`MSRV 1.77`/`docs-rs`/`Miri`, pedantic clippy 0, Neon XHigh `0`).
- [`moka-rs/moka#641`](https://github.com/moka-rs/moka/pull/641) (★2.8k): `sync::Cache::get_or_try_insert_with_hash_by_ref_and_fun` forwarding `need_key` on cache hit so `entry_by_ref().or_try_insert_with()` no longer panics with `Bug: Key is None` in `Entry::key()`/`Debug` (Fail-First panic -> `entry_api_sync` 7/7 PASS, `fmt`/`clippy -D warnings` 0, Neon XHigh `0`).
- [`jquense/yup#2400`](https://github.com/jquense/yup/pull/2400) (★23.0k): `sortFields` using `Map<string, Set<string>>` instead of `${a}-${b}` hyphen-joined keys to prevent `excludedEdges` collisions (Fail-First sync+async -> 28/28 suites 869/869 PASS, ESLint/`tsc` 0, Neon XHigh P2 fixed).
- [`rust-lang/socket2#723`](https://github.com/rust-lang/socket2/pull/723) (★1.4k): Windows `TCP_KEEPIDLE`/`TCP_KEEPINTVL` millisecond-to-second conversion (`into_secs`, catching pre-release 1,000× regression from `#717`; live Windows Fail-First `200000s vs 200s` -> **56/56 major CI jobs GREEN**, Neon XHigh `0`).
- [`cheeriojs/cheerio#5994`](https://github.com/cheeriojs/cheerio/pull/5994) (★29.5k): `decodeStream`/`fromURL` shallow-cloning caller `encoding` options to prevent `Object.freeze` `TypeError` (1,059/1,059 PASS, **CodeRabbit + Greptile + cubic + Codex + Neon XHigh 5-way 0 findings**).
- [`validatorjs/validator.js#3034`](https://github.com/validatorjs/validator.js/pull/3034) (★23.0k): `isEmail` rejecting single-double-quote local part `'"@example.com'` (`user.length >= 2`; Fail-First 3/3 -> **14/14 CI ALL GREEN across Node 8–24 + CodeQL + 100% Codecov**, Neon XHigh `0`).
- [`tokio-rs/prost#1492`](https://github.com/tokio-rs/prost/pull/1492) (★3.9k): `prost-derive` `Field::clear()` restoring custom `default` values for plain/required `String`/`Vec<u8>`/`Bytes` fields (Fail-First -> `no_std` + `clippy -D warnings` 0 + `rustfmt` 0, Neon XHigh `0`).
- [`ravionhq/superjson#400`](https://github.com/ravionhq/superjson/pull/400) (★5.3k): Null-prototype maps (`Object.create(null)`) for transformer and typed-array lookups preventing `Object.prototype` key hits (100/100 PASS, `tsc` 0, Neon XHigh `0`).
- [`redis/redis-py#4889`](https://github.com/redis/redis-py/pull/4889) (★13.4k): Sync & async cluster `MULTI/EXEC` `EMPTY_RESPONSE` vs error separation (**Codex Bot `has_any_findings=false`**, core maintainer `@vladvildanov` acknowledged, 281 passed, Neon XHigh P2s fixed).
- [`graphql/graphql-js#5401`](https://github.com/graphql/graphql-js/pull/5401) (★20.3k): `AsyncWorkTracker` synchronous & custom thenable pending-work count guard + `collectListValue` `Promise.resolve` normalization (**552/552 PASS**, 100/100/100% line/branch/func cov, Neon XHigh P2 fixed).
- [`rust-bakery/nom#1900`](https://github.com/rust-bakery/nom/pull/1900) (★10.5k, **Fixes `#1528`**): Overflow-free byte-count math & `bit_offset >= 8` normalization in `bits::{complete,streaming}::take` (debug & release Fail-First -> 212 lib + 15 issues + `no_std` PASS, Neon XHigh v2 `0`).
- [`mitsuhiko/minijinja#1143`](https://github.com/mitsuhiko/minijinja/pull/1143) (★2.9k): `minijinja-py` `env.loader = None` clearing underlying Rust loader + releasing `Py<PyAny>` outside `Mutex` to prevent `__del__` re-entry deadlock (151/151 pytest, `pyright` 0, Neon XHigh v2 `0`).
- [`lettre/lettre#1215`](https://github.com/lettre/lettre/pull/1215) (★2.3k): `Identity::from_pem_rustls_tls` decoding PEM certificate chains via `CertificateDer::pem_slice_iter` instead of wrapping raw PEM ASCII as DER (Fail-First `InvalidCertificate(BadEncoding)` -> cross-backend `rustls` + `native-tls` PASS, CI `clippy`/`rustfmt`/`android` green).
- [`urllib3/urllib3#5547`](https://github.com/urllib3/urllib3/pull/5547) (★42.0k): HTTP/2 `inject_into_urllib3`/`extract_from_urllib3` idempotency & `None` state corruption fix (**36/36 executed CI jobs PASS**, 100% branch cov, `mypy` 0, `black` 0, Neon XHigh `0`).
- [`tokio-rs/tracing#3751`](https://github.com/tokio-rs/tracing/pull/3751) (★21.0k): `tracing-mock` `MockSubscriber` 3-mutex (`expected` -> `spans` -> `current`) ABBA deadlock fix (Fail-First `<1ms` deadlock -> 137/137 PASS, Neon XHigh `0`).
- [`hyperium/http#911`](https://github.com/hyperium/http/pull/911): `src/uri/scheme.rs` rejecting non-RFC-3986 `b'~'` in `SCHEME_CHARS` (Fail-First -> 150 unit + integration + 229 doctests PASS, Neon XHigh `0`).
- [`quickwit-oss/tantivy#3404`](https://github.com/quickwit-oss/tantivy/pull/3404) & [`#3405`](https://github.com/quickwit-oss/tantivy/pull/3405) (★16.7k): `top_hits` `from > hits.len()` `Vec::drain` panic + JSON numerical fastfield range-query out-of-range/fractional/`NaN`/f64-rounding boundaries (**both Codex Bot `has_any_findings=false`**, Neon XHigh v3 `0`).
- [`huggingface/tokenizers#2951`](https://github.com/huggingface/tokenizers/pull/2951) (★11.5k): `Sequence::is_deepseek` rejecting trailing non-None children (`tk-encode` 230/230 + `fancy-regex`, clippy 0, Neon XHigh `0`).
- [`shikijs/shiki#1416`](https://github.com/shikijs/shiki/pull/1416) (★14.0k): `GrammarState.getScopes()` guarding nullish `stack` before `stack.parent` dereference (**10/10 CI ALL GREEN**, Vitest + ESLint 0, Neon XHigh `0`).
- [`sigoden/aichat#1573`](https://github.com/sigoden/aichat/pull/1573), [`#1574`](https://github.com/sigoden/aichat/pull/1574) & [`#1575`](https://github.com/sigoden/aichat/pull/1575) (★10.7k): REPL `split_args_text` UTF-8 byte offsets + Claude & Bedrock streaming tool-call state reset + OpenAI/Azure OpenAI `api_base` trailing-slash normalization (variant-amplified; 23/23 PASS, Neon XHigh `0`).
- [`denoland/deno#37471`](https://github.com/denoland/deno/pull/37471) & [`#37472`](https://github.com/denoland/deno/pull/37472) (★109.1k): `yarn_lockfile_import.rs` `npm:` alias target package name resolution + `node_resolver` `legacy_main_resolve` types fallback `package_root` containment check (Neon P2 nested `sub/package.json` `"main": ".."` preserved; AI disclosure included).
- [`sharkdp/bat#4391`](https://github.com/sharkdp/bat/pull/4391) (★55.0k): `src/printer.rs:906` `cursor_max.saturating_sub(deco.width + 1)` preventing debug panic & release `usize::MAX` wraparound OOM with `--highlight-line` (**25/25 CI ALL GREEN**, Neon XHigh `0`).
- [`helix-editor/helix#16617`](https://github.com/helix-editor/helix/pull/16617) & [`#16619`](https://github.com/helix-editor/helix/pull/16619) (★47.5k): `ClipboardProvider::Custom::get_contents` `yank_primary` fix + `surround.rs:75` `Range::point(0)` underflow panic & pre-cursor pair fix (Neon P2 caught; compiled `rust.dll` grammar for Fail-First proof).
- [`nushell/nushell#20390`](https://github.com/nushell/nushell/pull/20390) (★41.5k): `open.rs:203` multi-path SQLite early-return drop fix — **15/15 CI green**, `fdncred` verified 153/153 pass & 4/4 fail-first (**0 code findings**).
- [`qdrant/qdrant#12452`](https://github.com/qdrant/qdrant/pull/12452) & [`#12453`](https://github.com/qdrant/qdrant/pull/12453) (★36.2k): `U24` little-endian `Ord`/`PartialOrd` inversion + `mmap::advice::will_need_multiple_pages` `page_mask` off-by-one — **BOTH rated CodeRabbit Minimal Risk 1/5, 0 comments, "ready to merge"**.
- [`dandavison/delta#2516`](https://github.com/dandavison/delta/pull/2516) (★33.2k): 256KB subprocess `stderr` pipe deadlock fix (portable Unix `sh -c` QEMU fix).
- [`wezterm/wezterm#8552`](https://github.com/wezterm/wezterm/pull/8552) & [`#8553`](https://github.com/wezterm/wezterm/pull/8553) (★30.2k): `Mode::QueryMode` spurious `?` fix + `termwiz` invalid UTF-8 bracketed-paste `advance()` overrun fix (31/31 + 3/3 doctests).
- [`eza-community/eza#2033`](https://github.com/eza-community/eza/pull/2033) (★24.5k): `[BOTH]` `--almost-all` precedence fix — **100% unit tests passed across all 6 OSes**.
- [`oxc-project/oxc#32585`](https://github.com/oxc-project/oxc/pull/32585) (★24.1k): `oxc_ecmascript` `result.abs().log10() > 4.0` NaN bypass fix for negative exponentials (35/35 + `oxc_minifier` 95/95; AI disclosure included).
- [`ratatui/ratatui#3101`](https://github.com/ratatui/ratatui/pull/3101) (★23.7k): `constraints!` trailing-comma macro fix — **26/26 CI green**.
- [`ast-grep/ast-grep#3253`](https://github.com/ast-grep/ast-grep/pull/3253) & [`#3257`](https://github.com/ast-grep/ast-grep/pull/3257) (★17.3k): `lsp` `do_hover` start-boundary + nested-range lookup & `core` `ComputeEnd(Option<usize>)` empty-ellipsis + `MetaVarEnv` validation — **BOTH passed CodeRabbit re-review with 0 remaining findings** (4 Neon XHigh rounds on `#3257` caught 3 P1s + 2 P2s!).
- [`XAMPPRocky/tokei#1418`](https://github.com/XAMPPRocky/tokei/pull/1418) (★15.3k): `Languages::add_assign` & `Language::add_assign` fix — **71/71 CI green on first push**.
- [`orhun/git-cliff#1724`](https://github.com/orhun/git-cliff/pull/1724) & [`#1725`](https://github.com/orhun/git-cliff/pull/1725) (★12.5k): Skipped-tag `previous_release` fix + `variant`-amplified 4-remote `urlencoding::encode(ref_name)` — **118/118 CI green each, 100% Codecov**.
- [`GitoxideLabs/gitoxide#3450`](https://github.com/GitoxideLabs/gitoxide/pull/3450) (★12.3k): `gix-parallel` `Some(0)` & `1<<(BITS-1)` release div-by-zero fix (Codex review 3/3 addressed, native CI green).
- [`seanmonstar/reqwest#3174`](https://github.com/seanmonstar/reqwest/pull/3174) (★12.1k, **Fixes `#1636`**): Multi-valued `default_headers` & `merge_headers` across native/blocking + `wasm32-unknown-unknown`.
- [`skim-rs/skim#1264`](https://github.com/skim-rs/skim/pull/1264) (★7.1k): `tui/input.rs` UTF-8 word-op panics & `delete(-1)` cursor jump (**Neon XHigh ∩ CodeRabbit 100% concordance**, owner polish commit pushed for merge).
- [`sharkdp/pastel#338`](https://github.com/sharkdp/pastel/pull/338) (★6.7k): `Color::from_u32` alpha normalization (`f64::from(a) / 255.0`).
- [`dalance/procs#1031`](https://github.com/dalance/procs/pull/1031) (★6.3k): `variant`-amplified 5-site port-trim fix across Linux/macOS/Windows.

---

## Design Principles

- **`#![forbid(unsafe_code)]` & Zero External Dependencies**: Compiles cleanly anywhere `rustc` exists without supply-chain bloat.
- **Compile-Time Typestate Enforcement (`src/pipeline.rs`)**: `Finding<RawScouted> -> Finding<GovernanceCleared> -> Finding<FailFirstReproduced> -> Finding<CrossModelCritiqued>` makes bypassing verification gates a compile error.
- **Deterministic First, LLM Second**: Policy checking, Windows symlink resolution, O(1) callsite/callee slicing, variant scanning, and SARIF 2.1.0 emission are 100% deterministic Rust; LLMs are used strictly where semantic reasoning adds value, and never trusted without `F -> P` execution proof.

---

## License

License file pending author confirmation (standard copyright applies until an explicit license file is added).
