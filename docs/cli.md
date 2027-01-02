# CLI reference

Moved from the README (updated for v5.0.0; earlier notes from v2.6.0–v3.0.0 are kept). Run `deepbug --help` for the built-in usage text.

## Commands

| Command | Purpose |
|---|---|
| `deepbug doctor [<repo_dir>]` | Zero-write preflight checking `git`/`gh`/`curl`/toolchains, local Ollama, API env vars, and `verify.md`. |
| `deepbug prove <path> [--json]` | Zero-token closed-world symbolic prover (`15 ProofLaw` variants / `12 symbolic::Law` rules + concrete RME witnesses). |
| `deepbug lean-verify <path> [--json] [--emit <file>]` | Export and verify standalone Lean 4.35 (`Init`-only, zero `sorry`, zero `Lean.ofReduceBool`) proof certificates. |
| `deepbug solve [OPTIONS] [--dry-run]` | Fail-first neuro-symbolic synthesis loop with Hoare `∂P` boundary extraction, SHA-256 oracle lock, and anti-cheat guard. |
| `deepbug entropy <repo_dir> [--top N] [--json]` | Dual-entropy hotspot ranker (structural Shannon entropy + peer-guard Bernoulli Jensen-Shannon divergence). |
| `deepbug calibrate --signals <m:v:c,...> [--formal proven\|discharged\|neutral]` | Correlated Kish Bayesian EVOI posterior calibration across model families and formal oracles. |
| `deepbug policy-gate <repo_dir> [...] [--slug <owner/repo>]` | Deterministic Stage-0 AI/PR governance gate (local + org-level + auto-close bots). |
| `deepbug slice <repo_dir> --slug <o/r> --out <tasks.jsonl> [--max-shards N] [--raw]` | Generate neuro-symbolic shards (or `--raw` baseline shards for ablation). |
| `deepbug hunt <repo_dir> --slug <o/r> --out-dir <dir> [--provider ...] [--model ...] [--model-b ...] [--falsify]` | End-to-end Stages 0->5 orchestrator producing `policy.json`, `consensus.json`, `falsified.json`, `report.sarif`, `report.html`, `report.md`, `decision_trail.tsv`. |
| `deepbug falsify <repo_dir> --consensus <file> --out <falsified.json> [--provider ...] [--deterministic-only]` | Run Stage 3 automated 8-Gate Alibi-D4 adversarial falsifier (`1 NO = KILL`). |
| `deepbug verify-loop <repo_dir> --repro-test <path> --test-cmd <cmd> [--patch-cmd <cmd>] [--full-suite <cmd>]` | Enforce immutable SHA-256 Fail-First (`F -> P`) verification with anti-cheating & identical-failure stop. |
| `deepbug ablate <repo_dir> --slug <o/r> --out-dir <dir> [--provider ...] [--model ...] [--dry-run]` | Reproducible blinded `--raw` vs `deepbug v3` open-weight lift benchmark (`ablation.json` + `ablation.md`). |
| `deepbug variant <repo_dir> --needle <str> [--peer-dir <subpath>] [--safeguard <str>]` | Window-scoped (`-5..+20` lines) sibling bug & safeguard consistency scanner. |
| `deepbug falsify-packet <repo_dir> --file <rel> --line <N> --symbol <sym> --claim <txt>` | Build a single standalone 8-Gate Alibi-D4 prompt packet JSON. |
| `deepbug consensus <r1.jsonl> [<r2.jsonl> ...]` | Intersect cross-model findings (with automatic `<think>`/JSON repair); rank `[BOTH]` first. |
| `deepbug sarif --slug <o/r> --out <report.sarif> <r1.jsonl> [...]` | Export multi-model findings as standard **SARIF 2.1.0**. |
| `deepbug bench <telemetry.jsonl> [--markdown \| --json]` | Aggregate empirical open-weight wave leaderboard, FP taxonomy kills, and PR metrics. |
| `deepbug trail <decision_trail.tsv>` | Render a human-readable summary of an autonomous run's append-only decision trail. |

## Full flags (from `deepbug --help`)

```text
deepbug doctor [<repo_dir>]
deepbug policy-gate <repo_dir> [<repo_dir2> ...] [--slug <owner/repo>]
deepbug slice <repo_dir> --slug <owner/repo> --out <tasks.jsonl> [--max-shards N] [--raw] [--no-contracts]
deepbug hunt <repo_dir> --slug <owner/repo> --out-dir <dir> [OPTIONS]
    [--provider ollama|vllm|sglang|deepseek|glm|openrouter|together|fireworks|groq|openai|custom|ds-fast]
    [--base-url <url>] [--model <id>] [--model-b <id2>] [--api-key-env <ENV>]
    [--max-shards N] [--max-tokens N] [--concurrency N] [--timeout S]
    [--ds-fast <exe>] [--falsify] [--falsify-model <id>] [--raw] [--dry-run] [--no-github] [--no-html]
deepbug falsify <repo_dir> (--consensus <consensus.json> | --results <r1.jsonl> [...]) --out <falsified.json>
    [--provider ...] [--base-url <url>] [--model <id>] [--api-key-env <ENV>] [--ds-fast <exe>]
    [--deterministic-only] [--max-candidates N] [--keep-comments] [--trail <decision_trail.tsv>]
deepbug verify-loop <repo_dir> --repro-test <rel_path> --test-cmd <cmd>
    [--patch-cmd <cmd>] [--full-suite <cmd>] [--max-iters N] [--trail <decision_trail.tsv>]
deepbug ablate <repo_dir> --slug <owner/repo> --out-dir <dir> [--max-shards N]
    [--provider ...] [--base-url <url>] [--model <id>] [--ds-fast <exe>] [--dry-run]
deepbug variant <repo_dir> --needle <str> [--peer-dir <subpath>] [--safeguard <str>]
deepbug falsify-packet <repo_dir> --file <rel_path> --line <N> --symbol <name> --claim <text> [--keep-comments]
deepbug consensus <results1.jsonl> [<results2.jsonl> ...]
deepbug sarif --slug <owner/repo> --out <report.sarif> <results1.jsonl> [<results2.jsonl> ...]
deepbug bench <telemetry.jsonl> [--markdown | --json]
deepbug trail <decision_trail.tsv>
```

`ablate` also accepts `--api-key-env`, which the help text leaves out.

Defaults worth knowing (from `src/main.rs`):

| Command | Default |
|---|---|
| `slice` | `--max-shards 30`, `--out tasks.jsonl`, contract injection on |
| `hunt` | `--max-shards 35`, `--out-dir deepbug_out`, `--timeout 300`, HTML report on, GitHub checks on |
| `hunt`, `ablate` with no `--provider` and no `--base-url` | external `ds-fast` runner (`DEEPBUG_SWARM_BIN`, else `ds-fast` / `ds-fast.exe` on `PATH`) |
| `falsify` with no provider | `G0`-only deterministic mode, same as `--deterministic-only` |
| `falsify` | `--max-candidates 10`, comments stripped |
| `verify-loop` | `--max-iters 3`, clamped to 1..5 |
| `ablate` | `--max-shards 12`, `--out-dir deepbug_ablate` |

`hunt --model-b` adds a second model. If you pass neither `--model` nor `--model-b`, presets that define a second model turn it on by themselves (`openrouter`, `together`). `--falsify-model` implies `--falsify`.

`verify-loop` exits 0 only when the locked repro test passes after the patch. Its `--test-cmd`, `--patch-cmd` and `--full-suite` strings are split and run without a shell. `;`, `&&`, `||`, `|`, backticks and `$(` are rejected, and so are `--skip`, `--no-run` and `--collect-only`. The repro test must contain at least one assertion and must fail before patching.

## Provider presets

From `PRESETS` in `src/provider.rs`. `--base-url` overrides the URL; `--provider custom` needs it.

| `--provider` | Endpoint | Default model | Second model | Key variable |
|---|---|---|---|---|
| `ollama` | `http://127.0.0.1:11434/v1/chat/completions` | `qwen3-coder:30b` | none | none |
| `vllm` | `http://127.0.0.1:8000/v1/chat/completions` | `Qwen/Qwen3-Coder-30B-A3B-Instruct` | none | `OPENAI_API_KEY` |
| `sglang` | `http://127.0.0.1:30000/v1/chat/completions` | `deepseek-ai/DeepSeek-V3` | none | `OPENAI_API_KEY` |
| `deepseek` | `https://api.deepseek.com/v1/chat/completions` | `deepseek-chat` | none | `DEEPSEEK_API_KEY` |
| `glm` | `https://open.bigmodel.cn/api/paas/v4/chat/completions` | `glm-5` | none | `ZHIPU_API_KEY` |
| `openrouter` | `https://openrouter.ai/api/v1/chat/completions` | `deepseek/deepseek-chat` | `qwen/qwen3-coder` | `OPENROUTER_API_KEY` |
| `together` | `https://api.together.xyz/v1/chat/completions` | `deepseek-ai/DeepSeek-V3` | `Qwen/Qwen3-Coder-480B-A35B-Instruct-FP8` | `TOGETHER_API_KEY` |
| `fireworks` | `https://api.fireworks.ai/inference/v1/chat/completions` | `accounts/fireworks/models/deepseek-v3` | none | `FIREWORKS_API_KEY` |
| `groq` | `https://api.groq.com/openai/v1/chat/completions` | `qwen/qwen3-32b` | none | `GROQ_API_KEY` |
| `openai` | `https://api.openai.com/v1/chat/completions` | `gpt-4.1-mini` | none | `OPENAI_API_KEY` |

`http://` endpoints use a built-in HTTP/1.1 client. `https://` endpoints spawn the system `curl` (`curl.exe` on Windows) and pass the `Authorization` header through `--config -` on stdin, so `curl` has to be installed. Requests that come back `408`, `429`, `500`, `502`, `503` or `504`, or fail in transport, are retried with backoff.

## `hunt` output files

Written to `--out-dir`:

- `policy.json`: Stage 0 report. If the repo is `HARD_BLOCKED` or `HUMAN_DESC_ONLY`, the run stops here with status `aborted_by_policy`.
- `shards.jsonl` and per-model `<model>_results.jsonl` (legacy runner: `glm54_results.jsonl`, `deepseek_results.jsonl`)
- `consensus.json`
- `falsified.json` (only with `--falsify`)
- `report.sarif`, `report.md`, `report.html` (skip HTML with `--no-html`)
- `decision_trail.tsv`: tab-separated, one row per decision (`ts_unix`, `stage`, `decision`, `why`, `evidence`, `result`, `latency_ms`). Read it with `deepbug trail`.

With `--dry-run`, `hunt` stops after Stage 1 and prints `dry_run_ok` with the shard counts.

## GitHub Action

Example workflow (v5.0.0):

```yaml
- uses: wndi1130-dot/deepbug@v5.0.0
  with:
    provider: openrouter
    model: deepseek/deepseek-chat
    model-b: qwen/qwen3-coder
    max-shards: 20
    falsify: 'true'
  env:
    OPENROUTER_API_KEY: ${{ secrets.OPENROUTER_API_KEY }}
```

What `action.yml` does: builds `deepbug` from source with `cargo build --release`, then runs `hunt` with `--no-github`. Inputs are `repo-dir` (`.`), `slug` (defaults to `GITHUB_REPOSITORY`), `provider` (`openrouter`), `base-url`, `model`, `model-b`, `max-shards` (`20`), `falsify` (`true`), `dry-run` (`false`) and `out-dir` (`deepbug_out`). Outputs are the paths `sarif-file`, `html-report` and `decision-trail`. The action doesn't upload the SARIF to code scanning; add `github/codeql-action/upload-sarif` yourself if you want that.

## Languages and the slicer (v2.6.0 notes)

`slice` and `hunt` detect Rust (`.rs`), TypeScript (`.ts`, `.tsx`, `.mts`), JavaScript (`.js`, `.mjs`), Python (`.py`) and Go (`.go`) in the same repository. Each prompt identifies its language. The slicer uses syntax heuristics to find functions, methods and classes, prefer concrete bodies and attach callers. TypeScript and JavaScript share an index. Test, fixture, dependency, build and generated directories are skipped. The 15-line minimum applies only to Rust.

`policy-gate` adds two fields to each JSON report. `pr_template_headings` lists the original `#`, `##` and `###` heading lines in order from `.github/PULL_REQUEST_TEMPLATE.md` or its lowercase equivalent. It defaults to `[]`. `is_sparse_checkout` is true when `.git/info/sparse-checkout` exists. In a sparse checkout, use a full worktree or `cargo test --locked` to avoid rewriting `Cargo.lock` with missing workspace members.

## Build and verify

From [`verify.md`](../verify.md):

```bash
cargo fmt --all -- --check
cargo clippy --all-targets -- -D warnings
cargo test
cargo build --release

./target/release/deepbug --version
./target/release/deepbug doctor
./target/release/deepbug policy-gate .
./target/release/deepbug bench data/telemetry.jsonl
```

CI (`.github/workflows/ci.yml`) runs the same four checks on `ubuntu-latest` and `windows-latest`, then a smoke run of `doctor`, `policy-gate`, `ablate --dry-run` and `bench` (text and `--markdown`).

## Earlier subcommand table (v2.6.0 to v2.8.0)

Kept for reference. In v3.0.0, `hunt` no longer needs an external runner; see the provider presets above.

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
