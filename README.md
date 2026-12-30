<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/brand/hero-dark.svg">
  <img src=".github/brand/hero-light.svg" alt="deepbug. Slice a repo, keep only the bugs that hold up. A code base is cut into many shards, each gate lets fewer through, and one verified shard stays lit in amber." width="100%">
</picture>

# deepbug

[![CI](https://github.com/wndi1130-dot/deepbug/actions/workflows/ci.yml/badge.svg)](https://github.com/wndi1130-dot/deepbug/actions/workflows/ci.yml)

English · [한국어](README.ko.md)

If you ask one language model to "find bugs in this file", you get a pile of confident guesses. And a lot of open-source projects don't want automated pull requests in the first place. I built deepbug to hunt bugs in other people's repositories with open-weight models, keeping both problems in mind. It reads the project's contribution rules first, cuts the code into small pieces that carry their callers and callees, and sends them to one or two models, either on your machine through Ollama or over any OpenAI-compatible API. Then it tries to knock down every candidate before you see it, and once you have a fix it checks that your test failed before the patch and passes after it.

[How it works](docs/architecture.md) · [CLI reference](docs/cli.md) · [Results log](docs/results.md) · [Tool survey](docs/BENCHMARKS_AND_SURVEY.md)

## At a glance

- One binary written against the Rust standard library only. There are no crates in `Cargo.toml`, and `unsafe` code is forbidden at the crate level.
- Reads Rust, TypeScript, JavaScript, Python and Go in the same repository.
- Calls the models itself. Presets cover Ollama, vLLM and SGLang running locally, plus DeepSeek, Zhipu GLM, OpenRouter, Together, Fireworks, Groq and OpenAI; `--base-url` takes any other OpenAI-compatible server. HTTPS requests go through your system `curl` with the API key passed on stdin, so it never shows up in the process list.
- Writes SARIF 2.1.0 (the format GitHub code scanning and many editors read), a Markdown report, a single-file HTML report that loads nothing from the network, and a `decision_trail.tsv` log of every step.
- CI runs format, Clippy, 62 unit tests and a smoke run of the release binary on Ubuntu and Windows.

## What I've measured

On 2026-12-30 I ran `deepbug ablate` on deepbug's own code: the same model (DeepSeek-1214) on the same 8 shards, once with a plain single-file prompt and once with deepbug's shards.

| Prompt | Shards with no findings | Findings | Median time per shard |
|---|---:|---:|---:|
| Plain prompt (`--raw`) | 1 of 8 | 14 | 54.2 s |
| deepbug v3.0.0 | 8 of 8 | 0 | 35.4 s |

That's a single run on a small codebase I know well, so treat it as a hint rather than a false-positive rate. In the same self-test, GLM-5.4 found a real bug in deepbug's `src/provider.rs`: when `curl` timed out it still reported HTTP status `000`, and the retry was skipped. It's fixed now, with a regression test.

My hunting runs are logged in [`data/telemetry.jsonl`](data/telemetry.jsonl) (308 events across 170 repositories, swarm runs numbered up to 157). Three pull requests were merged in large projects: [nushell#20381](https://github.com/nushell/nushell/pull/20381), [skim#1263](https://github.com/skim-rs/skim/pull/1263) and [ouch#1188](https://github.com/ouch-org/ouch/pull/1188). My total PR and merge counts are in the [results log](docs/results.md), next to a table of which ones the log can back up.

## Get started

You need Rust 1.85 or later (edition 2024). HTTPS providers need `curl` on your `PATH`. The GitHub CLI `gh` is optional; with it, the policy check also reads the owner's organization-wide rules and recent PRs, and `hunt` searches for existing PRs that might already cover the top candidates.

```bash
git clone https://github.com/wndi1130-dot/deepbug
cd deepbug
cargo build --release

# Check git, gh, curl, toolchains, a local Ollama and API keys (key values are never printed)
./target/release/deepbug doctor .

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

There's also a GitHub Action (`uses: wndi1130-dot/deepbug@v3.0.0`). Its inputs and an example workflow are in the [CLI reference](docs/cli.md#github-action), along with all 13 subcommands and the provider presets.

## How it works

1. `policy-gate` reads `CONTRIBUTING.md`, `AI_POLICY.md`, `AGENTS.md`, PR templates and the policy pages they link to. If the project bans automated or AI-written PRs, or says it's no longer maintained, the run stops with `HARD_BLOCKED` or `HUMAN_DESC_ONLY` before any model is called.
2. `slice` builds a symbol index and gives each function its callers and callees, so the model can see a guard that lives in another file. It follows renamed imports in Python, TS/JS and Rust. It also adds short excerpts of the target's `SECURITY.md`, `PRODUCT.md`, `DESIGN.md` and `verify.md`, so the model knows what that project counts as a bug.
3. `hunt` sends the shards to one or two models in parallel, strips `<think>` blocks and repairs broken JSON in the answers. `consensus` puts the findings both models agree on at the top. If a run dies, running it again into the same folder skips the shards that already finished.
4. `falsify` first drops any candidate that points at a file that doesn't exist or sits outside the repository, without calling a model. The rest go to a model (the second one, if you have two) with code comments stripped and the callers attached, and it answers eight questions about the claim. One "no" kills the candidate, and killed candidates are left out of `report.sarif`.
5. `verify-loop` records SHA-256 hashes of your repro test and the project's test configs, then confirms the test fails. It runs your patch command and checks that the test now passes, that tests actually ran, that the locked files didn't change, and that the diff didn't add `skip` or `ignore` markers. If the same failure comes back twice in a row, it stops.
6. Someone still reviews the diff before it goes upstream. deepbug doesn't open pull requests.

The full stage diagram and the nine kinds of false positive behind the eight questions are in [How it works](docs/architecture.md) and the [results log](docs/results.md).

## Limits

- If you don't pass `--provider` or `--base-url`, `hunt` and `ablate` fall back to an external `ds-fast` runner that isn't in this repository. Its model names (`glm-5.4`, `flash`) match my setup.
- With a single model, the falsifier is that same model checking its own findings. Checking across model families needs `--model-b`; the `openrouter` and `together` presets add a second model by default.
- Inside `hunt`, the falsifier looks at the top 10 candidates. Candidates it can't decide on, and any past the top 10, stay in the SARIF as warnings. `falsify --deterministic-only` runs only the file check.
- `verify-loop` doesn't write fixes. Its commands run without a shell, so `|`, `&&` and `;` are rejected. Put longer steps in a script.
- Functions are found with syntax heuristics, not a real parser for each language. The 15-line minimum for a shard applies only to Rust.
- The policy gate reads files and, with `gh`, GitHub metadata. It can miss rules written somewhere else, so read the project's contribution guide yourself.
- The GitHub Action builds deepbug from source on every run, and it doesn't upload the SARIF or fail the job when it finds something.
- In a sparse checkout, run tests with `cargo test --locked` or use a full worktree. Otherwise `Cargo.lock` can be rewritten with workspace members missing.

## More

- [How it works](docs/architecture.md): why the tool exists, the stage diagram, what changed in 3.0.0 and the design principles
- [CLI reference](docs/cli.md): every subcommand and flag, provider presets, output files and the GitHub Action
- [Results log](docs/results.md): the ablation, benchmark waves, the false-positive taxonomy and the list of upstream PRs
- [Tool survey](docs/BENCHMARKS_AND_SURVEY.md): comparison with other bug-hunting tools and research
- Contracts the project holds itself to: [`docs/PRODUCT.md`](docs/PRODUCT.md), [`docs/SECURITY.md`](docs/SECURITY.md), [`verify.md`](verify.md)

## License

No license has been chosen yet. Until a license file is added, standard copyright applies.

<sub>Made by [Gwijebi](https://wndi1130-dot.github.io/).</sub>
