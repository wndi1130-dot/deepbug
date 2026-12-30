# `deepbug` — Product Contract (`PRODUCT.md`)

## Mission
Make **open-weight coding models** (DeepSeek, GLM, Qwen3-Coder, Kimi, Ollama, vLLM, OpenRouter) find real, indisputable, execution-verified bugs in production repositories with **near-zero false positives and zero governance violations** — packaged as a **zero-unsafe (`#![forbid(unsafe_code)]`), zero-external-dependency, single-binary Rust CLI**.

## Non-Goals (Explicitly Sacrificed)
- **No blind auto-PR spam**: `deepbug` NEVER submits pull requests automatically to repositories that disallow AI/automated PRs (`HARD_BLOCKED` / `HUMAN_DESC_ONLY`) or without human review.
- **No heavy runtime dependencies**: No Python virtualenv, Node runtime, Docker daemon, or external Rust crate tree required to build or execute `deepbug`.
- **No unverified prose reports**: Every promoted defect must survive deterministic slicing, cross-family consensus, 8-Gate Alibi-D4 falsification, and immutable-test Fail-First (`F -> P`) verification.

## Core User Workflows (Composable Unix Building Blocks)
1. **1-Second Preflight (`deepbug doctor`)**: Inspect local toolchains, `git`/`gh`/`curl`, local Ollama, and open-weight API keys; print an immediately runnable command.
2. **Governance Gate (`deepbug policy-gate`)**: Deterministically audit repo + org AI policies, symlinks, sparse checkouts, and auto-close bots before spending a single LLM token.
3. **Neuro-Symbolic Slicing (`deepbug slice`)**: Build O(1) cross-file symbol/callee/callsite indexes across Rust, TypeScript/JavaScript, Python, and Go, injecting repo threat models (`SECURITY.md`, `PRODUCT.md`, `verify.md`) and SZZ git hotspots.
4. **Open-Weight Native Swarm Hunt (`deepbug hunt`)**: Run calibrated single- or dual-family open-weight ensembles via native OpenAI-compatible HTTP (`ollama`, `vllm`, `deepseek`, `glm`, `openrouter`, custom `--base-url`) OR pluggable `--ds-fast`, with `<think>` stripping and deterministic JSON repair.
5. **Automated 8-Gate Falsification (`deepbug falsify`)**: Eliminate correlated LLM false positives (`FP-1`..`FP-9`) via local deterministic checks + comment-stripped Alibi-D4 cross-family falsification (`1 NO = KILL`).
6. **Autonomous Verification Loop (`deepbug verify-loop` / `deepbug autopilot`)**: Enforce **immutable Fail-First (`F -> P`) reproduction tests** (anti-cheating checksum + assertion-count + skip/ignore lock), bounded retries with identical-failure early stop, variant sibling sweep, and append-only `decision_trail.tsv`.
7. **Reproducible Proof & Visibility (`deepbug ablate`, `deepbug bench`, `report.html`, `report.sarif`, `action.yml`)**: Prove open-weight lift via blinded raw-vs-scaffolded ablation, leaderboard telemetry, SARIF 2.1.0, self-contained HTML dashboards, and a drop-in GitHub Action.
