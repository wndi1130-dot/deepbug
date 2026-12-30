# `deepbug` — Security & Threat Model (`SECURITY.md`)

## Scope & Trust Boundaries
`deepbug` is a defensive static-analysis, verification, and bug-hunting orchestrator run by developers and CI pipelines against repositories they inspect or maintain.

### Trusted Inputs
- Local CLI flags and environment variables provided by the operator.
- The compiled `deepbug` binary (`#![forbid(unsafe_code)]`, zero third-party Rust crates).

### Untrusted Inputs (Adversarial Assumption)
- **Target repository files**: `CONTRIBUTING.md`, `AGENTS.md`, `SECURITY.md`, source files, symlinks, and git commit messages may contain prompt-injection attempts, path-traversal links (`../../etc/passwd`), malformed UTF-8, or oversized files.
- **LLM responses**: Open-weight or frontier model outputs may contain markdown fences, `<think>` blocks, invalid JSON, hallucinated file paths (`../../../secret`), or attempts to weaken/delete failing tests.

## Mandatory Security Invariants
1. **Path Containment (`canon_root`)**: All policy link crawling, contract loading, candidate file checks, and test-guard paths MUST stay strictly inside the canonicalized `repo_dir`. Path traversal or symlink escapes outside `repo_dir` are rejected deterministically.
2. **Zero Secret Exposure in Process Args (`ps` / `/proc`)**: API keys (`DEEPSEEK_API_KEY`, `OPENROUTER_API_KEY`, `ZHIPU_API_KEY`, `OPENAI_API_KEY`, etc.) MUST NEVER be passed as CLI command-line arguments to `curl` or any subprocess. HTTPS requests pass auth headers strictly via `curl --config -` over stdin.
3. **Zero Unsafe Rust**: `#![forbid(unsafe_code)]` is enforced at crate level (`Cargo.toml` `[lints.rust] unsafe_code = "forbid"`).
4. **Immutable Test Anti-Cheating Guard**: During `verify-loop`, once a Fail-First test is verified to fail (`F`), its byte hash, assertion count, and skip/ignore count are locked; any patch that weakens, deletes, or skips the locked test is deterministically rejected (`CHEAT_DETECTED`).
5. **Governance Fail-Closed**: `policy-gate` aborts automated hunting/patching on `HARD_BLOCKED` or `HUMAN_DESC_ONLY` before emitting shards or calling any LLM endpoint.
6. **Public Hygiene**: No personal paths, credentials, tokens, or private cookies may ever be written into telemetry, SARIF, HTML, or Markdown artifacts.
