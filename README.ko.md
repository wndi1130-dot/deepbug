<picture>
  <source media="(prefers-color-scheme: dark)" srcset=".github/brand/hero-dark.svg">
  <img src=".github/brand/hero-light.svg" alt="deepbug. 저장소를 잘게 썰어서 끝까지 버티는 버그만 남김. 코드가 여러 조각으로 잘리고, 관문을 지날 때마다 남는 조각이 줄다가, 검증을 통과한 한 조각만 호박색으로 빛남." width="100%">
</picture>

# deepbug

[![CI](https://github.com/wndi1130-dot/deepbug/actions/workflows/ci.yml/badge.svg)](https://github.com/wndi1130-dot/deepbug/actions/workflows/ci.yml)

[English](README.md) · 한국어

언어 모델 하나에 "이 파일에서 버그 찾아 줘" 하면 그럴듯한 추측만 잔뜩 나옴. 게다가 오픈소스 프로젝트 중에는 자동으로 만든 PR을 아예 안 받는 곳이 많음. 그래서 오픈 웨이트 모델로 남의 저장소에서 버그를 찾을 때 쓰려고 이 명령줄 도구를 만들었음. 먼저 그 프로젝트의 기여 규칙을 읽고, 코드를 작은 조각으로 자르면서 조각마다 호출 관계로 이어진 코드까지 붙여서 모델 한두 개에게 맡김. 모델은 내 PC의 Ollama여도 되고 OpenAI 호환 API면 어디든 됨. 나온 후보는 보여 주기 전에 일부러 반박해 보고 버틴 것만 남기고, 고칠 코드가 생기면 시험이 고치기 전엔 실패하고 고친 뒤엔 통과하는지까지 확인함.

[작동 방식](docs/architecture.md) · [명령어 설명](docs/cli.md) · [결과 기록](docs/results.md) · [도구 비교 조사](docs/BENCHMARKS_AND_SURVEY.md)

<sub>docs/ 아래 문서는 영어로만 썼음.</sub>

## 한눈에

- Rust 표준 라이브러리만 써서 실행 파일 하나로 나옴. `Cargo.toml`에 크레이트가 하나도 없고, 크레이트 전체에서 `unsafe` 코드를 막아 두었음(`#![forbid(unsafe_code)]`).
- 한 저장소 안에 Rust, TypeScript, JavaScript, Python, Go가 섞여 있어도 다 읽음.
- **v5.0.0 폐쇄세계 심볼릭 증명기(`deepbug prove`) 및 Lean 4.35 커널 브리지(`deepbug lean-verify`)**: LLM 토큰 0으로 15종 `ProofLaw`(12종 `symbolic::Law`·상태기계·얕은 변이 탈출·`HelperInvariantDischarge` 포함)를 경로 민감 심볼릭 리플레이와 증인당 `<5ms` RME 검증으로 증명/기각하고, 독립 실행 가능한 Lean 4.35(`Init` 전용, `sorry`·`Lean.ofReduceBool` 0건) 증명서로 검증함.
- **v5.0.0 Fail-First 뉴로-심볼릭 합성 루프(`deepbug solve`)**: Hoare 최강 사후조건 경계 추출(`∂P`), SHA-256 고정 오라클 실행, 다중 모델 합의, AST/토큰 기반 안티치트 필터를 제공함.
- **이중 엔트로피 핫스팟 순위(`deepbug entropy`) · 상관 보정 Kish 베이지안 EVOI(`deepbug calibrate`)**: 구조 Shannon 엔트로피 + 피어 가드 JSD로 조각 우선순위를 정하고, 동계열 LLM 중복 투표를 할인하면서 직교 형식 증명(`φ = 0.0` 클램프; `DeepBugBench-24` 실측 `φ = -0.169`)을 결합함.
- 모델을 직접 부름. 내 PC에서 돌리는 Ollama, vLLM, SGLang과 DeepSeek, Zhipu GLM, OpenRouter, Together, Fireworks, Groq, OpenAI는 이름만 주면 되고, 다른 OpenAI 호환 서버는 `--base-url`로 넣으면 됨. HTTPS 요청은 시스템 `curl`로 보내는데, API 키를 표준 입력으로 넘겨서 프로세스 목록에 키가 찍히지 않음.
- 결과는 SARIF 2.1.0(GitHub 코드 스캐닝과 여러 편집기가 읽는 형식), Markdown 보고서, 네트워크에서 아무것도 안 불러오는 HTML 파일 하나, 단계마다 한 줄씩 남기는 `decision_trail.tsv`로 냄.
- CI는 Ubuntu와 Windows에서 포맷 검사, Clippy(`-D warnings`), **단위 시험 278개**와 릴리스 바이너리 실행(`prove`, `solve --dry-run`, `policy-gate`, `entropy`, `calibrate`, `ablate --dry-run`)을 확인함.

## 직접 재 본 것

### SHA-256 잠금 다차원 소형~프론티어 실측(`v5.0.0`)

아래 수치는 독립 무의존 Rust 영수증 감사기(`bench-audit 0.3.0`, manifest SHA-256 `9ce8eba5edaa6b77ea88feafdd6b37e32cd478284990bdde913dab43eb0ae81d`, 156건 매니페스트 / 111개 해시 검증 파일 / 121개 비교)가 원본 영수증에서 재계산한 결과임(단일 실행 public 분할 기준):

| 차원 · 잠금 벤치마크 | 모델 | Raw 기준선 | `deepbug` / 커널 루프 | 비고 / 통제 |
|---|---|---:|---:|---|
| **D1 · 형식 증명** (`FrontierHard-40 Lean`, 16문항) | Gemini Helium (XHigh) | `9/16` (`56.3%`) | **`16/16` (`100.0%`)** | 전체 24문항 단순 전술 거부, 금지 공리 0건 |
| **D1 · 형식 증명** (`FrontierHard-40 Lean`, 16문항) | Gemini Neon (XHigh) | `8/16` (`50.0%`) | **`16/16` (`100.0%`)** | 2라운드 만에 완결, 금지 공리 0건 |
| **D1 · 형식 증명** (`FrontierHard-40 Lean`, 16문항) | DeepSeek-Flash (high) | `0/16` (`0.0%`) | **`8/16` (`50.0%`)** | `nothink`는 `0/16` 유지(추론 예산 필수) |
| **D1 · 형식 증명** (`Lean4-18`, 18파일) | DeepSeek-Flash | `0/18` (`0.0%`) | **`12/18` (`66.7%`)** | 분해 하이브리드, exact McNemar `p = 0.0005` (Holm 보정 `p = 0.0542`) |
| **D2 · 시스템 알고리즘** (`FrontierHard-40 Systems`, 10문항) | DeepSeek-Flash (high) | `5/10` (`50.0%`) | **`9/10` (`90.0%`)** | 함정 `10/10` 거부, 숨김 케이스 `522/577` |
| **D4 · 실제 저장소 수정** (`ProdBugHunt-36`, 24결함) | Gemini Helium | `12/24` (`50.0%`) | **`24/24` (`100.0%`)** | `deepbug-exec`, `p = 0.0005` (Holm 보정 `p = 0.0542`), 회귀 0건; Raw `repo1_rust_wal`은 `DIFF_INTEGRITY_FAILED` 발생 |
| **D5 · 오픈웨이트 엣지** (`EdgeQuantBench-30`, 20문항) | GLM-5.4 | `13/20` (`65.0%`) | **`19/20` (`95.0%`)** | `deepbug-exec`, 기준선 회귀 0건 |
| **D5 · 오픈웨이트 엣지** (`EdgeQuantBench-30`, 20문항) | DeepSeek-Flash | `15/20` (`75.0%`) | **`18/20` (`90.0%`)** | `deepbug-exec`, 기준선 회귀 0건 |
| **D5 · 오픈웨이트 엣지** (`EdgeQuantBench-30`, 20문항) | Qwen-27B FP8 | `0/20` (`0.0%`) | **`9/20` (`45.0%`)** | `M1 8/20 -> M2 9/20` (아래 부정 소거 결과 참조) |

**정직한 부정 소거 및 무효 실행 기록**:
- 실행·형식 피드백 없는 산문 지시(`prose`)만 얹으면 일부 오픈웨이트 모델에서 오히려 정확도가 하락(`-4.2pp` ~ `-16.7pp`)했고, Qwen-27B FP8에 과도한 다단계 절차를 얹은 `M3`/`M4`는 `9/20`에서 `6/20`으로 후퇴했음.
- 소형 27B FP8 모델은 통파일 `Lean4-18`에서 `0/18`에 머물렀음(정리 단위 분해 하이브리드로 `15/61`까지 상승).
- 과거 러너 CLI 플래그 오류, 사고 예산 설정 누락, API/브라우저 장애, 부분 응답으로 오염된 실행 15건(`REPORT.md` 9개 묶음 `VOIDED_RUN` 경고)은 감추거나 0점 처리하지 않고 분리 기록함.

### SHA-256 잠금 다중 도구·다중 모델 벤치마크(`DeepBugBench-24` + 미공개 `Sealed-6`)

| 도구 / 스택 | `DeepBugBench-24` F1 / MCC / FPR | 미공개 `Sealed-6` F1 / MCC / FPR | LLM 비용 |
|---|---:|---:|---:|
| `bandit` / `oxlint` | `0.000 / 0.000 / 0.0%` | `0.000 / 0.000 / 0.0%` | `$0` |
| `cargo clippy --pedantic` | `0.400 / 0.000 / 33.3%` | `0.400 / 0.000 / 33.3%` | `$0` |
| `ruff` / `ast-grep` (정적 최고) | `0.667 / +0.430 / 16.7%` | `0.500 / +0.447 / 0.0%` | `$0` |
| Raw `DeepSeek-1214` | `0.759 / +0.458 / 50.0%` | `0.750 / +0.447 / 66.7%` | 무료 |
| Raw `GLM-5.4` | `0.880 / +0.753 / 16.7%` | `0.857 / +0.707 / 33.3%` | 무료 |
| **`deepbug v4.0.0 prove` (순수 Rust, 0 토큰)** | **`0.800 / +0.707 / 0.0%`** | **`0.800 / +0.707 / 0.0%`** | **`$0`** |
| **`deepbug v4.0.0` + 베이지안 EVOI (`DeepSeek` / `GLM+DS`)** | **`1.000 / +1.000 / 0.0%`** | **`1.000 / +1.000 / 0.0%`** | **무료** |

v5.0.0 자체 점검에서 `deepbug prove src/`는 프로덕션 파일 45개 전체 **`0 PROVEN / 80 DISCHARGED`**, `deepbug lean-verify src/`는 Lean 4.35 **`KERNEL_PROVEN (gate_passed: true)`**(표준 공리 `propext`, `Quot.sound`만 사용)를 통과함. 이전 v4.0.0 자체 점검에서는 `src/bayesian.rs`의 실제 `f64::NAN.clamp()` 결함 5건을 잡아내 `clamp_finite`와 회귀 시험으로 고쳤음.

### 자체 소거 실험(`deepbug ablate`) 및 텔레메트리

2026-12-30에 deepbug 자기 코드에 `deepbug ablate`를 돌려 봤음. 같은 모델(DeepSeek-1214)에 같은 조각 8개를 주고, 한 번은 파일 하나만 던지는 평범한 프롬프트로, 한 번은 deepbug가 만든 조각으로 물어봤음.

| 프롬프트 | 아무것도 안 나온 조각 | 나온 후보 | 조각당 걸린 시간(중앙값) |
|---|---:|---:|---:|
| 평범한 프롬프트(`--raw`) | 8개 중 1개 | 14건 | 54.2초 |
| deepbug v3.0.0 | 8개 중 8개 | 0건 | 35.4초 |

내가 잘 아는 작은 코드에서 한 번 돌린 결과라서, 오탐률이라기보다 방향을 보여 주는 정도로 보면 됨. 같은 자체 시험에서 GLM-5.4가 deepbug의 `src/provider.rs`에 있던 진짜 버그를 찾았음. `curl`이 시간 초과로 끝나도 HTTP 상태를 `000`으로 내놓아서 재시도를 건너뛰던 문제였는데, 회귀 시험을 붙여서 고쳤음.

내가 직접 돌린 기록은 [`data/telemetry.jsonl`](data/telemetry.jsonl)에 남겨 두었음(저장소 170곳, 기록 309건, 스웜 실행 번호는 157번까지 있음). 큰 프로젝트에 병합된 PR은 3건임: [nushell#20381](https://github.com/nushell/nushell/pull/20381), [skim#1263](https://github.com/skim-rs/skim/pull/1263), [ouch#1188](https://github.com/ouch-org/ouch/pull/1188). PR 전체 수와 병합 수는 내가 따로 센 값이라 [결과 기록](docs/results.md)에 두었고, 그중 기록 파일로 확인되는 것과 안 되는 것을 표로 나눠 놓았음.

## 시작하기

edition 2024를 빌드할 수 있는 Rust(1.85 이상)가 있어야 함. HTTPS로 부르는 모델을 쓰려면 `PATH`에 `curl`이 있어야 함. GitHub CLI `gh`는 없어도 되는데, 깔려 있으면 정책 검사가 소유자 조직 전체의 규칙과 최근 PR까지 훑고, `hunt`가 상위 후보마다 비슷한 PR이 이미 있는지도 찾아봄.

```bash
git clone https://github.com/wndi1130-dot/deepbug
cd deepbug
cargo build --release

# Check git, gh, curl, toolchains, a local Ollama and API keys (key values are never printed)
./target/release/deepbug doctor .

# 0-토큰 순수 Rust 형식 증명기 · Lean 4.35 커널 검증 · 오프라인 합성 데모 · 엔트로피/보정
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

후보는 `out/report.html`을 열어서 보면 됨. 그중 하나에 실패하는 시험과 고친 코드가 생기면 `verify-loop`로 둘을 같이 확인함.

```bash
./target/release/deepbug verify-loop /path/to/repo --repro-test tests/repro.rs \
  --test-cmd "cargo test --test repro" --patch-cmd "git apply fix.patch" --full-suite "cargo test"
```

GitHub Action도 있음(`uses: wndi1130-dot/deepbug@v5.0.0`). 입력값과 예시 워크플로, 하위 명령, 모델 프리셋 표는 [명령어 설명](docs/cli.md#github-action)에 다 적어 두었음.

## 작동 방식

1. `policy-gate`가 `CONTRIBUTING.md`, `AI_POLICY.md`, `AGENTS.md`, PR 템플릿, 거기서 링크한 정책 문서를 읽음. 자동 PR이나 AI가 쓴 PR을 금지하거나 유지 보수를 끝냈다고 밝힌 프로젝트면, 모델을 부르기 전에 `HARD_BLOCKED`나 `HUMAN_DESC_ONLY`로 멈춤.
2. `prove`와 `entropy`가 LLM 토큰 0으로 형식 증명/기각 검사(증인당 `<5ms`, 15종 `ProofLaw`·12종 `symbolic::Law`)를 돌리고, 구조 Shannon 엔트로피와 피어 가드 Bernoulli JSD로 조각 우선순위를 정함.
3. `slice`가 심볼 색인을 만들고 함수마다 형식 증명서, 호출자·피호출자 코드와 `SECURITY.md`, `PRODUCT.md`, `DESIGN.md`, `verify.md` 발췌를 붙여 줌.
4. `hunt`가 조각을 모델 한두 개에 나란히 보내고, 답에 섞인 `<think>` 블록을 걷어 내고 깨진 JSON을 고쳐서 읽음. `consensus`와 `calibrate`가 다중 모델 투표를 Kish 상관 할인과 직교 형식 증명(`φ = 0.0` 클램프)으로 결합함.
5. `falsify`는 먼저 없는 파일·경로 탈출·형식 기각 후보를 0토큰으로 버린 뒤, 남은 고엔트로피 불확실 후보에 주석을 제거한 Alibi-D4 적대적 반증을 돌림. 하나라도 "아니오"면 탈락이고, 탈락한 후보는 `report.sarif`에 안 들어감.
6. `verify-loop`는 재현 시험과 프로젝트 시험 설정 파일의 SHA-256 해시를 적어 둔 뒤 시험이 실패하는지(`F -> P`)부터 보고, 시험 실제 실행 여부와 `skip`/`ignore` 삽입 여부를 검사함.
7. 원래 프로젝트에 내기 전에 바뀐 코드는 사람이 검토해야 함. deepbug는 PR을 열지 않음.

전체 단계 그림과 질문 여덟 개의 바탕이 된 오탐 아홉 가지는 [작동 방식](docs/architecture.md)과 [결과 기록](docs/results.md)에 있음.

## 못 하는 것

- `--provider`나 `--base-url`을 안 주면 `hunt`와 `ablate`는 바깥 `ds-fast` 실행기를 찾음. 이 실행기는 저장소에 없고, 거기 박힌 모델 이름(`glm-5.4`, `flash`)은 내 환경에 맞춘 것임.
- 모델을 하나만 쓰면 탈락 검사도 같은 모델이 자기 결과를 다시 보는 셈임. 다른 계열 모델로 검사하려면 `--model-b`가 있어야 하고, `openrouter`와 `together` 프리셋은 `--model`을 생략할 때만 두 번째 모델을 알아서 붙임.
- `hunt` 안에서 탈락 검사는 상위 후보 10개만 봄. 판정이 안 난 후보와 10위 밖 후보는 SARIF에 경고로 남음. `falsify --deterministic-only`는 파일 검사만 함.
- `verify-loop`가 고칠 코드를 대신 써 주지는 않음. 명령은 셸 없이 돌려서 `|`, `&&`, `;`는 거부함. 여러 단계가 필요하면 스크립트로 묶어야 함.
- 함수는 문법 규칙으로 어림해서 찾음. 언어마다 진짜 파서를 쓰는 게 아님. 조각 최소 15줄 규칙은 Rust에만 적용함.
- 정책 검사는 파일과, `gh`가 있으면 GitHub 정보까지만 봄. 다른 곳에 적힌 규칙은 놓칠 수 있어서 기여 안내는 직접 읽어 봐야 함.
- GitHub Action은 돌 때마다 deepbug를 소스에서 새로 빌드함. SARIF를 올려 주지도 않고, 뭔가 찾아도 작업을 실패로 만들지 않음.
- sparse checkout 상태에서는 `cargo test --locked`로 시험을 돌리거나 전체 작업 트리를 써야 함. 안 그러면 워크스페이스 멤버가 빠진 채로 `Cargo.lock`이 다시 쓰일 수 있음.

## 더 보기

- [작동 방식](docs/architecture.md): 만든 이유, 단계 그림, 3.0.0에서 바뀐 점, 설계 원칙
- [명령어 설명](docs/cli.md): 하위 명령과 옵션 전부, 모델 프리셋, 결과 파일, GitHub Action
- [결과 기록](docs/results.md): 비교 실험, 실행 회차별 결과, 오탐 분류, 다른 프로젝트에 낸 PR 목록
- [도구 비교 조사](docs/BENCHMARKS_AND_SURVEY.md): 다른 버그 찾기 도구·연구와 비교
- 이 프로젝트가 스스로 지키는 약속: [`docs/PRODUCT.md`](docs/PRODUCT.md), [`docs/SECURITY.md`](docs/SECURITY.md), [`verify.md`](verify.md)

## 라이선스

라이선스를 아직 정하지 않았음. 라이선스 파일이 생기기 전까지는 일반 저작권이 적용됨.

<sub>[귀제비](https://wndi1130-dot.github.io/)가 만들었음</sub>
