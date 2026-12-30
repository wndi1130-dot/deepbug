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

- Rust 표준 라이브러리만 써서 실행 파일 하나로 나옴. `Cargo.toml`에 크레이트가 하나도 없고, 크레이트 전체에서 `unsafe` 코드를 막아 두었음.
- 한 저장소 안에 Rust, TypeScript, JavaScript, Python, Go가 섞여 있어도 다 읽음.
- 모델을 직접 부름. 내 PC에서 돌리는 Ollama, vLLM, SGLang과 DeepSeek, Zhipu GLM, OpenRouter, Together, Fireworks, Groq, OpenAI는 이름만 주면 되고, 다른 OpenAI 호환 서버는 `--base-url`로 넣으면 됨. HTTPS 요청은 시스템 `curl`로 보내는데, API 키를 표준 입력으로 넘겨서 프로세스 목록에 키가 찍히지 않음.
- 결과는 SARIF 2.1.0(GitHub 코드 스캐닝과 여러 편집기가 읽는 형식), Markdown 보고서, 네트워크에서 아무것도 안 불러오는 HTML 파일 하나, 단계마다 한 줄씩 남기는 `decision_trail.tsv`로 냄.
- CI는 Ubuntu와 Windows에서 포맷 검사, Clippy, 단위 시험 62개를 돌리고, 릴리스 빌드가 실제로 실행되는지도 봄.

## 직접 재 본 것

2026-12-30에 deepbug 자기 코드에 `deepbug ablate`를 돌려 봤음. 같은 모델(DeepSeek-1214)에 같은 조각 8개를 주고, 한 번은 파일 하나만 던지는 평범한 프롬프트로, 한 번은 deepbug가 만든 조각으로 물어봤음.

| 프롬프트 | 아무것도 안 나온 조각 | 나온 후보 | 조각당 걸린 시간(중앙값) |
|---|---:|---:|---:|
| 평범한 프롬프트(`--raw`) | 8개 중 1개 | 14건 | 54.2초 |
| deepbug v3.0.0 | 8개 중 8개 | 0건 | 35.4초 |

내가 잘 아는 작은 코드에서 한 번 돌린 결과라서, 오탐률이라기보다 방향을 보여 주는 정도로 보면 됨. 같은 자체 시험에서 GLM-5.4가 deepbug의 `src/provider.rs`에 있던 진짜 버그를 찾았음. `curl`이 시간 초과로 끝나도 HTTP 상태를 `000`으로 내놓아서 재시도를 건너뛰던 문제였는데, 회귀 시험을 붙여서 고쳤음.

내가 직접 돌린 기록은 [`data/telemetry.jsonl`](data/telemetry.jsonl)에 남겨 두었음(저장소 170곳, 기록 308건, 스웜 실행 번호는 157번까지 있음). 큰 프로젝트에 병합된 PR은 3건임: [nushell#20381](https://github.com/nushell/nushell/pull/20381), [skim#1263](https://github.com/skim-rs/skim/pull/1263), [ouch#1188](https://github.com/ouch-org/ouch/pull/1188). PR 전체 수와 병합 수는 내가 따로 센 값이라 [결과 기록](docs/results.md)에 두었고, 그중 기록 파일로 확인되는 것과 안 되는 것을 표로 나눠 놓았음.

## 시작하기

edition 2024를 빌드할 수 있는 Rust(1.85 이상)가 있어야 함. HTTPS로 부르는 모델을 쓰려면 `PATH`에 `curl`이 있어야 함. GitHub CLI `gh`는 없어도 되는데, 깔려 있으면 정책 검사가 소유자 조직 전체의 규칙과 최근 PR까지 훑고, `hunt`가 상위 후보마다 비슷한 PR이 이미 있는지도 찾아봄.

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

후보는 `out/report.html`을 열어서 보면 됨. 그중 하나에 실패하는 시험과 고친 코드가 생기면 `verify-loop`로 둘을 같이 확인함.

```bash
./target/release/deepbug verify-loop /path/to/repo --repro-test tests/repro.rs \
  --test-cmd "cargo test --test repro" --patch-cmd "git apply fix.patch" --full-suite "cargo test"
```

GitHub Action도 있음(`uses: wndi1130-dot/deepbug@v3.0.0`). 입력값과 예시 워크플로, 하위 명령 13개, 모델 프리셋 표는 [명령어 설명](docs/cli.md#github-action)에 다 적어 두었음.

## 작동 방식

1. `policy-gate`가 `CONTRIBUTING.md`, `AI_POLICY.md`, `AGENTS.md`, PR 템플릿, 거기서 링크한 정책 문서를 읽음. 자동 PR이나 AI가 쓴 PR을 금지하거나 유지 보수를 끝냈다고 밝힌 프로젝트면, 모델을 부르기 전에 `HARD_BLOCKED`나 `HUMAN_DESC_ONLY`로 멈춤.
2. `slice`가 심볼 색인을 만들고 함수마다 부르는 쪽과 불리는 쪽 코드를 붙여 줌. 그래서 다른 파일에 있는 방어 코드도 모델 눈에 들어옴. Python, TS/JS, Rust에서 이름을 바꿔 import한 것도 따라감. 대상 저장소의 `SECURITY.md`, `PRODUCT.md`, `DESIGN.md`, `verify.md`도 조금씩 잘라 붙여서, 그 프로젝트가 무엇을 버그로 보는지 모델이 알고 시작하게 함.
3. `hunt`가 조각을 모델 한두 개에 나란히 보내고, 답에 섞인 `<think>` 블록을 걷어 내고 깨진 JSON을 고쳐서 읽음. `consensus`는 두 모델이 같이 짚은 결과를 맨 위로 올림. 도중에 멈췄으면 같은 폴더로 다시 돌릴 때 끝난 조각은 건너뜀.
4. `falsify`는 먼저 없는 파일이나 저장소 밖을 가리키는 후보를 모델 없이 버림. 남은 후보는 주석을 지운 코드와 호출하는 쪽 코드를 붙여 모델(둘이면 두 번째 모델)에게 보내고, 그 주장을 놓고 질문 여덟 개에 답하게 함. 하나라도 "아니오"면 탈락이고, 탈락한 후보는 `report.sarif`에 안 들어감.
5. `verify-loop`는 재현 시험과 프로젝트 시험 설정 파일의 SHA-256 해시를 적어 둔 뒤 시험이 실패하는지부터 봄. 그다음 고치는 명령을 돌리고, 시험이 통과하는지, 시험이 실제로 돌았는지, 잠가 둔 파일이 안 바뀌었는지, diff에 `skip`이나 `ignore` 표시가 새로 들어가지 않았는지 확인함. 같은 실패가 두 번 연달아 나오면 멈춤.
6. 원래 프로젝트에 내기 전에 바뀐 코드는 사람이 검토해야 함. deepbug는 PR을 열지 않음.

전체 단계 그림과 질문 여덟 개의 바탕이 된 오탐 아홉 가지는 [작동 방식](docs/architecture.md)과 [결과 기록](docs/results.md)에 있음.

## 못 하는 것

- `--provider`나 `--base-url`을 안 주면 `hunt`와 `ablate`는 바깥 `ds-fast` 실행기를 찾음. 이 실행기는 저장소에 없고, 거기 박힌 모델 이름(`glm-5.4`, `flash`)은 내 환경에 맞춘 것임.
- 모델을 하나만 쓰면 탈락 검사도 같은 모델이 자기 결과를 다시 보는 셈임. 다른 계열 모델로 검사하려면 `--model-b`가 있어야 하고, `openrouter`와 `together` 프리셋은 두 번째 모델을 알아서 붙임.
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
