//! Native Zero-Dependency OpenAI-Compatible Open-Weight Provider & Swarm Runner (v3.0).
//!
//! Enables `deepbug` to run natively against any OpenAI-compatible open-weight server:
//! - Local: Ollama (`127.0.0.1:11434`), vLLM (`8000`), SGLang (`30000`), LiteLLM
//! - Cloud: DeepSeek API, Zhipu GLM, OpenRouter, Together, Fireworks, Groq, OpenAI, Custom `--base-url`
//!
//! Design & Security Invariants:
//! - `#![forbid(unsafe_code)]`, zero external Rust crates (`std`-only).
//! - Plain `http://` uses pure-Rust `std::net::TcpStream` HTTP/1.1 client with chunked transfer
//!   decoding and `100 Continue` handling (zero subprocess overhead).
//! - `https://` spawns system `curl` passing `Authorization` headers strictly via `--config -`
//!   over stdin (never in process argv/`ps`), with temp JSON payload cleanup via Drop guard.
//! - Open-weight calibration: strips `<think>`/`<thought>`/`<reasoning>` blocks, unwraps markdown
//!   fences, removes trailing commas, handles `reasoning_content` fallback, and normalizes
//!   confidence values (`0.9` -> `9`, `"9"` -> `9`).

use std::collections::{BTreeSet, VecDeque};
use std::env;
use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::json;

#[derive(Debug, Clone)]
pub struct ProviderPreset {
    pub name: &'static str,
    pub base_url: &'static str,
    pub default_model: &'static str,
    pub default_model_b: Option<&'static str>,
    pub api_key_env: Option<&'static str>,
    pub default_max_tokens: u32,
    pub default_concurrency: usize,
    pub default_temperature: f32,
}

pub const PRESETS: &[ProviderPreset] = &[
    ProviderPreset {
        name: "ollama",
        base_url: "http://127.0.0.1:11434/v1/chat/completions",
        default_model: "qwen3-coder:30b",
        default_model_b: None,
        api_key_env: None,
        default_max_tokens: 8192,
        default_concurrency: 2,
        default_temperature: 0.0,
    },
    ProviderPreset {
        name: "vllm",
        base_url: "http://127.0.0.1:8000/v1/chat/completions",
        default_model: "Qwen/Qwen3-Coder-30B-A3B-Instruct",
        default_model_b: None,
        api_key_env: Some("OPENAI_API_KEY"),
        default_max_tokens: 8192,
        default_concurrency: 4,
        default_temperature: 0.0,
    },
    ProviderPreset {
        name: "sglang",
        base_url: "http://127.0.0.1:30000/v1/chat/completions",
        default_model: "deepseek-ai/DeepSeek-V3",
        default_model_b: None,
        api_key_env: Some("OPENAI_API_KEY"),
        default_max_tokens: 8192,
        default_concurrency: 4,
        default_temperature: 0.0,
    },
    ProviderPreset {
        name: "deepseek",
        base_url: "https://api.deepseek.com/v1/chat/completions",
        default_model: "deepseek-chat",
        default_model_b: None,
        api_key_env: Some("DEEPSEEK_API_KEY"),
        default_max_tokens: 8192,
        default_concurrency: 4,
        default_temperature: 0.0,
    },
    ProviderPreset {
        name: "glm",
        base_url: "https://open.bigmodel.cn/api/paas/v4/chat/completions",
        default_model: "glm-5",
        default_model_b: None,
        api_key_env: Some("ZHIPU_API_KEY"),
        default_max_tokens: 16384,
        default_concurrency: 4,
        default_temperature: 0.0,
    },
    ProviderPreset {
        name: "openrouter",
        base_url: "https://openrouter.ai/api/v1/chat/completions",
        default_model: "deepseek/deepseek-chat",
        default_model_b: Some("qwen/qwen3-coder"),
        api_key_env: Some("OPENROUTER_API_KEY"),
        default_max_tokens: 8192,
        default_concurrency: 4,
        default_temperature: 0.0,
    },
    ProviderPreset {
        name: "together",
        base_url: "https://api.together.xyz/v1/chat/completions",
        default_model: "deepseek-ai/DeepSeek-V3",
        default_model_b: Some("Qwen/Qwen3-Coder-480B-A35B-Instruct-FP8"),
        api_key_env: Some("TOGETHER_API_KEY"),
        default_max_tokens: 8192,
        default_concurrency: 4,
        default_temperature: 0.0,
    },
    ProviderPreset {
        name: "fireworks",
        base_url: "https://api.fireworks.ai/inference/v1/chat/completions",
        default_model: "accounts/fireworks/models/deepseek-v3",
        default_model_b: None,
        api_key_env: Some("FIREWORKS_API_KEY"),
        default_max_tokens: 8192,
        default_concurrency: 4,
        default_temperature: 0.0,
    },
    ProviderPreset {
        name: "groq",
        base_url: "https://api.groq.com/openai/v1/chat/completions",
        default_model: "qwen/qwen3-32b",
        default_model_b: None,
        api_key_env: Some("GROQ_API_KEY"),
        default_max_tokens: 8192,
        default_concurrency: 4,
        default_temperature: 0.0,
    },
    ProviderPreset {
        name: "openai",
        base_url: "https://api.openai.com/v1/chat/completions",
        default_model: "gpt-4.1-mini",
        default_model_b: None,
        api_key_env: Some("OPENAI_API_KEY"),
        default_max_tokens: 8192,
        default_concurrency: 4,
        default_temperature: 0.0,
    },
];

pub fn lookup_preset(name: &str) -> Option<&'static ProviderPreset> {
    let lower = name.trim().to_ascii_lowercase();
    let canonical = match lower.as_str() {
        "zhipu" => "glm",
        "local" => "ollama",
        other => other,
    };
    PRESETS.iter().find(|p| p.name == canonical)
}

pub fn normalize_chat_endpoint(base_url: &str) -> String {
    let trimmed = base_url.trim().trim_end_matches('/');
    if trimmed.ends_with("/chat/completions") {
        trimmed.to_string()
    } else if trimmed.ends_with("/v1") || trimmed.ends_with("/v4") {
        format!("{trimmed}/chat/completions")
    } else {
        format!("{trimmed}/v1/chat/completions")
    }
}

#[derive(Debug, Clone)]
pub struct ProviderConfig {
    pub provider_name: String,
    pub endpoint: String,
    pub model: String,
    pub api_key: Option<String>,
    pub max_tokens: u32,
    pub temperature: f32,
    pub timeout_secs: u64,
    pub concurrency: usize,
    pub max_retries: usize,
}

impl ProviderConfig {
    pub fn from_args(
        provider: &str,
        base_url: Option<&str>,
        model: Option<&str>,
        api_key_env: Option<&str>,
        max_tokens: Option<u32>,
        concurrency: Option<usize>,
        timeout_secs: u64,
    ) -> Result<Self, String> {
        let preset = lookup_preset(provider);
        let endpoint = match base_url {
            Some(u) if !u.trim().is_empty() => normalize_chat_endpoint(u),
            _ => preset
                .map(|p| p.base_url.to_string())
                .ok_or_else(|| {
                    format!(
                        "unknown provider `{provider}`; use one of ollama|vllm|sglang|deepseek|glm|openrouter|together|fireworks|groq|openai or pass --base-url"
                    )
                })?,
        };
        let resolved_model = match model {
            Some(m) if !m.trim().is_empty() => m.trim().to_string(),
            _ => preset
                .map(|p| p.default_model.to_string())
                .ok_or_else(|| "--model is required when using a custom --base-url".to_string())?,
        };
        let env_name = api_key_env
            .map(str::to_string)
            .or_else(|| preset.and_then(|p| p.api_key_env.map(str::to_string)));
        let api_key = env_name.as_deref().and_then(|k| {
            env::var(k)
                .ok()
                .filter(|v| !v.trim().is_empty())
                .or_else(|| {
                    if k == "ZHIPU_API_KEY" {
                        env::var("GLM_API_KEY")
                            .ok()
                            .filter(|v| !v.trim().is_empty())
                    } else {
                        None
                    }
                })
        });
        let is_local = endpoint.starts_with("http://127.0.0.1")
            || endpoint.starts_with("http://localhost")
            || endpoint.starts_with("http://[::1]");
        if !is_local
            && api_key.is_none()
            && let Some(ref ename) = env_name
        {
            return Err(format!(
                "missing API key for provider `{provider}`: set environment variable `{ename}` (or use `--provider ollama` for keyless local inference)"
            ));
        }

        // Empirical open-weight calibration: GLM benefits from 16384 output cap; DeepSeek from 8192
        let calibrated_max_tokens = max_tokens.unwrap_or_else(|| {
            let ml = resolved_model.to_ascii_lowercase();
            if ml.contains("glm") {
                16384
            } else if ml.contains("deepseek") {
                8192
            } else {
                preset.map_or(8192, |p| p.default_max_tokens)
            }
        });

        Ok(Self {
            provider_name: provider.to_string(),
            endpoint,
            model: resolved_model,
            api_key,
            max_tokens: calibrated_max_tokens,
            temperature: preset.map_or(0.0, |p| p.default_temperature),
            timeout_secs: timeout_secs.max(10),
            concurrency: concurrency
                .unwrap_or_else(|| preset.map_or(4, |p| p.default_concurrency))
                .clamp(1, 32),
            max_retries: 4,
        })
    }
}

#[derive(Debug, Clone)]
pub struct CompletionOutcome {
    pub raw_text: String,
    pub repaired_text: String,
    pub input_tokens: u64,
    pub output_tokens: u64,
    pub wall_ms: u64,
    pub retries: usize,
}

#[derive(Debug, Clone)]
pub struct SwarmRunStats {
    pub total: usize,
    pub ok: usize,
    pub failed: usize,
    pub resumed_skipped: usize,
    pub wall_ms: u64,
    pub p50_ms: u64,
    pub total_input_tokens: u64,
    pub total_output_tokens: u64,
}

// ---- Open-Weight Output Sanitization & Deterministic JSON Repair ----

/// Strip leading `<think>...</think>`, `<thought>...</thought>`, `<reasoning>...</reasoning>`,
/// and leaked `<｜DSML｜...>` blocks emitted by open-weight reasoning models before JSON output.
/// Preserves valid JSON objects that already start with `{` so tag literals inside JSON strings
/// (e.g. `"summary": "unclosed <think> tag"`) are never truncated.
pub fn strip_thinking_blocks(text: &str) -> String {
    let trimmed = text.trim();
    if trimmed.starts_with('{') {
        return trimmed.to_string();
    }
    let mut cur = trimmed.to_string();
    for tag in ["think", "thought", "reasoning"] {
        let open_pat = format!("<{tag}>");
        let close_pat = format!("</{tag}>");
        loop {
            let lower = cur.to_ascii_lowercase();
            let Some(start) = lower.find(&open_pat) else {
                break;
            };
            // Do not strip tags occurring inside an already-started JSON object
            if cur[..start].trim_start().starts_with('{') {
                break;
            }
            let after_open = start + open_pat.len();
            if let Some(rel_end) = lower[after_open..].find(&close_pat) {
                let end = after_open + rel_end + close_pat.len();
                cur.replace_range(start..end, "");
            } else {
                cur.truncate(start);
                break;
            }
        }
    }
    // Handle models that emit only a stray closing `</think>` before JSON (only when not starting with `{`)
    let trimmed_cur = cur.trim();
    if !trimmed_cur.starts_with('{') {
        let lower = trimmed_cur.to_ascii_lowercase();
        if let Some(pos) = lower.rfind("</think>") {
            let after = trimmed_cur[pos + "</think>".len()..].trim();
            if !after.is_empty() {
                cur = after.to_string();
            }
        }
    }
    // Strip leading DeepSeek DSML tool-call markup (`<｜DSML｜...>`) if present before JSON
    let trimmed_cur = cur.trim();
    if !trimmed_cur.starts_with('{')
        && let Some(dsml_start) = trimmed_cur.find("<｜DSML｜")
    {
        let mut s = trimmed_cur.to_string();
        let after = &s[dsml_start..];
        if let Some(brace) = after.find('{') {
            s.replace_range(dsml_start..dsml_start + brace, "");
        } else {
            s.truncate(dsml_start);
        }
        cur = s;
    }
    cur.trim().to_string()
}

fn find_closing_fence_line(body: &str) -> Option<usize> {
    let mut offset = 0usize;
    let mut last_match = None;
    for line in body.split_inclusive('\n') {
        if line.trim() == "```" {
            last_match = Some(offset);
        }
        offset += line.len();
    }
    last_match
}

fn unwrap_markdown_fence(text: &str) -> &str {
    let trimmed = text.trim();
    if let Some(rest) = trimmed.strip_prefix("```") {
        let after_lang = rest.find('\n').map_or(rest, |nl| &rest[nl + 1..]);
        if let Some(end) = find_closing_fence_line(after_lang).or_else(|| after_lang.rfind("```")) {
            return after_lang[..end].trim();
        }
        return after_lang.trim();
    }
    if let Some(start) = trimmed.find("```json") {
        let rest = &trimmed[start + "```json".len()..];
        let body = rest.trim_start_matches(['\r', '\n']);
        if let Some(end) = find_closing_fence_line(body).or_else(|| body.rfind("```")) {
            return body[..end].trim();
        }
    }
    trimmed
}

fn extract_balanced_json_object(text: &str) -> Option<&str> {
    let bytes = text.as_bytes();
    let mut start = None;
    let mut depth = 0i32;
    let mut in_str = false;
    let mut esc = false;
    let mut candidates: Vec<&str> = Vec::new();
    for (i, &b) in bytes.iter().enumerate() {
        if depth == 0 {
            if b == b'{' {
                start = Some(i);
                depth = 1;
                in_str = false;
                esc = false;
            }
            continue;
        }
        if esc {
            esc = false;
            continue;
        }
        if b == b'\\' && in_str {
            esc = true;
            continue;
        }
        if b == b'"' {
            in_str = !in_str;
            continue;
        }
        if in_str {
            continue;
        }
        if b == b'{' {
            depth += 1;
        } else if b == b'}' {
            depth -= 1;
            if depth == 0
                && let Some(st) = start.take()
            {
                candidates.push(&text[st..=i]);
            }
        }
    }
    // Prefer balanced object containing our expected JSON schemas (`"findings"` or `"verdict"`),
    // falling back to the last JSON-like object (`"key":`) rather than prose `{ x + 1 }`.
    candidates
        .iter()
        .rev()
        .find(|c| c.contains("\"findings\"") || c.contains("\"verdict\""))
        .or_else(|| candidates.iter().rev().find(|c| c.contains("\":")))
        .or_else(|| candidates.first())
        .copied()
}

fn remove_trailing_commas(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = String::with_capacity(input.len());
    let mut in_str = false;
    let mut esc = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let ch = input[i..].chars().next().unwrap();
        let clen = ch.len_utf8();
        if esc {
            esc = false;
            out.push(ch);
            i += clen;
            continue;
        }
        if ch == '\\' && in_str {
            esc = true;
            out.push(ch);
            i += clen;
            continue;
        }
        if ch == '"' {
            in_str = !in_str;
            out.push(ch);
            i += clen;
            continue;
        }
        if !in_str && ch == ',' {
            let lookahead = input[i + clen..].trim_start();
            if lookahead.starts_with('}') || lookahead.starts_with(']') {
                i += clen;
                continue;
            }
        }
        out.push(ch);
        i += clen;
    }
    out
}

/// Normalize `"confidence": "9"` or `"confidence": 0.9` -> `"confidence": 9` (1..=10 scale).
fn normalize_confidence_values(input: &str) -> String {
    let needle = "\"confidence\"";
    let mut out = String::with_capacity(input.len());
    let mut rest = input;
    while let Some(pos) = rest.find(needle) {
        out.push_str(&rest[..pos + needle.len()]);
        let after_key = &rest[pos + needle.len()..];
        let trimmed_ws = after_key.trim_start();
        let Some(after_colon) = trimmed_ws.strip_prefix(':') else {
            rest = after_key;
            continue;
        };
        let ws_len = after_key.len() - trimmed_ws.len();
        out.push_str(&after_key[..ws_len]);
        out.push(':');
        let val_trim = after_colon.trim_start();
        let val_ws_len = after_colon.len() - val_trim.len();
        out.push_str(&after_colon[..val_ws_len]);

        if let Some(after_q) = val_trim.strip_prefix('"')
            && let Some(end_q) = after_q.find('"')
        {
            let inner = after_q[..end_q].trim();
            if let Ok(f) = inner.parse::<f64>() {
                let norm = scale_confidence(f, inner.contains('.'));
                out.push_str(&norm.to_string());
                rest = &after_q[end_q + 1..];
                continue;
            }
        } else {
            let num_len = val_trim
                .bytes()
                .take_while(|b| b.is_ascii_digit() || *b == b'.')
                .count();
            if num_len > 0
                && let Ok(f) = val_trim[..num_len].parse::<f64>()
                && val_trim[..num_len].contains('.')
            {
                let norm = scale_confidence(f, true);
                out.push_str(&norm.to_string());
                rest = &val_trim[num_len..];
                continue;
            }
        }
        rest = val_trim;
    }
    out.push_str(rest);
    out
}

fn scale_confidence(v: f64, had_decimal: bool) -> u32 {
    if !v.is_finite() || v <= 0.0 {
        0
    } else if v < 1.0 || (had_decimal && v <= 1.0) {
        (v * 10.0).round().clamp(1.0, 10.0) as u32
    } else {
        v.round().clamp(1.0, 10.0) as u32
    }
}

/// Deterministically repair open-weight model outputs into clean JSON strings.
pub fn repair_open_weight_json(raw: &str) -> String {
    let stripped = strip_thinking_blocks(raw);
    let unfenced = unwrap_markdown_fence(&stripped);
    let core = extract_balanced_json_object(unfenced).unwrap_or(unfenced);
    let no_trailing = remove_trailing_commas(core);
    normalize_confidence_values(&no_trailing)
}

/// Extract assistant text & token usage from an OpenAI `/v1/chat/completions` JSON response.
/// Falls back to `reasoning_content` if `content` is null or empty (DeepSeek-R1/vLLM/GLM quirk).
pub fn extract_chat_completion_text(body: &str) -> Result<(String, u64, u64), String> {
    let in_tok = json::extract_u64_field(body, "prompt_tokens")
        .or_else(|| json::extract_u64_field(body, "input_tokens"))
        .unwrap_or(0);
    let out_tok = json::extract_u64_field(body, "completion_tokens")
        .or_else(|| json::extract_u64_field(body, "output_tokens"))
        .unwrap_or(0);

    let search_scope = body.find("\"choices\"").map_or(body, |pos| &body[pos..]);
    let content = json::extract_str_field(search_scope, "content").unwrap_or_default();
    if !content.trim().is_empty() {
        return Ok((content, in_tok, out_tok));
    }
    if let Some(rc) = json::extract_str_field(search_scope, "reasoning_content")
        && !rc.trim().is_empty()
    {
        return Ok((rc, in_tok, out_tok));
    }
    if let Some(err_msg) = json::extract_str_field(body, "message") {
        return Err(format!("provider API error: {err_msg}"));
    }
    Err(format!(
        "empty completion content in provider response: {}",
        body.chars().take(240).collect::<String>()
    ))
}

// ---- Low-Level HTTP/1.1 (`http://`) & Stdin-Config `curl` (`https://`) ----

#[derive(Debug)]
struct HttpResponse {
    status: u16,
    retry_after_secs: Option<u64>,
    body: String,
}

fn parse_http_url(url: &str) -> Option<(String, u16, String)> {
    let rest = url.strip_prefix("http://")?;
    let (authority, path) = match rest.find('/') {
        Some(idx) => (&rest[..idx], &rest[idx..]),
        None => (rest, "/"),
    };
    if authority.is_empty() {
        return None;
    }
    let (host, port) = if let Some(rest_v6) = authority.strip_prefix('[') {
        let end = rest_v6.find(']')?;
        let h = &authority[..=end + 1];
        let port = rest_v6[end + 1..]
            .strip_prefix(':')
            .and_then(|p| p.parse().ok())
            .unwrap_or(80);
        (h.to_string(), port)
    } else if let Some((h, p)) = authority.rsplit_once(':') {
        let port = p.parse().ok()?;
        (h.to_string(), port)
    } else {
        (authority.to_string(), 80)
    };
    Some((host, port, path.to_string()))
}

pub fn decode_chunked_body(raw: &[u8]) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut saw_terminator = false;
    while i < raw.len() {
        let Some(rel_crlf) = raw[i..].windows(2).position(|w| w == b"\r\n") else {
            return Err("malformed chunked HTTP body: missing size CRLF".into());
        };
        let size_line = std::str::from_utf8(&raw[i..i + rel_crlf])
            .map_err(|_| "non-UTF-8 chunk size".to_string())?;
        let hex_part = size_line.split(';').next().unwrap_or("").trim();
        let chunk_len = usize::from_str_radix(hex_part, 16)
            .map_err(|_| format!("invalid chunk hex length: `{hex_part}`"))?;
        i += rel_crlf + 2;
        if chunk_len == 0 {
            saw_terminator = true;
            break;
        }
        let Some(end) = i.checked_add(chunk_len) else {
            return Err("chunked HTTP body length overflow".into());
        };
        if end > raw.len() {
            return Err("truncated chunked HTTP body".into());
        }
        out.extend_from_slice(&raw[i..end]);
        i = end;
        if raw.get(i..i + 2) != Some(b"\r\n") {
            return Err("malformed chunked HTTP body: missing chunk trailing CRLF".into());
        }
        i += 2;
    }
    if !saw_terminator {
        return Err("truncated chunked HTTP body: missing 0-length terminator".into());
    }
    Ok(out)
}

fn post_plain_http(
    url: &str,
    api_key: Option<&str>,
    body: &str,
    timeout_secs: u64,
) -> Result<HttpResponse, String> {
    let (host, port, path) =
        parse_http_url(url).ok_or_else(|| format!("invalid http:// URL: {url}"))?;
    let host_no_brackets = host.trim_start_matches('[').trim_end_matches(']');
    let addr = if host.starts_with('[') {
        format!("{host}:{port}")
    } else {
        format!("{host_no_brackets}:{port}")
    };
    let mut stream =
        TcpStream::connect(&addr).map_err(|e| format!("failed to connect to {addr}: {e}"))?;
    let dur = Duration::from_secs(timeout_secs);
    let _ = stream.set_read_timeout(Some(dur));
    let _ = stream.set_write_timeout(Some(dur));

    let mut req = format!(
        "POST {path} HTTP/1.1\r\n\
         Host: {host}:{port}\r\n\
         Content-Type: application/json\r\n\
         Accept: application/json\r\n\
         Connection: close\r\n\
         Content-Length: {}\r\n",
        body.len()
    );
    if let Some(key) = api_key {
        let clean_key = key.replace(['\r', '\n'], "");
        req.push_str(&format!("Authorization: Bearer {clean_key}\r\n"));
    }
    req.push_str("\r\n");
    let mut wire = Vec::with_capacity(req.len() + body.len());
    wire.extend_from_slice(req.as_bytes());
    wire.extend_from_slice(body.as_bytes());
    stream
        .write_all(&wire)
        .and_then(|_| stream.flush())
        .map_err(|e| format!("HTTP write failed: {e}"))?;

    let deadline = Instant::now() + dur;
    let mut raw = Vec::new();
    let mut buf = [0u8; 8192];
    loop {
        if Instant::now() > deadline {
            return Err(format!("HTTP read deadline exceeded ({timeout_secs}s)"));
        }
        match stream.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => raw.extend_from_slice(&buf[..n]),
            Err(e)
                if !raw.is_empty()
                    && matches!(
                        e.kind(),
                        std::io::ErrorKind::ConnectionReset
                            | std::io::ErrorKind::ConnectionAborted
                            | std::io::ErrorKind::UnexpectedEof
                    ) =>
            {
                break;
            }
            Err(e) => return Err(format!("HTTP read failed: {e}")),
        }
    }

    // Skip any interim `100 Continue` header blocks
    let mut offset = 0usize;
    let (status, headers_str, body_bytes) = loop {
        let slice = &raw[offset..];
        let Some(hdr_end) = slice.windows(4).position(|w| w == b"\r\n\r\n") else {
            return Err("malformed HTTP response: missing header terminator".into());
        };
        let hdr_str = String::from_utf8_lossy(&slice[..hdr_end]).to_string();
        let status_code = hdr_str
            .lines()
            .next()
            .and_then(|l| l.split_whitespace().nth(1))
            .and_then(|s| s.parse::<u16>().ok())
            .ok_or_else(|| format!("malformed HTTP status line: {hdr_str}"))?;
        offset += hdr_end + 4;
        if status_code == 100 {
            continue;
        }
        break (status_code, hdr_str, &raw[offset..]);
    };

    let mut is_chunked = false;
    let mut retry_after_secs = None;
    let mut expected_len: Option<usize> = None;
    for line in headers_str.lines().skip(1) {
        if let Some((k, v)) = line.split_once(':') {
            let kl = k.trim().to_ascii_lowercase();
            let vl = v.trim();
            if kl == "transfer-encoding" && vl.to_ascii_lowercase().contains("chunked") {
                is_chunked = true;
            } else if kl == "retry-after" {
                retry_after_secs = vl.parse::<u64>().ok();
            } else if kl == "content-length" {
                expected_len = vl.parse::<usize>().ok();
            }
        }
    }

    let decoded = if is_chunked {
        decode_chunked_body(body_bytes)?
    } else {
        if let Some(cl) = expected_len
            && body_bytes.len() < cl
        {
            return Err(format!(
                "truncated HTTP body: got {} bytes, expected {cl}",
                body_bytes.len()
            ));
        }
        body_bytes.to_vec()
    };
    Ok(HttpResponse {
        status,
        retry_after_secs,
        body: String::from_utf8_lossy(&decoded).to_string(),
    })
}

pub fn curl_escape_config_val(val: &str) -> Result<String, String> {
    if val.contains('\r') || val.contains('\n') {
        return Err("newline characters are not allowed in curl config values".into());
    }
    let mut out = String::with_capacity(val.len() + 2);
    out.push('"');
    for ch in val.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            c => out.push(c),
        }
    }
    out.push('"');
    Ok(out)
}

struct TempFileGuard(PathBuf);
impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

static PAYLOAD_SEQ: AtomicUsize = AtomicUsize::new(0);

fn parse_curl_output(
    success: bool,
    exit_code: Option<i32>,
    stdout: &[u8],
    stderr: &[u8],
) -> Result<HttpResponse, String> {
    let stderr_trim = String::from_utf8_lossy(stderr).trim().to_string();
    if !success {
        return Err(format!(
            "curl transport error (exit={exit_code:?}): {stderr_trim}"
        ));
    }
    let raw_out = String::from_utf8_lossy(stdout);
    let marker = "\n__DEEPBUG_HTTP_CODE__:";
    let Some(pos) = raw_out.rfind(marker) else {
        return Err(format!(
            "curl output missing status marker (stderr: {stderr_trim})"
        ));
    };
    let status = raw_out[pos + marker.len()..]
        .trim()
        .parse::<u16>()
        .unwrap_or(0);
    if status == 0 {
        return Err(format!(
            "curl transport returned HTTP 000 (stderr: {stderr_trim})"
        ));
    }
    let body_out = raw_out[..pos].to_string();
    Ok(HttpResponse {
        status,
        retry_after_secs: None,
        body: body_out,
    })
}

fn post_https_via_curl(
    url: &str,
    api_key: Option<&str>,
    body: &str,
    timeout_secs: u64,
) -> Result<HttpResponse, String> {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let seq = PAYLOAD_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let tmp_path = env::temp_dir().join(format!("deepbug-req-{pid}-{nanos}-{seq}.json"));
    fs::write(&tmp_path, body.as_bytes())
        .map_err(|e| format!("failed to stage temp HTTP payload: {e}"))?;
    let _guard = TempFileGuard(tmp_path.clone());

    let mut cfg_stdin = String::new();
    cfg_stdin.push_str(&format!("url = {}\n", curl_escape_config_val(url)?));
    cfg_stdin.push_str("request = \"POST\"\n");
    cfg_stdin.push_str("header = \"Content-Type: application/json\"\n");
    cfg_stdin.push_str("header = \"Accept: application/json\"\n");
    if let Some(key) = api_key {
        let auth_hdr = format!("Authorization: Bearer {}", key.trim());
        cfg_stdin.push_str(&format!(
            "header = {}\n",
            curl_escape_config_val(&auth_hdr)?
        ));
    }
    let data_ref = format!("@{}", tmp_path.display());
    cfg_stdin.push_str(&format!(
        "data-binary = {}\n",
        curl_escape_config_val(&data_ref)?
    ));

    let curl_bin = if cfg!(windows) { "curl.exe" } else { "curl" };
    let mut child = Command::new(curl_bin)
        .args([
            "--silent",
            "--show-error",
            "--config",
            "-",
            "--max-time",
            &timeout_secs.to_string(),
            "--write-out",
            "\n__DEEPBUG_HTTP_CODE__:%{http_code}",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn `{curl_bin}` for HTTPS request: {e}"))?;

    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(cfg_stdin.as_bytes())
            .map_err(|e| format!("failed writing curl stdin config: {e}"))?;
    }
    let output = child
        .wait_with_output()
        .map_err(|e| format!("curl wait failed: {e}"))?;
    parse_curl_output(
        output.status.success(),
        output.status.code(),
        &output.stdout,
        &output.stderr,
    )
}

fn post_json(
    endpoint: &str,
    api_key: Option<&str>,
    body: &str,
    timeout_secs: u64,
) -> Result<HttpResponse, String> {
    if endpoint.starts_with("http://") {
        post_plain_http(endpoint, api_key, body, timeout_secs)
    } else if endpoint.starts_with("https://") {
        post_https_via_curl(endpoint, api_key, body, timeout_secs)
    } else {
        Err(format!(
            "unsupported URL scheme (expected http:// or https://): {endpoint}"
        ))
    }
}

/// Execute one OpenAI-compatible chat completion with exponential backoff + jitter and JSON repair.
pub fn chat_complete(
    cfg: &ProviderConfig,
    prompt: &str,
    worker_id: usize,
) -> Result<CompletionOutcome, String> {
    let payload = format!(
        "{{\"model\":{},\"temperature\":{},\"max_tokens\":{},\"stream\":false,\"messages\":[{{\"role\":\"user\",\"content\":{}}}]}}",
        json::escape_str(&cfg.model),
        cfg.temperature,
        cfg.max_tokens,
        json::escape_str(prompt),
    );
    let started = Instant::now();
    let mut last_err = String::new();
    for attempt in 0..=cfg.max_retries {
        match post_json(
            &cfg.endpoint,
            cfg.api_key.as_deref(),
            &payload,
            cfg.timeout_secs,
        ) {
            Ok(resp) if (200..300).contains(&resp.status) => {
                let (raw_text, in_tok, out_tok) = extract_chat_completion_text(&resp.body)?;
                let repaired_text = repair_open_weight_json(&raw_text);
                return Ok(CompletionOutcome {
                    raw_text,
                    repaired_text,
                    input_tokens: in_tok,
                    output_tokens: out_tok,
                    wall_ms: started.elapsed().as_millis() as u64,
                    retries: attempt,
                });
            }
            Ok(resp) if matches!(resp.status, 408 | 429 | 500 | 502 | 503 | 504) => {
                last_err = format!(
                    "HTTP {}: {}",
                    resp.status,
                    resp.body.chars().take(180).collect::<String>()
                );
                if attempt < cfg.max_retries {
                    let base_ms = resp
                        .retry_after_secs
                        .map(|s| s.min(60) * 1000)
                        .unwrap_or_else(|| (1u64 << attempt).min(16) * 1000);
                    let jitter_ms = ((worker_id.wrapping_mul(7919) + attempt * 313) % 750) as u64;
                    std::thread::sleep(Duration::from_millis(base_ms + jitter_ms));
                }
            }
            Ok(resp) => {
                return Err(format!(
                    "HTTP {} (non-retryable): {}",
                    resp.status,
                    resp.body.chars().take(240).collect::<String>()
                ));
            }
            Err(e) => {
                last_err = e;
                if attempt < cfg.max_retries {
                    let base_ms = (1u64 << attempt).min(16) * 800;
                    let jitter_ms = ((worker_id.wrapping_mul(7919) + attempt * 257) % 500) as u64;
                    std::thread::sleep(Duration::from_millis(base_ms + jitter_ms));
                }
            }
        }
    }
    Err(format!(
        "provider `{}` ({}) failed after {} retries: {last_err}",
        cfg.provider_name, cfg.model, cfg.max_retries
    ))
}

/// Load IDs of already-completed (`"status":"ok"`) tasks from complete newline-terminated lines.
pub fn load_completed_ids_crash_safe(out_jsonl: &Path) -> BTreeSet<String> {
    let mut done = BTreeSet::new();
    let Ok(raw) = fs::read_to_string(out_jsonl) else {
        return done;
    };
    // Discard trailing partial line lacking `\n` to prevent crash-corrupted resume entries.
    let safe_slice = match raw.rfind('\n') {
        Some(pos) => &raw[..=pos],
        None => return done,
    };
    for line in safe_slice.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        if json::extract_str_field(t, "status").as_deref() == Some("ok")
            && let Some(id) = json::extract_str_field(t, "id")
        {
            done.insert(id);
        }
    }
    done
}

/// Execute a full `tasks.jsonl` shard file against an OpenAI-compatible provider with bounded ConWIP
/// threads and crash-safe `--resume`. Emits `ds-fast`-compatible result JSONL rows.
pub fn run_openai_swarm(
    cfg: &ProviderConfig,
    tasks_jsonl: &Path,
    out_jsonl: &Path,
    resume: bool,
) -> Result<SwarmRunStats, String> {
    let raw_tasks = fs::read_to_string(tasks_jsonl)
        .map_err(|e| format!("failed to read {}: {e}", tasks_jsonl.display()))?;
    let completed = if resume {
        load_completed_ids_crash_safe(out_jsonl)
    } else {
        BTreeSet::new()
    };

    let mut queue = VecDeque::new();
    let mut total = 0usize;
    let mut resumed_skipped = 0usize;
    for line in raw_tasks.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        let id = json::extract_str_field(t, "id").unwrap_or_else(|| format!("shard-{}", total + 1));
        let Some(prompt) = json::extract_str_field(t, "prompt") else {
            continue;
        };
        total += 1;
        if completed.contains(&id) {
            resumed_skipped += 1;
            continue;
        }
        queue.push_back((id, prompt));
    }

    if let Some(parent) = out_jsonl.parent() {
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    if !resume {
        fs::write(out_jsonl, "").map_err(|e| format!("init {}: {e}", out_jsonl.display()))?;
    } else if out_jsonl.exists() {
        // Trim any crash-truncated trailing line before appending
        if let Ok(raw) = fs::read_to_string(out_jsonl)
            && !raw.is_empty()
            && !raw.ends_with('\n')
        {
            let clean = raw.rfind('\n').map_or("", |p| &raw[..=p]);
            let _ = fs::write(out_jsonl, clean);
        }
    }

    let started = Instant::now();
    let q_mutex = Mutex::new(queue);
    let out_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(out_jsonl)
        .map_err(|e| format!("open {}: {e}", out_jsonl.display()))?;
    let writer_mutex = Mutex::new(out_file);
    let latencies_mutex: Mutex<Vec<u64>> = Mutex::new(Vec::new());
    let ok_count = AtomicUsize::new(resumed_skipped);
    let fail_count = AtomicUsize::new(0);
    let in_tok_total = Mutex::new(0u64);
    let out_tok_total = Mutex::new(0u64);

    let workers = cfg
        .concurrency
        .min(total.saturating_sub(resumed_skipped).max(1));
    std::thread::scope(|s| {
        for worker_id in 0..workers {
            let q_ref = &q_mutex;
            let w_ref = &writer_mutex;
            let lat_ref = &latencies_mutex;
            let ok_ref = &ok_count;
            let fail_ref = &fail_count;
            let in_ref = &in_tok_total;
            let out_ref = &out_tok_total;
            s.spawn(move || {
                loop {
                    let next = {
                        let mut guard = q_ref.lock().unwrap_or_else(|e| e.into_inner());
                        guard.pop_front()
                    };
                    let Some((id, prompt)) = next else {
                        break;
                    };
                    let row = match chat_complete(cfg, &prompt, worker_id) {
                        Ok(res) => {
                            ok_ref.fetch_add(1, Ordering::Relaxed);
                            if let Ok(mut l) = lat_ref.lock() {
                                l.push(res.wall_ms);
                            }
                            if let Ok(mut t) = in_ref.lock() {
                                *t += res.input_tokens;
                            }
                            if let Ok(mut t) = out_ref.lock() {
                                *t += res.output_tokens;
                            }
                            format!(
                                "{{\"id\":{},\"status\":\"ok\",\"provider\":{},\"model\":{},\"wall_ms\":{},\"retries\":{},\"input_tokens\":{},\"output_tokens\":{},\"answer\":{}}}\n",
                                json::escape_str(&id),
                                json::escape_str(&cfg.provider_name),
                                json::escape_str(&cfg.model),
                                res.wall_ms,
                                res.retries,
                                res.input_tokens,
                                res.output_tokens,
                                json::escape_str(&res.repaired_text),
                            )
                        }
                        Err(err) => {
                            fail_ref.fetch_add(1, Ordering::Relaxed);
                            format!(
                                "{{\"id\":{},\"status\":\"fail\",\"provider\":{},\"model\":{},\"error\":{}}}\n",
                                json::escape_str(&id),
                                json::escape_str(&cfg.provider_name),
                                json::escape_str(&cfg.model),
                                json::escape_str(&err),
                            )
                        }
                    };
                    if let Ok(mut f) = w_ref.lock() {
                        let _ = f.write_all(row.as_bytes());
                        let _ = f.flush();
                    }
                }
            });
        }
    });

    let mut lats = latencies_mutex.into_inner().unwrap_or_default();
    lats.sort_unstable();
    let p50_ms = if lats.is_empty() {
        0
    } else {
        lats[lats.len() / 2]
    };

    Ok(SwarmRunStats {
        total,
        ok: ok_count.load(Ordering::Relaxed),
        failed: fail_count.load(Ordering::Relaxed),
        resumed_skipped,
        wall_ms: started.elapsed().as_millis() as u64,
        p50_ms,
        total_input_tokens: in_tok_total.into_inner().unwrap_or(0),
        total_output_tokens: out_tok_total.into_inner().unwrap_or(0),
    })
}

/// Probe whether a local Ollama instance is reachable at `127.0.0.1:11434` (fast 350ms timeout).
pub fn probe_local_ollama() -> Option<Vec<String>> {
    let addr = "127.0.0.1:11434".parse().ok()?;
    let mut stream = TcpStream::connect_timeout(&addr, Duration::from_millis(350)).ok()?;
    let _ = stream.set_read_timeout(Some(Duration::from_millis(600)));
    let _ = stream.set_write_timeout(Some(Duration::from_millis(350)));
    stream
        .write_all(b"GET /api/tags HTTP/1.1\r\nHost: 127.0.0.1:11434\r\nConnection: close\r\n\r\n")
        .ok()?;
    let mut raw = Vec::new();
    let _ = stream.read_to_end(&mut raw);
    let text = String::from_utf8_lossy(&raw);
    let (_, body) = text.split_once("\r\n\r\n")?;
    let mut models = Vec::new();
    let mut rest = body;
    while let Some(pos) = rest.find("\"name\":") {
        let slice = &rest[pos..];
        if let Some(name) = json::extract_str_field(slice, "name")
            && !models.contains(&name)
        {
            models.push(name);
        }
        rest = &rest[pos + "\"name\":".len()..];
    }
    Some(models)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::TcpListener;

    #[test]
    fn repairs_open_weight_think_fences_trailing_commas_and_confidence() {
        let raw = r#"<think>Let me analyze this carefully...</think>
Here is the audit result:
```json
{
  "findings": [
    {
      "file": "src/lib.rs",
      "lines": "L10-L15",
      "symbol": "parse",
      "confidence": 0.9,
      "summary": "utf-8 slice panic",
    },
    {
      "file": "src/util.rs",
      "lines": "L20",
      "symbol": "trim",
      "confidence": "8",
      "summary": "off by one",
    },
  ],
}
```"#;
        let repaired = repair_open_weight_json(raw);
        assert!(!repaired.contains("<think>"));
        assert!(!repaired.contains("```"));
        assert!(repaired.contains("\"confidence\": 9"));
        assert!(repaired.contains("\"confidence\": 8"));
        assert!(!repaired.contains(",\n    }"));
        assert!(!repaired.contains(",\n  ]"));

        // String integer "1" must remain 1 (NOT scaled to 10); "1.0" scales to 10
        let low_conf = r#"{"findings":[{"file":"a.rs","confidence":"1","summary":"low guess"}]}"#;
        assert!(repair_open_weight_json(low_conf).contains("\"confidence\":1"));

        // Odd quote and `{ x + 1 }` in prose before JSON must not derail extraction
        let noisy_prose = "Checked `\"` escaping in { x + 1 }.\n```json\n{\"findings\":[{\"file\":\"a.rs\",\"confidence\":8,\"summary\":\"broken ```fence```\",}]}\n```";
        let fixed_prose = repair_open_weight_json(noisy_prose);
        assert!(fixed_prose.contains("\"findings\""));
        assert!(fixed_prose.contains("broken ```fence```"));

        // Valid JSON mentioning `<think>` or `</think>` inside summary must remain intact
        let json_with_tag = r#"{"findings":[{"file":"src/p.rs","confidence":9,"summary":"unclosed <think> and stray </think> tag"}]}"#;
        let kept = repair_open_weight_json(json_with_tag);
        assert!(kept.contains("unclosed <think> and stray </think> tag"));
    }

    #[test]
    fn decodes_chunked_http_body_and_falls_back_to_reasoning_content() {
        let chunked = b"7\r\n{\"a\":1,\r\n6\r\n\"b\":2}\r\n0\r\n\r\n";
        let decoded = decode_chunked_body(chunked).unwrap();
        assert_eq!(String::from_utf8(decoded).unwrap(), r#"{"a":1,"b":2}"#);
        // Truncated chunked body without 0 terminator and huge hex overflow must return Err (never Ok or panic)
        assert!(decode_chunked_body(b"7\r\n{\"a\":1,\r\n").is_err());
        assert!(decode_chunked_body(b"").is_err());
        assert!(decode_chunked_body(b"ffffffffffffffff\r\nabc").is_err());

        let body = r#"{"choices":[{"message":{"content":"","reasoning_content":"{\"findings\":[]}"}}],"usage":{"prompt_tokens":120,"completion_tokens":34}}"#;
        let (text, in_t, out_t) = extract_chat_completion_text(body).unwrap();
        assert_eq!(text, r#"{"findings":[]}"#);
        assert_eq!((in_t, out_t), (120, 34));
    }

    #[test]
    fn curl_config_escaping_blocks_newlines_and_escapes_quotes() {
        assert!(curl_escape_config_val("abc\ndef").is_err());
        assert_eq!(
            curl_escape_config_val(r#"Bearer "k\1""#).unwrap(),
            r#""Bearer \"k\\1\"""#
        );
    }

    #[test]
    fn curl_output_parser_rejects_nonzero_exit_with_http_000_for_retry() {
        let err = parse_curl_output(
            false,
            Some(28),
            b"\n__DEEPBUG_HTTP_CODE__:000",
            b"curl: (28) Operation timed out",
        )
        .unwrap_err();
        assert!(err.contains("exit=Some(28)"));
        let err0 =
            parse_curl_output(true, Some(0), b"\n__DEEPBUG_HTTP_CODE__:000", b"").unwrap_err();
        assert!(err0.contains("HTTP 000"));
        let ok = parse_curl_output(
            true,
            Some(0),
            b"{\"ok\":true}\n__DEEPBUG_HTTP_CODE__:200",
            b"",
        )
        .unwrap();
        assert_eq!(ok.status, 200);
        assert_eq!(ok.body, "{\"ok\":true}");
    }

    #[test]
    fn runs_end_to_end_openai_swarm_against_local_chunked_mock_server_with_resume() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let served = std::sync::Arc::new(AtomicUsize::new(0));
        let served_bg = served.clone();
        let handle = std::thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let mut s = stream;
                let _ = s.set_read_timeout(Some(Duration::from_secs(2)));
                let mut req = Vec::new();
                let mut buf = [0u8; 4096];
                while let Ok(k) = s.read(&mut buf) {
                    if k == 0 {
                        break;
                    }
                    req.extend_from_slice(&buf[..k]);
                    if let Some(pos) = req.windows(4).position(|w| w == b"\r\n\r\n") {
                        let hdr = String::from_utf8_lossy(&req[..pos]);
                        let cl = hdr
                            .lines()
                            .find_map(|l| {
                                l.split_once(':')
                                    .filter(|(k, _)| k.eq_ignore_ascii_case("content-length"))
                                    .and_then(|(_, v)| v.trim().parse::<usize>().ok())
                            })
                            .unwrap_or(0);
                        if req.len() >= pos + 4 + cl {
                            break;
                        }
                    }
                }
                let n = served_bg.fetch_add(1, Ordering::Relaxed);
                let payload = r#"{"choices":[{"message":{"content":"<think>check</think>```json\n{\"findings\":[{\"file\":\"src/a.rs\",\"lines\":\"L5\",\"symbol\":\"foo\",\"confidence\":0.9,\"summary\":\"panic on empty\",}]}\n```"}}],"usage":{"prompt_tokens":100,"completion_tokens":25}}"#;
                let hex_len = format!("{:x}", payload.len());
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nTransfer-Encoding: chunked\r\n\r\n{hex_len}\r\n{payload}\r\n0\r\n\r\n"
                );
                let _ = s.write_all(resp.as_bytes());
                let _ = s.flush();
                let _ = s.shutdown(std::net::Shutdown::Both);
                if n >= 1 {
                    break;
                }
            }
        });

        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = env::temp_dir().join(format!("deepbug-prov-{nanos}"));
        fs::create_dir_all(&dir).unwrap();
        let tasks = dir.join("tasks.jsonl");
        let out = dir.join("results.jsonl");
        fs::write(
            &tasks,
            "{\"id\":\"s-1\",\"prompt\":\"audit 1\"}\n{\"id\":\"s-2\",\"prompt\":\"audit 2\"}\n",
        )
        .unwrap();
        // Pre-seed crash-truncated line to verify crash-safe resume
        let cfg = ProviderConfig {
            provider_name: "ollama".into(),
            endpoint: format!("http://{addr}/v1/chat/completions"),
            model: "qwen3-coder:30b".into(),
            api_key: None,
            max_tokens: 2048,
            temperature: 0.0,
            timeout_secs: 15,
            concurrency: 2,
            max_retries: 1,
        };

        let st = run_openai_swarm(&cfg, &tasks, &out, false).unwrap();
        assert_eq!(st.total, 2);
        assert_eq!(st.ok, 2);
        assert_eq!(st.failed, 0);
        assert_eq!(st.total_input_tokens, 200);
        assert_eq!(st.total_output_tokens, 50);

        // Append a truncated crash line and re-run with resume=true: 0 new HTTP requests should fire
        let mut f = OpenOptions::new().append(true).open(&out).unwrap();
        f.write_all(b"{\"id\":\"s-3\",\"status\":\"ok\",\"ans")
            .unwrap();
        drop(f);
        let st2 = run_openai_swarm(&cfg, &tasks, &out, true).unwrap();
        assert_eq!(st2.resumed_skipped, 2);
        assert_eq!(st2.ok, 2);
        assert_eq!(served.load(Ordering::Relaxed), 2);

        let _ = handle.join();
        let _ = fs::remove_dir_all(&dir);
    }
}
