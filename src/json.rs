//! Minimal zero-dependency JSON escaping, unescaping & field extraction helpers.

pub fn escape_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn str_array(items: &[String]) -> String {
    let inner: Vec<String> = items.iter().map(|s| escape_str(s)).collect();
    format!("[{}]", inner.join(","))
}

fn parse_hex4(chars: &mut std::str::Chars<'_>) -> Option<u16> {
    let mut val = 0u16;
    for _ in 0..4 {
        let ch = chars.next()?;
        let digit = ch.to_digit(16)? as u16;
        val = (val << 4) | digit;
    }
    Some(val)
}

/// Unescape a JSON string body starting immediately AFTER the opening `"` quote.
/// Returns `(decoded_string, bytes_consumed_including_closing_quote)` if valid.
pub fn parse_json_string_at(after_open_quote: &str) -> Option<(String, usize)> {
    let mut out = String::new();
    let mut chars = after_open_quote.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => {
                let esc = chars.next()?;
                match esc {
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    'b' => out.push('\u{0008}'),
                    'f' => out.push('\u{000C}'),
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    '/' => out.push('/'),
                    'u' => {
                        let code = parse_hex4(&mut chars)?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            // UTF-16 surrogate pair
                            let mut look = chars.clone();
                            if look.next() == Some('\\')
                                && look.next() == Some('u')
                                && let Some(low) = parse_hex4(&mut look)
                                && (0xDC00..=0xDFFF).contains(&low)
                            {
                                chars = look;
                                let cp = 0x10000
                                    + (((u32::from(code) - 0xD800) << 10)
                                        | (u32::from(low) - 0xDC00));
                                if let Some(ch) = char::from_u32(cp) {
                                    out.push(ch);
                                }
                            } else {
                                out.push('\u{FFFD}');
                            }
                        } else if let Some(ch) = char::from_u32(u32::from(code)) {
                            out.push(ch);
                        } else {
                            out.push('\u{FFFD}');
                        }
                    }
                    other => out.push(other),
                }
            }
            '"' => {
                let consumed = after_open_quote.len() - chars.as_str().len();
                return Some((out, consumed));
            }
            other => out.push(other),
        }
    }
    None
}

/// Find the value slice immediately after `"key":` at a JSON object key boundary (outside string values).
pub fn find_key_value_slice<'a>(json_text: &'a str, key: &str) -> Option<&'a str> {
    let bytes = json_text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            let after_q = &json_text[i + 1..];
            if let Some((decoded, consumed)) = parse_json_string_at(after_q) {
                let end_pos = i + 1 + consumed;
                let rest = json_text[end_pos..].trim_start();
                if let Some(after_colon) = rest.strip_prefix(':') {
                    if decoded == key {
                        return Some(after_colon.trim_start());
                    }
                    // Continue scanning after the colon
                    let adv = json_text.len() - after_colon.len();
                    i = adv;
                    continue;
                }
                i = end_pos;
                continue;
            }
        }
        i += 1;
    }
    None
}

/// Extract a string field `"key":"value"` from a JSON object/JSONL record (no external deps).
pub fn extract_str_field(line: &str, key: &str) -> Option<String> {
    let val = find_key_value_slice(line, key)?;
    let after_q = val.strip_prefix('"')?;
    parse_json_string_at(after_q).map(|(s, _)| s)
}

/// Extract an unsigned integer field `"key":123` (or `"key":"123"`) from a JSON object.
pub fn extract_u64_field(line: &str, key: &str) -> Option<u64> {
    let val = find_key_value_slice(line, key)?;
    let stripped = val.strip_prefix('"').unwrap_or(val);
    let digits: String = stripped
        .chars()
        .take_while(|c| c.is_ascii_digit())
        .collect();
    if digits.is_empty() {
        None
    } else {
        digits.parse().ok()
    }
}

/// Extract a floating-point field `"key":12.34` from a JSON object.
pub fn extract_f64_field(line: &str, key: &str) -> Option<f64> {
    let val = find_key_value_slice(line, key)?;
    let num: String = val
        .chars()
        .take_while(|c| c.is_ascii_digit() || matches!(c, '.' | '-' | '+' | 'e' | 'E'))
        .collect();
    if num.is_empty() {
        None
    } else {
        num.parse().ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrips_escaped_string_field_and_unicode() {
        let raw = format!(
            r#"{{"event":{},"note":"a\"b\nc\/d\u003ce\uD83D\uDE80","n":42,"f":3.5}}"#,
            escape_str("test_ev")
        );
        assert_eq!(extract_str_field(&raw, "event").as_deref(), Some("test_ev"));
        assert_eq!(
            extract_str_field(&raw, "note").as_deref(),
            Some("a\"b\nc/d<e\u{1F680}")
        );
        assert_eq!(extract_u64_field(&raw, "n"), Some(42));
        assert_eq!(extract_f64_field(&raw, "f"), Some(3.5));
    }

    #[test]
    fn ignores_matching_key_inside_string_value() {
        let raw = r#"{"prompt":"return {\"status\":\"bad\"}","status":"ok"}"#;
        assert_eq!(extract_str_field(raw, "status").as_deref(), Some("ok"));
    }
}
