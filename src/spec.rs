//! Strict, bounded JSON for untrusted obligations, candidate replies and test cases.
//! The permissive provider field extractor is inappropriate for proof inputs.
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Value {
    Object(BTreeMap<String, Value>),
    Array(Vec<Value>),
    Text(String),
    Number(String),
    Bool(bool),
    Null,
}

impl Value {
    pub(crate) fn get(&self, key: &str) -> Option<&Value> {
        match self {
            Self::Object(map) => map.get(key),
            _ => None,
        }
    }
    pub(crate) fn text(&self) -> Result<&str, String> {
        match self {
            Self::Text(s) => Ok(s),
            _ => Err("expected JSON string".into()),
        }
    }
    pub(crate) fn field(&self, k: &str) -> Result<&str, String> {
        self.get(k)
            .ok_or_else(|| format!("missing field {k}"))?
            .text()
    }
    pub(crate) fn array(&self) -> Result<&[Value], String> {
        match self {
            Self::Array(a) => Ok(a),
            _ => Err("expected JSON array".into()),
        }
    }
    pub(crate) fn only(&self, keys: &[&str]) -> Result<(), String> {
        let Self::Object(map) = self else {
            return Err("expected JSON object".into());
        };
        if let Some(k) = map.keys().find(|k| !keys.contains(&k.as_str())) {
            return Err(format!("unknown field {k}"));
        }
        Ok(())
    }
}

struct Reader<'a>(&'a str);

impl Reader<'_> {
    fn take(&mut self, c: char) -> bool {
        self.0 = self.0.trim_start_matches([' ', '\r', '\n', '\t']);
        if let Some(t) = self.0.strip_prefix(c) {
            self.0 = t;
            true
        } else {
            false
        }
    }
    fn string(&mut self) -> Option<String> {
        if !self.take('"') {
            return None;
        }
        let mut chars = self.0.chars();
        let mut result = String::new();
        let hex = |it: &mut std::str::Chars<'_>| {
            (0..4).try_fold(0u32, |n, _| Some(n * 16 + it.next()?.to_digit(16)?))
        };
        loop {
            let c = chars.next()?;
            match c {
                '"' => {
                    self.0 = chars.as_str();
                    return Some(result);
                }
                '\\' => result.push(match chars.next()? {
                    a @ ('"' | '\\' | '/') => a,
                    'n' => '\n',
                    't' => '\t',
                    'r' => '\r',
                    'f' => '\x0c',
                    'b' => '\x08',
                    'u' => {
                        let high = hex(&mut chars)?;
                        let code = if (0xd800..=0xdbff).contains(&high) {
                            if chars.next()? != '\\' || chars.next()? != 'u' {
                                return None;
                            }
                            let low = hex(&mut chars)?;
                            if !(0xdc00..=0xdfff).contains(&low) {
                                return None;
                            }
                            0x10000 + ((high - 0xd800) << 10) + low - 0xdc00
                        } else {
                            high
                        };
                        char::from_u32(code)?
                    }
                    _ => return None,
                }),
                c if c < ' ' => return None,
                _ => result.push(c),
            }
        }
    }
    fn value(&mut self, depth: usize) -> Option<Value> {
        if depth > 32 {
            return None;
        }
        if self.take('{') {
            let mut map = BTreeMap::new();
            if !self.take('}') {
                loop {
                    let key = self.string()?;
                    if !self.take(':') || map.insert(key, self.value(depth + 1)?).is_some() {
                        return None;
                    }
                    if self.take('}') {
                        break;
                    }
                    if !self.take(',') {
                        return None;
                    }
                }
            }
            return Some(Value::Object(map));
        }
        if self.take('[') {
            let mut a = Vec::new();
            if !self.take(']') {
                loop {
                    a.push(self.value(depth + 1)?);
                    if self.take(']') {
                        break;
                    }
                    if !self.take(',') {
                        return None;
                    }
                }
            }
            return Some(Value::Array(a));
        }
        if self.0.starts_with('"') {
            return self.string().map(Value::Text);
        }
        for (literal, value) in [
            ("true", Value::Bool(true)),
            ("false", Value::Bool(false)),
            ("null", Value::Null),
        ] {
            if let Some(t) = self.0.strip_prefix(literal) {
                self.0 = t;
                return Some(value);
            }
        }
        let bytes = self.0.as_bytes();
        let mut n = usize::from(bytes.first() == Some(&b'-'));
        let digits = |i: &mut usize| {
            let start = *i;
            while bytes.get(*i).is_some_and(u8::is_ascii_digit) {
                *i += 1;
            }
            *i > start
        };
        if bytes.get(n) == Some(&b'0') {
            n += 1;
        } else if !digits(&mut n) {
            return None;
        }
        if bytes.get(n) == Some(&b'.') {
            n += 1;
            if !digits(&mut n) {
                return None;
            }
        }
        if matches!(bytes.get(n), Some(b'e' | b'E')) {
            n += 1;
            if matches!(bytes.get(n), Some(b'+' | b'-')) {
                n += 1;
            }
            if !digits(&mut n) {
                return None;
            }
        }
        let (number, rest) = self.0.split_at(n);
        self.0 = rest;
        Some(Value::Number(number.into()))
    }
}

pub(crate) fn parse(raw: &str) -> Result<Value, String> {
    if raw.len() > 4 * 1024 * 1024 {
        return Err("JSON input exceeds 4 MiB".into());
    }
    let mut reader = Reader(raw.strip_prefix('\u{feff}').unwrap_or(raw));
    reader
        .value(0)
        .filter(|_| reader.0.trim_matches([' ', '\r', '\n', '\t']).is_empty())
        .ok_or_else(|| {
            format!(
                "invalid or duplicate JSON at byte {}",
                raw.len() - reader.0.len()
            )
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rejects_ambiguous_and_trailing_inputs() {
        for bad in [
            r#"{"x":1,"x":2}"#,
            r#"["\q"]"#,
            r#""\uD800""#,
            "01",
            "1.",
            "[false,]",
            "{} x",
            "-",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
        assert_eq!(
            parse(r#" {"v":["\ud83d\ude80",null,-0.0,true]} "#)
                .unwrap()
                .get("v")
                .unwrap()
                .array()
                .unwrap()[0]
                .text()
                .unwrap(),
            "🚀"
        );
    }
}
