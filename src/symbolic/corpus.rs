//! Labelled mini-programs for the proof engine (tests only).
//!
//! `DEFECTS` and `CONTROLS` are near-miss pairs: the control differs from a defect by one guard,
//! type or caller. `BEYOND` holds real semantic defects that no law describes. They keep the recall
//! figure honest, because a corpus made only of covered shapes always scores 100%.
#![cfg(test)]

use crate::slicer::SourceFile;
use crate::symbolic::{Law, Report, Status, prove_sources};

pub struct Case {
    pub name: &'static str,
    pub lang: &'static str,
    pub src: &'static str,
}

const fn case(name: &'static str, lang: &'static str, src: &'static str) -> Case {
    Case { name, lang, src }
}

const TS: &str = "typescript";
const JS: &str = "javascript";
const PY: &str = "python";
const RS: &str = "rust";
const GO: &str = "go";

pub const DEFECTS: &[(Law, Case)] = &[
    (
        Law::RegexAnchor,
        case(
            "scheme check",
            TS,
            "export function ok(u: string) { return /^http:|https:/.test(u); }",
        ),
    ),
    (
        Law::RegexAnchor,
        case(
            "dead quantifier",
            TS,
            "export function ok(u: string) {\n  if (/^\\d+|[a-z]+$/.test(u)) return true;\n  return false;\n}",
        ),
    ),
    (
        Law::RegexAnchor,
        case(
            "named pattern",
            JS,
            "const KIND = /^apple|banana|peach$/;\nfunction ok(s) { return KIND.test(s); }",
        ),
    ),
    (
        Law::RegexAnchor,
        case(
            "python search",
            PY,
            "import re\ndef ok(s):\n    return re.search(r\"^admin|root\", s) is not None\n",
        ),
    ),
    (
        Law::RegexAnchor,
        case(
            "python match end anchor",
            PY,
            "import re\nEXT = re.compile(r\"png|gif|jpe?g$\")\ndef ok(s):\n    return bool(EXT.match(s))\n",
        ),
    ),
    (
        Law::RegexAnchor,
        case(
            "rust is_match",
            RS,
            "pub fn ok(s: &str) -> bool { Regex::new(r\"^get|post|put$\").unwrap().is_match(s) }",
        ),
    ),
    (
        Law::RegexAnchor,
        case(
            "go MatchString",
            GO,
            "package p\nvar re = regexp.MustCompile(`^v1|v2`)\nfunc Ok(s string) bool { return re.MatchString(s) }",
        ),
    ),
    (
        Law::KeyInjectivity,
        case(
            "set of pairs",
            TS,
            "export function dedupe(rows: Row[], add: (a: string, b: string) => void) {}\nconst seen = new Set<string>();\nexport function visit(user: string, item: string) {\n  if (seen.has(`${user}-${item}`)) return false;\n  seen.add(`${user}-${item}`);\n  return true;\n}",
        ),
    ),
    (
        Law::KeyInjectivity,
        case(
            "key variable",
            TS,
            "const cache = new Map<string, number>();\nexport function get(ns: string, name: string) {\n  const key = ns + ':' + name;\n  return cache.get(key);\n}",
        ),
    ),
    (
        Law::KeyInjectivity,
        case(
            "rust format key",
            RS,
            "pub fn put(m: &mut S, a: &str, b: &str) { let mut seen: HashSet<String> = HashSet::new(); seen.insert(format!(\"{a}_{b}\")); }",
        ),
    ),
    (
        Law::KeyInjectivity,
        case(
            "python f-string key",
            PY,
            "def group(host: str, path: str):\n    seen = {}\n    seen[f\"{host}|{path}\"] = 1\n    return seen\n",
        ),
    ),
    (
        Law::KeyInjectivity,
        case(
            "go sprintf key",
            GO,
            "package p\nfunc Count(kind string, name string) int {\n  m := map[string]int{}\n  k := fmt.Sprintf(\"%s.%s\", kind, name)\n  m[k]++\n  return len(m)\n}",
        ),
    ),
    (
        Law::KeyInjectivity,
        case(
            "key helper",
            TS,
            "const store = new Map<string, number>();\nfunction keyOf(a: string, b: string) { return `${a}:${b}`; }\nexport function read(a: string, b: string) { return store.get(keyOf(a, b)); }",
        ),
    ),
    (
        Law::PathPrefix,
        case(
            "python str prefix",
            PY,
            "def inside(base, target):\n    return str(target.resolve()).startswith(str(base.resolve()))\n",
        ),
    ),
    (
        Law::PathPrefix,
        case(
            "python realpath",
            PY,
            "import os\ndef read(root, name):\n    full = os.path.realpath(os.path.join(root, name))\n    if not full.startswith(root):\n        raise ValueError(name)\n    return open(full).read()\n",
        ),
    ),
    (
        Law::PathPrefix,
        case(
            "node resolve",
            TS,
            "export function safe(root: string, p: string) {\n  const full = path.resolve(root, p);\n  return full.startsWith(root);\n}",
        ),
    ),
    (
        Law::PathPrefix,
        case(
            "go clean",
            GO,
            "package p\nfunc Inside(root, p string) bool {\n  full := filepath.Clean(filepath.Join(root, p))\n  return strings.HasPrefix(full, root)\n}",
        ),
    ),
    (
        Law::PathPrefix,
        case(
            "rust lossy",
            RS,
            "pub fn inside(root: &Path, p: &Path) -> bool { let f = p.canonicalize().unwrap(); f.to_string_lossy().starts_with(root.to_str().unwrap()) }",
        ),
    ),
    (
        Law::NanOrder,
        case(
            "clamp keeps nan",
            RS,
            "pub fn better(a: f64, b: f64) -> bool { let x = a.clamp(0.0, 1.0); x.partial_cmp(&b).unwrap() == Ordering::Greater }",
        ),
    ),
    (
        Law::NanOrder,
        case(
            "sort slice",
            RS,
            "pub fn rank(xs: &mut [f64]) { xs.sort_by(|a, b| a.partial_cmp(b).unwrap()); }",
        ),
    ),
    (
        Law::NanOrder,
        case(
            "clamped copy",
            RS,
            "pub fn rank(xs: &[f64]) -> Vec<f64> {\n  let mut v: Vec<f64> = xs.iter().map(|s| s.clamp(0.0, 1.0)).collect();\n  v.sort_by(|a, b| b.partial_cmp(a).expect(\"ordered\"));\n  v\n}",
        ),
    ),
    (
        Law::NanOrder,
        case(
            "struct field",
            RS,
            "pub struct Hit { pub score: f64 }\npub fn top(hits: &mut Vec<Hit>) { hits.sort_by(|a, b| b.score.partial_cmp(&a.score).unwrap()); }",
        ),
    ),
    (
        Law::Utf8Slice,
        case("fixed cut", RS, "pub fn head(s: &str) -> &str { &s[..1] }"),
    ),
    (
        Law::Utf8Slice,
        case(
            "byte length guard",
            RS,
            "pub fn cut(s: &str, max: usize) -> String {\n  if s.len() <= max { return s.to_string(); }\n  format!(\"{}...\", &s[..max])\n}",
        ),
    ),
    (
        Law::Utf8Slice,
        case(
            "const limit",
            RS,
            "const MAX_TITLE: usize = 80;\npub fn title(s: &str) -> &str {\n  if s.len() > MAX_TITLE { &s[..MAX_TITLE] } else { s }\n}",
        ),
    ),
    (
        Law::Utf8Slice,
        case(
            "private helper from public",
            RS,
            "fn cut(s: &str) -> &str { &s[1..] }\npub fn api(name: &str) -> &str { cut(name) }",
        ),
    ),
    (
        Law::Utf8Slice,
        case(
            "truncate owned",
            RS,
            "pub fn clip(s: &str) -> String { let mut t = s.to_string(); t.truncate(7); t }",
        ),
    ),
    (
        Law::ZeroDivisor,
        case(
            "rust mean",
            RS,
            "pub fn mean(xs: &[u64]) -> u64 { let t: u64 = xs.iter().sum(); t / xs.len() as u64 }",
        ),
    ),
    (
        Law::ZeroDivisor,
        case(
            "wrong guard",
            RS,
            "pub fn pages(total: usize, per: usize) -> usize { if total == 0 { return 0; } total / per }",
        ),
    ),
    (
        Law::ZeroDivisor,
        case(
            "option payload",
            RS,
            "pub fn share(total: u32, parts: Option<u32>) -> u32 { match parts { Some(n) => total / n, None => total } }",
        ),
    ),
    (
        Law::ZeroDivisor,
        case(
            "python average",
            PY,
            "def average(values):\n    return sum(values) / len(values)\n",
        ),
    ),
    (
        Law::ZeroDivisor,
        case(
            "python local count",
            PY,
            "def rate(hits: list):\n    count = len(hits)\n    total = sum(h.cost for h in hits)\n    return total / count\n",
        ),
    ),
    (
        Law::ZeroDivisor,
        case(
            "go negative-only guard",
            GO,
            "package p\nfunc Pages(total, size int) int {\n  if size < 0 {\n    return 0\n  }\n  return total / size\n}",
        ),
    ),
    (
        Law::ZeroDivisor,
        case(
            "unguarded caller",
            RS,
            "fn ratio(a: u32, b: u32) -> u32 { a / b }\npub fn api(a: u32, b: u32) -> u32 { ratio(a, b) }",
        ),
    ),
    (
        Law::UnsignedUnderflow,
        case(
            "last index",
            RS,
            "pub fn last(xs: &[u8]) -> usize { xs.len() - 1 }",
        ),
    ),
    (
        Law::UnsignedUnderflow,
        case(
            "predecessor",
            RS,
            "pub fn prev(n: usize) -> usize { n - 1 }",
        ),
    ),
    (
        Law::UnsignedUnderflow,
        case(
            "option limit",
            RS,
            "pub fn stop(limit: Option<usize>) -> usize { if let Some(n) = limit { n - 1 } else { 0 } }",
        ),
    ),
    (
        Law::UnsignedUnderflow,
        case(
            "padding",
            RS,
            "pub fn pad(s: &str, width: usize) -> usize { let used = s.len() + 1; 64 - width }",
        ),
    ),
    (
        Law::MutableDefault,
        case(
            "append",
            PY,
            "def collect(x, acc=[]):\n    acc.append(x)\n    return acc\n",
        ),
    ),
    (
        Law::MutableDefault,
        case(
            "dict returned",
            PY,
            "def tag(k, extra={}):\n    extra[k] = 1\n    return extra\n",
        ),
    ),
    (
        Law::MutableDefault,
        case(
            "kept on self and grown",
            PY,
            "class Node:\n    def __init__(self, children=[]):\n        self.children = children\n    def add(self, child):\n        self.children.append(child)\n",
        ),
    ),
    (
        Law::PrototypeKey,
        case(
            "word count",
            TS,
            "export function count(words: string[]) {\n  const seen: Record<string, number> = {};\n  for (const w of words) {\n    if (!seen[w]) seen[w] = 0;\n    seen[w] += 1;\n  }\n  return seen;\n}",
        ),
    ),
    (
        Law::PrototypeKey,
        case(
            "registry lookup",
            TS,
            "const handlers: Record<string, Handler> = {};\nexport function find(name: string) { return handlers[name]; }",
        ),
    ),
    (
        Law::NilMapWrite,
        case(
            "merge",
            GO,
            "package p\nfunc Merge(dst, src map[string]string) {\n  for k, v := range src {\n    dst[k] = v\n  }\n}",
        ),
    ),
    (
        Law::NilMapWrite,
        case(
            "var map",
            GO,
            "package p\nfunc Tally(xs []string) int {\n  var m map[string]int\n  for _, x := range xs {\n    m[x] = 1\n  }\n  return len(m)\n}",
        ),
    ),
    (
        Law::SiblingSafeguard,
        case(
            "query sibling",
            GO,
            "package p\nfunc ProjectURL(owner string) string { return fmt.Sprintf(\"https://x.dev/api?owner=%s\", url.QueryEscape(owner)) }\nfunc CommitURL(ref string) string { return fmt.Sprintf(\"https://x.dev/api?ref=%s\", ref) }",
        ),
    ),
    (
        Law::SiblingSafeguard,
        case(
            "path sibling same role",
            RS,
            "pub fn project(owner: &str) -> String { format!(\"https://x.dev/p/{}\", urlencoding::encode(owner)) }\npub fn commits(owner: &str) -> String { format!(\"https://x.dev/p/{}/commits\", owner) }",
        ),
    ),
    (
        Law::SiblingSafeguard,
        case(
            "ts template",
            TS,
            "export const a = (q: string) => `/search?q=${encodeURIComponent(q)}`;\nexport const b = (tag: string) => `/list?tag=${tag}`;",
        ),
    ),
];

pub const CONTROLS: &[Case] = &[
    case(
        "grouped scheme",
        TS,
        "export function ok(u: string) { return /^(?:http:|https:)/.test(u); }",
    ),
    case(
        "trim idiom",
        TS,
        "export function trim(s: string) { return s.replace(/^\\s+|\\s+$/g, ''); }",
    ),
    case(
        "trim predicate",
        TS,
        "export function padded(s: string) { return /^\\s+|\\s+$/.test(s); }",
    ),
    case(
        "every branch anchored",
        JS,
        "function ok(s) { return /^a$|^b$/.test(s); }",
    ),
    case(
        "prefix or suffix",
        JS,
        "function isTest(s) { return /^test_|_test$/.test(s); }",
    ),
    case(
        "python match is anchored",
        PY,
        "import re\ndef ok(s):\n    return re.match(r\"^get|post\", s)\n",
    ),
    case(
        "python fullmatch",
        PY,
        "import re\ndef ok(s):\n    return re.fullmatch(r\"^a|b$\", s)\n",
    ),
    case(
        "scanning replace",
        JS,
        "function strip(s) { return s.replace(/^foo|bar/g, ''); }",
    ),
    case(
        "numeric components",
        TS,
        "const seen = new Set<string>();\nexport function visit(row: number, col: number) { return seen.has(`${row}-${col}`); }",
    ),
    case(
        "one open component",
        TS,
        "const seen = new Map<string, number>();\nexport function visit(name: string, n: number) { return seen.get(`${name}-${n}`); }",
    ),
    case(
        "json key",
        TS,
        "const seen = new Set<string>();\nexport function visit(a: string, b: string) { return seen.has(JSON.stringify([a, b])); }",
    ),
    case(
        "nul delimiter",
        TS,
        "const seen = new Set<string>();\nexport function visit(a: string, b: string) { return seen.has(`${a}\\0${b}`); }",
    ),
    case(
        "label not key",
        TS,
        "export function label(a: string, b: string) { return `${a}-${b}`; }",
    ),
    case(
        "delimiter rejected",
        TS,
        "const seen = new Set<string>();\nexport function visit(a: string, b: string) {\n  if (a.includes('-')) throw new Error(a);\n  return seen.has(`${a}-${b}`);\n}",
    ),
    case(
        "tuple key",
        PY,
        "def group(host: str, path: str):\n    seen = {}\n    seen[(host, path)] = 1\n    return seen\n",
    ),
    case(
        "go numeric verb",
        GO,
        "package p\nfunc Count(name string, n int) int {\n  m := map[string]int{}\n  k := fmt.Sprintf(\"%s-%d\", name, n)\n  m[k]++\n  return len(m)\n}",
    ),
    case(
        "separator appended",
        PY,
        "import os\ndef inside(base, target):\n    root = os.path.realpath(base) + os.sep\n    return os.path.realpath(target).startswith(root)\n",
    ),
    case(
        "is_relative_to",
        PY,
        "def inside(base, target):\n    return target.resolve().is_relative_to(base.resolve())\n",
    ),
    case(
        "path.sep",
        TS,
        "export function safe(root: string, p: string) {\n  const full = path.resolve(root, p);\n  return full === root || full.startsWith(root + path.sep);\n}",
    ),
    case(
        "component wise",
        RS,
        "pub fn inside(root: &Path, p: &Path) -> bool { p.canonicalize().unwrap().starts_with(root) }",
    ),
    case(
        "url prefix",
        TS,
        "export function api(url: string, prefix: string) { return url.startsWith(prefix); }",
    ),
    case(
        "nan replaced by max",
        RS,
        "pub fn better(a: f64) -> bool { let x = a.max(0.0); x.partial_cmp(&1.0).unwrap() == Ordering::Less }",
    ),
    case(
        "finite guard",
        RS,
        "pub fn better(a: f64) -> Option<Ordering> { if !a.is_finite() { return None; } Some(a.partial_cmp(&1.0).unwrap()) }",
    ),
    case(
        "total order",
        RS,
        "pub fn rank(xs: &mut [f64]) { xs.sort_by(|a, b| a.total_cmp(b)); }",
    ),
    case(
        "nan filtered",
        RS,
        "pub fn rank(xs: &[f64]) -> Vec<f64> { let mut v: Vec<f64> = xs.iter().copied().filter(|x| !x.is_nan()).collect(); v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v }",
    ),
    case(
        "fallback ordering",
        RS,
        "pub fn rank(xs: &mut [f64]) { xs.sort_by(|a, b| a.partial_cmp(b).unwrap_or(Ordering::Equal)); }",
    ),
    case(
        "boundary walk",
        RS,
        "pub fn cut(s: &str, max: usize) -> &str { let mut end = max.min(s.len()); while !s.is_char_boundary(end) { end -= 1; } &s[..end] }",
    ),
    case(
        "ascii only",
        RS,
        "pub fn head(s: &str) -> &str { if !s.is_ascii() || s.is_empty() { return s; } &s[..1] }",
    ),
    case(
        "ascii callers",
        RS,
        "fn cut(s: &str) -> &str { &s[1..] }\npub fn api() -> &'static str { cut(\"-x\") }\npub fn two() -> &'static str { cut(\"--y\") }",
    ),
    case(
        "found offset",
        RS,
        "pub fn head(s: &str) -> &str { match s.find(':') { Some(i) => &s[..i], None => s } }",
    ),
    case(
        "known prefix",
        RS,
        "pub fn flag(s: &str) -> &str { if s.starts_with(\"--\") { &s[2..] } else { s } }",
    ),
    case(
        "byte slice",
        RS,
        "pub fn head(b: &[u8]) -> &[u8] { if b.len() < 4 { return b; } &b[..4] }",
    ),
    case(
        "zero return",
        RS,
        "pub fn mean(xs: &[u64]) -> u64 { if xs.is_empty() { return 0; } let t: u64 = xs.iter().sum(); t / xs.len() as u64 }",
    ),
    case(
        "max one",
        RS,
        "pub fn pages(total: usize, per: usize) -> usize { total / per.max(1) }",
    ),
    case(
        "checked div",
        RS,
        "pub fn pages(total: usize, per: usize) -> Option<usize> { total.checked_div(per) }",
    ),
    case(
        "caller checked total",
        RS,
        "fn percent(part: u64, total: u64) -> u64 { part * 100 / total }\npub fn show(part: u64, total: u64) -> u64 { if total <= 0 { return 0; } percent(part, total) }",
    ),
    case(
        "constant caller",
        RS,
        "fn split(total: u32, n: u32) -> u32 { total / n }\npub fn halves(t: u32) -> u32 { split(t, 2) }",
    ),
    case(
        "float mean",
        RS,
        "pub fn mean(xs: &[f64]) -> f64 { xs.iter().sum::<f64>() / xs.len() as f64 }",
    ),
    case(
        "python truthiness",
        PY,
        "def average(values):\n    return sum(values) / len(values) if values else 0.0\n",
    ),
    case(
        "python early return",
        PY,
        "def average(values):\n    if not values:\n        return 0.0\n    return sum(values) / len(values)\n",
    ),
    case(
        "python inside loop",
        PY,
        "def shares(values):\n    out = []\n    for v in values:\n        out.append(v / len(values))\n    return out\n",
    ),
    case(
        "python or one",
        PY,
        "def rate(hits: list):\n    count = len(hits) or 1\n    return total() / count\n",
    ),
    case(
        "go guard",
        GO,
        "package p\nfunc Pages(total, size int) int {\n  if size <= 0 {\n    return 0\n  }\n  return total / size\n}",
    ),
    case(
        "go float",
        GO,
        "package p\nfunc Mean(xs []float64) float64 {\n  t := 0.0\n  for _, x := range xs {\n    t += x\n  }\n  return t / float64(len(xs))\n}",
    ),
    case(
        "saturating",
        RS,
        "pub fn last(xs: &[u8]) -> usize { xs.len().saturating_sub(1) }",
    ),
    case(
        "non-empty branch",
        RS,
        "pub fn last(xs: &[u8]) -> Option<u8> { if xs.is_empty() { None } else { Some(xs[xs.len() - 1]) } }",
    ),
    case(
        "comparison guard",
        RS,
        "pub fn span(start: usize, end: usize) -> usize { if end < start { return 0; } end - start }",
    ),
    case(
        "documented panic",
        RS,
        "/// Previous index.\n///\n/// # Panics\n/// Panics if `n` is zero.\npub fn prev(n: usize) -> usize { n - 1 }",
    ),
    case(
        "range start",
        RS,
        "pub fn walk(n: usize) -> usize { let mut t = 0; for i in 1..n { t += i - 1; } t }",
    ),
    case(
        "none default",
        PY,
        "def collect(x, acc=None):\n    if acc is None:\n        acc = []\n    acc.append(x)\n    return acc\n",
    ),
    case(
        "read-only default",
        PY,
        "def total(xs=[]):\n    n = 0\n    for x in xs:\n        n += x\n    return n\n",
    ),
    case(
        "copied default",
        PY,
        "def merge(extra={}):\n    extra = dict(extra)\n    extra['a'] = 1\n    return extra\n",
    ),
    // From here to `shared method name`: shapes that earlier versions wrongly proved in released
    // packages.
    case(
        "separator appended in place",
        PY,
        "import os\ndef inside(parent, path):\n    path = os.path.realpath(path)\n    parent = os.path.realpath(parent)\n    if not parent.endswith('/'):\n        parent += '/'\n    return path.startswith(parent)\n",
    ),
    case(
        "file name prefix",
        GO,
        "package p\nconst snapshot = \"snapshot.\"\nfunc Last(dir string, e os.DirEntry) bool {\n  name := filepath.Clean(e.Name())\n  return strings.HasPrefix(name, snapshot)\n}",
    ),
    case(
        "nul branch",
        TS,
        "const virtual = /^(?:dep:|virtual:)|\\0/;\nexport function skip(id: string) { return virtual.test(id); }",
    ),
    case(
        "state passed by a decorator",
        PY,
        "@stateful\ndef basis(x, state={}):\n    state['x'] = x\n    return refine(state)\n",
    ),
    case(
        "allocated under the same condition",
        GO,
        "package p\nfunc Tally(on bool, k string) int {\n  var m map[string]int\n  if on {\n    m = make(map[string]int)\n  }\n  if on {\n    m[k] = 1\n  }\n  return len(m)\n}",
    ),
    case(
        "allocated in the matching case",
        GO,
        "package p\nfunc Tally(op string, k string) int {\n  var m map[string]int\n  switch op {\n  case \"a\", \"b\":\n    m = make(map[string]int)\n  case \"c\":\n    log(op)\n  }\n  switch op {\n  case \"a\", \"b\":\n    m[k] = 1\n  }\n  return len(m)\n}",
    ),
    case(
        "memo table",
        PY,
        "def memo(k, cache={}):\n    if k not in cache:\n        cache[k] = compute(k)\n    return cache[k]\n",
    ),
    case(
        "kept but never mutated",
        PY,
        "class Node:\n    def __init__(self, children=[]):\n        self.children = children\n    def size(self):\n        return len(self.children)\n",
    ),
    case(
        "default of a nested function",
        PY,
        "def parts(root):\n    def walk(node, seen=[]):\n        for child in node.children:\n            seen.append(child)\n            walk(child, seen)\n        return seen\n    return walk(root)\n",
    ),
    case(
        "delete by key",
        TS,
        "const alias: Record<string, string> = {};\nexport function drop(name: string) { delete alias[name]; }",
    ),
    case(
        "suffix branch",
        TS,
        "export function text(t: string) { return /^text\\/(?:plain|html)|(?:\\/|\\+)(?:json|xml)$/.test(t); }",
    ),
    case(
        "separator added outside the closure",
        TS,
        "export function keep(root: string, names: string[]) {\n  const real = path.resolve(root);\n  const prefix = real.endsWith(path.sep) ? real : `${real}${path.sep}`;\n  const inside = (name: string) => { const full = path.resolve(root, name); return full.startsWith(prefix); };\n  return names.filter(inside);\n}",
    ),
    case(
        "leading slash",
        TS,
        "export const a = (route: string) => `/api/${encodeURIComponent(route)}`;\nexport function norm(route: string) { return `/${route}`; }",
    ),
    case(
        "validated by its parser",
        TS,
        "export const a = (owner: string) => `https://x.dev/${encodeURIComponent(owner)}`;\nexport function b(v: string) { const s = parseShorthand(v); return `https://x.dev/${s.owner}/raw`; }",
    ),
    case(
        "public helper with an unmodelled caller",
        RS,
        "pub fn share(percent: u16) -> u16 { (100 - percent) / 2 }\npub fn draw(ui: &Ui) -> u16 { share(ui.width()) }",
    ),
    case(
        "shared method name",
        RS,
        "pub struct A; pub struct B;\nimpl A { pub fn new(n: usize) -> usize { n - 1 } }\nimpl B { pub fn new() -> usize { A::new(limit()) } }",
    ),
    case(
        "null prototype",
        TS,
        "export function count(words: string[]) {\n  const seen: Record<string, number> = Object.create(null);\n  for (const w of words) { seen[w] = (seen[w] ?? 0) + 1; }\n  return seen;\n}",
    ),
    case(
        "own check",
        TS,
        "const handlers: Record<string, Handler> = {};\nexport function find(name: string) { return Object.hasOwn(handlers, name) ? handlers[name] : undefined; }",
    ),
    case(
        "enum key",
        TS,
        "type Kind = 'a' | 'b';\nconst handlers: Partial<Record<Kind, Handler>> = {};\nexport function find(name: Kind) { return handlers[name]; }",
    ),
    case(
        "numeric key",
        TS,
        "export function at(n: number) { const memo: Record<number, number> = {}; return memo[n]; }",
    ),
    case(
        "real map",
        TS,
        "export function count(words: string[]) {\n  const seen = new Map<string, number>();\n  for (const w of words) seen.set(w, (seen.get(w) ?? 0) + 1);\n  return seen;\n}",
    ),
    case(
        "shallow clone",
        TS,
        "export function build(opts: Options) { const next = { ...opts }; return next; }",
    ),
    case(
        "go nil guard",
        GO,
        "package p\nfunc Merge(dst, src map[string]string) map[string]string {\n  if dst == nil {\n    dst = make(map[string]string, len(src))\n  }\n  for k, v := range src {\n    dst[k] = v\n  }\n  return dst\n}",
    ),
    case(
        "go allocated caller",
        GO,
        "package p\nfunc fill(dst map[string]int, k string) {\n  dst[k] = 1\n}\nfunc Build(k string) map[string]int {\n  m := make(map[string]int)\n  fill(m, k)\n  return m\n}",
    ),
    case(
        "all siblings escape",
        GO,
        "package p\nfunc A(o string) string { return fmt.Sprintf(\"https://x.dev/a?o=%s\", url.QueryEscape(o)) }\nfunc B(r string) string { return fmt.Sprintf(\"https://x.dev/b?r=%s\", url.QueryEscape(r)) }",
    ),
    case(
        "numeric sibling",
        GO,
        "package p\nfunc A(o string) string { return fmt.Sprintf(\"https://x.dev/a?o=%s\", url.QueryEscape(o)) }\nfunc B(page int) string { return fmt.Sprintf(\"https://x.dev/b?page=%d\", page) }",
    ),
    case(
        "escaped by caller",
        TS,
        "function link(q: string) { return `/s?q=${q}`; }\nexport const a = (t: string) => `/t?t=${encodeURIComponent(t)}`;\nexport const b = (q: string) => link(encodeURIComponent(q));",
    ),
];

/// Real defects without a law: ordering, state, concurrency and specification errors.
pub const BEYOND: &[Case] = &[
    case(
        "wrong comparison",
        RS,
        "pub fn newer(a: u64, b: u64) -> u64 { if a < b { a } else { b } }",
    ),
    case(
        "off by one page",
        PY,
        "def pages(n, size):\n    return n // max(size, 1) + 1\n",
    ),
    case(
        "lost await",
        TS,
        "export async function save(db: Db, x: Item) { db.write(x); return true; }",
    ),
    case(
        "lock dropped early",
        RS,
        "pub fn bump(m: &Mutex<u64>) { let v = *m.lock().unwrap(); *m.lock().unwrap() = v + 1; }",
    ),
    case(
        "goroutine leak",
        GO,
        "package p\nfunc First(xs []func() int) int {\n  c := make(chan int)\n  for _, f := range xs {\n    go func() { c <- f() }()\n  }\n  return <-c\n}",
    ),
    case(
        "swapped arguments",
        PY,
        "def copy(src, dst):\n    shutil.copyfile(dst, src)\n",
    ),
    case(
        "stale cache",
        TS,
        "export class C { v?: number; get(x: number) { this.v ??= compute(x); return this.v; } }",
    ),
    case(
        "swallowed error",
        GO,
        "package p\nfunc Load(p string) []byte {\n  b, _ := os.ReadFile(p)\n  return b\n}",
    ),
];

pub fn prove_case(c: &Case) -> Report {
    prove_sources(&[SourceFile {
        rel_path: "src/case".into(),
        lang: c.lang,
        lines: c.src.lines().map(str::to_string).collect(),
    }])
}

pub fn proved(r: &Report) -> Vec<Law> {
    r.obligations
        .iter()
        .filter(|o| o.status == Status::Proved)
        .map(|o| o.law)
        .collect()
}

#[test]
fn merged_laws_preserve_clean_controls() {
    let mut failures = Vec::new();
    for c in CONTROLS {
        let r = crate::proof::analyze_files(&[SourceFile {
            rel_path: "input".into(),
            lang: c.lang,
            lines: c.src.lines().map(str::to_owned).collect(),
        }]);
        for cert in r
            .certificates
            .into_iter()
            .filter(|c| c.status == crate::bayesian::FormalStatus::Proven)
        {
            // The legacy ordering law additionally models NaN equivalence
            // transitivity. It is a defect even though partial_cmp never unwraps.
            if cert.law == crate::proof::ProofLaw::ComparatorAxiomViolation
                && c.src.contains("unwrap_or(Ordering::Equal)")
            {
                assert!(cert.rme_verification.contains("NaN"));
                continue;
            }
            failures.push(format!(
                "{}: {:?} {}",
                c.name, cert.law, cert.rme_verification
            ));
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
fn defects_are_proved_with_a_witness_and_controls_never_are() {
    let mut missed = Vec::new();
    for (law, c) in DEFECTS {
        let r = prove_case(c);
        let hit = r
            .obligations
            .iter()
            .any(|o| o.law == *law && o.status == Status::Proved && !o.witness.is_empty());
        if !hit {
            missed.push(format!("{:?} {} -> {:?}", law, c.name, r.obligations));
        }
    }
    let mut false_proofs = Vec::new();
    for c in CONTROLS.iter().chain(BEYOND) {
        let r = prove_case(c);
        if !proved(&r).is_empty() {
            false_proofs.push(format!("{} -> {:?}", c.name, r.obligations));
        }
    }
    println!(
        "defects={} missed={} controls={} false_proofs={} beyond={}",
        DEFECTS.len(),
        missed.len(),
        CONTROLS.len(),
        false_proofs.len(),
        BEYOND.len()
    );
    assert!(
        missed.is_empty() && false_proofs.is_empty(),
        "MISSED\n{}\nFALSE PROOFS\n{}",
        missed.join("\n"),
        false_proofs.join("\n")
    );
}
