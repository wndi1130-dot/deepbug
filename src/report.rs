//! Self-Contained Editorial HTML Evidence Dashboard (`report.html`, v3.0).
//!
//! Zero external CDN, zero external JS frameworks, zero tracking pixels — opens offline anywhere.
//! Synthesizes `@bcherny` Tip #11 (explanatory visual artifacts) + `@poteto` `/show-me-your-work`
//! (`decision_trail.tsv` timeline) + DeepSeek/GLM swarm critique (1-click "Copy as GitHub Issue /
//! PR Comment" buttons + visual Stage 0 -> 5 verification funnel SVG).

use std::fs;
use std::path::Path;

use crate::autopilot::TrailRow;
use crate::falsify::{FalsifyReport, FalsifyVerdict};
use crate::hunt::ConsensusCandidate;

#[derive(Debug, Clone)]
pub struct HtmlReportInput<'a> {
    pub slug: &'a str,
    pub eligibility: &'a str,
    pub files_indexed: usize,
    pub symbols_indexed: usize,
    pub shards_written: usize,
    pub shards_with_callees: usize,
    pub shards_with_callsites: usize,
    pub models_used: &'a [String],
    pub candidates: &'a [ConsensusCandidate],
    pub falsify: Option<&'a FalsifyReport>,
    pub trail_rows: &'a [TrailRow],
    pub repro_command: &'a str,
}

fn html_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 16);
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            c => out.push(c),
        }
    }
    out
}

fn build_funnel_svg(
    shards: usize,
    candidates: usize,
    consensus_both: usize,
    confirmed: Option<usize>,
    killed: Option<usize>,
) -> String {
    let stages: Vec<(&str, String, &str)> = vec![
        ("Stage 0", "Policy Cleared".into(), "#0B2A4A"),
        ("Stage 1", format!("{shards} Shards"), "#1B4965"),
        (
            "Stage 2",
            format!("{candidates} Ranked ({consensus_both} [BOTH])"),
            "#2C6E91",
        ),
        (
            "Stage 3",
            match (confirmed, killed) {
                (Some(c), Some(k)) => format!("{c} Confirmed / {k} Killed"),
                _ => "8-Gate Ready".into(),
            },
            if confirmed.is_some() {
                "#1B6B4A"
            } else {
                "#5C6B73"
            },
        ),
    ];
    let mut svg = String::from(
        "<svg viewBox=\"0 0 880 84\" width=\"100%\" height=\"84\" role=\"img\" aria-label=\"Verification Funnel\" xmlns=\"http://www.w3.org/2000/svg\">",
    );
    for (idx, (stage, label, fill)) in stages.iter().enumerate() {
        let x = 10 + idx * 218;
        svg.push_str(&format!(
            "<rect x=\"{x}\" y=\"10\" width=\"198\" height=\"64\" rx=\"8\" fill=\"{fill}\"/>\
             <text x=\"{}\" y=\"32\" fill=\"#E8EEF2\" font-size=\"11\" font-weight=\"600\" font-family=\"system-ui,sans-serif\">{}</text>\
             <text x=\"{}\" y=\"54\" fill=\"#FFFFFF\" font-size=\"13\" font-weight=\"700\" font-family=\"system-ui,sans-serif\">{}</text>",
            x + 14,
            html_escape(stage),
            x + 14,
            html_escape(label),
        ));
        if idx + 1 < stages.len() {
            let ax = x + 202;
            svg.push_str(&format!(
                "<text x=\"{ax}\" y=\"47\" fill=\"#7A8694\" font-size=\"16\" font-weight=\"700\">&#8594;</text>"
            ));
        }
    }
    svg.push_str("</svg>");
    svg
}

pub fn render_html_report(input: &HtmlReportInput<'_>) -> String {
    let both_count = input.candidates.iter().filter(|c| c.votes >= 2).count();
    let confirmed = input.falsify.map(|f| f.confirmed);
    let killed = input.falsify.map(|f| f.killed_fp);
    let funnel_svg = build_funnel_svg(
        input.shards_written,
        input.candidates.len(),
        both_count,
        confirmed,
        killed,
    );

    let models_badge = if input.models_used.is_empty() {
        "offline / custom".to_string()
    } else {
        input.models_used.join(" × ")
    };

    let mut cards = String::new();
    if let Some(frep) = input.falsify {
        for (i, e) in frep.entries.iter().enumerate() {
            let (badge_cls, badge_txt) = match e.verdict {
                FalsifyVerdict::ConfirmedBug => ("badge-ok", "CONFIRMED BUG"),
                FalsifyVerdict::KilledFp => ("badge-kill", "KILLED FP"),
                FalsifyVerdict::NeedsManualReview => ("badge-warn", "NEEDS REVIEW"),
            };
            let filter_tag = match e.verdict {
                FalsifyVerdict::ConfirmedBug => "confirmed",
                FalsifyVerdict::KilledFp => "killed",
                FalsifyVerdict::NeedsManualReview => "review",
            };
            let copy_md = format!(
                "### Potential defect in `{}:L{}` (`{}`)\n- **Signal**: votes={}, max_conf={}, falsifier={} (gate={})\n- **Summary**: {}\n- **Falsifier Analysis**: {}\n- **Reproduced with**: `{}`",
                e.file,
                e.line,
                e.symbol,
                e.votes,
                e.max_conf,
                e.verdict.as_str(),
                e.failed_gate,
                e.summary,
                e.reason,
                input.repro_command
            );
            let variant_html = if e.variant_note.is_empty() {
                String::new()
            } else {
                format!(
                    "<p class=\"meta\"><strong>Variant signal:</strong> {}</p>",
                    html_escape(&e.variant_note)
                )
            };
            cards.push_str(&format!(
                "<article class=\"card\" data-status=\"{filter_tag}\">\
                 <div class=\"card-head\">\
                   <div><span class=\"rank\">#{}</span> <code>{}:L{}</code> <span class=\"sym\">{}</span></div>\
                   <div class=\"badges\"><span class=\"badge {badge_cls}\">{badge_txt}</span>\
                   <span class=\"badge badge-neutral\">gate: {}</span>\
                   <span class=\"badge badge-neutral\">votes: {} · conf: {}</span></div>\
                 </div>\
                 <p class=\"summary\">{}</p>\
                 <p class=\"reason\"><strong>8-Gate Alibi D4 Falsifier:</strong> {} (callers: {}, formal: {}, P(bug)={:.2}, H={:.2}b, EVOI={}, {}ms)</p>\
                 {variant_html}\
                 <div class=\"actions\">\
                   <button type=\"button\" class=\"copy-btn\" data-copy=\"{}\">Copy as Issue / PR Comment</button>\
                 </div>\
                 </article>\n",
                i + 1,
                html_escape(&e.file),
                e.line,
                html_escape(&e.symbol),
                html_escape(&e.failed_gate),
                e.votes,
                e.max_conf,
                html_escape(&e.summary),
                html_escape(&e.reason),
                e.caller_count,
                html_escape(&e.formal_status),
                e.posterior_prob,
                e.epistemic_entropy_bits,
                html_escape(&e.evoi_action),
                e.latency_ms,
                html_escape(&copy_md),
            ));
        }
        // Preserve any remaining candidates beyond `max_candidates` falsifier cap
        for (offset, c) in input.candidates.iter().skip(frep.entries.len()).enumerate() {
            let rank = frep.entries.len() + offset + 1;
            let copy_md = format!(
                "### Candidate defect in `{}` (shard `{}`)\n- **Consensus**: votes={}, max_conf={} (exceeded falsifier cap)\n- **Summary**: {}\n- **Reproduced with**: `{}`",
                c.file, c.shard, c.votes, c.max_conf, c.summary, input.repro_command
            );
            cards.push_str(&format!(
                "<article class=\"card\" data-status=\"review\">\
                 <div class=\"card-head\">\
                   <div><span class=\"rank\">#{rank}</span> <code>{}</code></div>\
                   <div class=\"badges\"><span class=\"badge badge-warn\">UNFALSIFIED (CAP)</span>\
                   <span class=\"badge badge-neutral\">votes: {} · conf: {}</span></div>\
                 </div>\
                 <p class=\"summary\">{}</p>\
                 <div class=\"actions\">\
                   <button type=\"button\" class=\"copy-btn\" data-copy=\"{}\">Copy as Issue / PR Comment</button>\
                 </div>\
                 </article>\n",
                html_escape(&c.file),
                c.votes,
                c.max_conf,
                html_escape(&c.summary),
                html_escape(&copy_md),
            ));
        }
    } else {
        for (i, c) in input.candidates.iter().enumerate() {
            let (badge_cls, badge_txt) = if c.votes >= 2 {
                ("badge-ok", "MULTI-MODEL [BOTH]")
            } else {
                ("badge-warn", "SINGLE HIGH-CONF")
            };
            let filter_tag = if c.votes >= 2 { "confirmed" } else { "review" };
            let copy_md = format!(
                "### Candidate defect in `{}` (shard `{}`)\n- **Consensus**: votes={}, max_conf={}\n- **Summary**: {}\n- **Reproduced with**: `{}`",
                c.file, c.shard, c.votes, c.max_conf, c.summary, input.repro_command
            );
            cards.push_str(&format!(
                "<article class=\"card\" data-status=\"{filter_tag}\">\
                 <div class=\"card-head\">\
                   <div><span class=\"rank\">#{}</span> <code>{}</code></div>\
                   <div class=\"badges\"><span class=\"badge {badge_cls}\">{badge_txt}</span>\
                   <span class=\"badge badge-neutral\">votes: {} · conf: {}</span></div>\
                 </div>\
                 <p class=\"summary\">{}</p>\
                 <div class=\"actions\">\
                   <button type=\"button\" class=\"copy-btn\" data-copy=\"{}\">Copy as Issue / PR Comment</button>\
                 </div>\
                 </article>\n",
                i + 1,
                html_escape(&c.file),
                c.votes,
                c.max_conf,
                html_escape(&c.summary),
                html_escape(&copy_md),
            ));
        }
    }

    if cards.is_empty() {
        cards.push_str(
            "<div class=\"empty\">0 high-confidence bug candidates survived cross-family filtering (clean scan).</div>",
        );
    }

    let mut trail_html = String::new();
    for r in input.trail_rows {
        trail_html.push_str(&format!(
            "<tr><td><code>{}</code></td><td>{}</td><td><strong>{}</strong></td><td>{}</td><td>{}</td><td>{}ms</td></tr>\n",
            html_escape(&r.stage),
            html_escape(&r.decision),
            html_escape(&r.result),
            html_escape(&r.evidence),
            html_escape(&r.why),
            html_escape(&r.latency_ms),
        ));
    }

    let trail_section = if trail_html.is_empty() {
        String::new()
    } else {
        format!(
            "<section class=\"panel\">\
             <h2>Decision Trail (<code>decision_trail.tsv</code>)</h2>\
             <table><thead><tr><th>Stage</th><th>Decision</th><th>Result</th><th>Evidence</th><th>Reason</th><th>Latency</th></tr></thead>\
             <tbody>{trail_html}</tbody></table></section>"
        )
    };

    let falsify_kpi = match (confirmed, killed) {
        (Some(c), Some(k)) => format!("{c} confirmed / {k} FP killed"),
        _ => "not run (pass --falsify)".into(),
    };

    format!(
        r#"<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>deepbug v{ver} Evidence Report — {slug}</title>
<style>
:root {{
  --bg: #F6F4F0; --paper: #FFFFFF; --ink: #16202A; --muted: #5C6B73;
  --navy: #0B2A4A; --border: #DDD7CD; --ok: #1B6B4A; --kill: #9B2C2C; --warn: #975A16;
}}
body.dark {{
  --bg: #0F141A; --paper: #171E26; --ink: #E8EEF2; --muted: #9AA8B6;
  --navy: #4A90D9; --border: #2B3642; --ok: #38A169; --kill: #E53E3E; --warn: #D69E2E;
}}
* {{ box-sizing: border-box; }}
body {{ margin: 0; font-family: system-ui, -apple-system, Segoe UI, Roboto, sans-serif; background: var(--bg); color: var(--ink); line-height: 1.5; }}
.wrap {{ max-width: 1020px; margin: 0 auto; padding: 28px 20px 60px; }}
header {{ display: flex; justify-content: space-between; align-items: flex-start; gap: 16px; border-bottom: 2px solid var(--navy); padding-bottom: 16px; margin-bottom: 20px; }}
h1 {{ margin: 0 0 4px; font-size: 24px; color: var(--navy); }}
h2 {{ margin: 0 0 12px; font-size: 17px; color: var(--navy); }}
.sub {{ color: var(--muted); font-size: 14px; margin: 0; }}
.kpis {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(185px, 1fr)); gap: 12px; margin-bottom: 20px; }}
.kpi {{ background: var(--paper); border: 1px solid var(--border); border-radius: 10px; padding: 14px; }}
.kpi-label {{ font-size: 11px; text-transform: uppercase; letter-spacing: 0.05em; color: var(--muted); }}
.kpi-val {{ font-size: 19px; font-weight: 700; margin-top: 4px; }}
.panel {{ background: var(--paper); border: 1px solid var(--border); border-radius: 10px; padding: 16px; margin-bottom: 18px; overflow-x: auto; }}
.filters {{ display: flex; gap: 8px; flex-wrap: wrap; margin-bottom: 14px; }}
button {{ cursor: pointer; border: 1px solid var(--border); background: var(--paper); color: var(--ink); padding: 6px 12px; border-radius: 6px; font-size: 13px; }}
button.active {{ background: var(--navy); color: #FFF; border-color: var(--navy); }}
.card {{ background: var(--paper); border: 1px solid var(--border); border-radius: 10px; padding: 15px; margin-bottom: 12px; }}
.card-head {{ display: flex; justify-content: space-between; align-items: center; gap: 10px; flex-wrap: wrap; margin-bottom: 8px; }}
.rank {{ font-weight: 700; color: var(--navy); }}
.sym {{ color: var(--muted); font-size: 13px; margin-left: 6px; }}
.badges {{ display: flex; gap: 6px; flex-wrap: wrap; }}
.badge {{ font-size: 11px; font-weight: 700; padding: 2px 8px; border-radius: 999px; color: #FFF; }}
.badge-ok {{ background: var(--ok); }}
.badge-kill {{ background: var(--kill); }}
.badge-warn {{ background: var(--warn); }}
.badge-neutral {{ background: var(--muted); }}
.summary {{ margin: 6px 0; font-size: 14px; }}
.reason, .meta {{ margin: 6px 0; font-size: 13px; color: var(--muted); }}
.actions {{ margin-top: 10px; }}
.empty {{ padding: 24px; text-align: center; color: var(--ok); font-weight: 600; background: var(--paper); border: 1px solid var(--border); border-radius: 10px; }}
table {{ width: 100%; border-collapse: collapse; font-size: 13px; }}
th, td {{ text-align: left; padding: 8px; border-bottom: 1px solid var(--border); vertical-align: top; }}
th {{ color: var(--muted); font-size: 12px; text-transform: uppercase; }}
code {{ font-family: ui-monospace, SFMono-Regular, Consolas, monospace; font-size: 12.5px; }}
footer {{ margin-top: 28px; padding-top: 14px; border-top: 1px solid var(--border); font-size: 12.5px; color: var(--muted); }}
</style>
</head>
<body>
<div class="wrap">
  <header>
    <div>
      <h1>deepbug v{ver} — {slug}</h1>
      <p class="sub">Zero-unsafe neuro-symbolic bug audit · Models: <strong>{models}</strong> · Policy: <code>{elig}</code></p>
    </div>
    <button type="button" id="themeBtn">Toggle Dark</button>
  </header>

  <section class="kpis">
    <div class="kpi"><div class="kpi-label">Stage 0 Policy</div><div class="kpi-val">{elig}</div></div>
    <div class="kpi"><div class="kpi-label">Neuro-Symbolic Slice</div><div class="kpi-val">{shards} shards ({callees} cal / {sites} call)</div></div>
    <div class="kpi"><div class="kpi-label">Consensus Candidates</div><div class="kpi-val">{cands} ({both} [BOTH])</div></div>
    <div class="kpi"><div class="kpi-label">Stage 3 8-Gate Falsifier</div><div class="kpi-val">{falsify_kpi}</div></div>
  </section>

  <section class="panel">
    <h2>Verification Funnel (Zero-Noise Pipeline)</h2>
    {funnel_svg}
  </section>

  <section>
    <div class="filters">
      <button type="button" class="flt active" data-filter="all">All</button>
      <button type="button" class="flt" data-filter="confirmed">Confirmed / [BOTH]</button>
      <button type="button" class="flt" data-filter="review">Needs Review</button>
      <button type="button" class="flt" data-filter="killed">Killed FP</button>
    </div>
    {cards}
  </section>

  {trail_section}

  <footer>
    Reproduced by: <code>{repro}</code> · Indexed {files} files, {syms} symbols · Generated locally by <strong>deepbug v{ver}</strong> (zero external assets).
  </footer>
</div>
<script>
document.getElementById('themeBtn').addEventListener('click', function() {{
  document.body.classList.toggle('dark');
}});
document.querySelectorAll('.flt').forEach(function(btn) {{
  btn.addEventListener('click', function() {{
    document.querySelectorAll('.flt').forEach(function(b) {{ b.classList.remove('active'); }});
    btn.classList.add('active');
    var f = btn.getAttribute('data-filter');
    document.querySelectorAll('.card').forEach(function(c) {{
      c.style.display = (f === 'all' || c.getAttribute('data-status') === f) ? '' : 'none';
    }});
  }});
}});
document.querySelectorAll('.copy-btn').forEach(function(btn) {{
  btn.addEventListener('click', function() {{
    var txt = btn.getAttribute('data-copy') || '';
    if (navigator.clipboard && navigator.clipboard.writeText) {{
      navigator.clipboard.writeText(txt).then(function() {{
        btn.textContent = 'Copied!';
        setTimeout(function() {{ btn.textContent = 'Copy as Issue / PR Comment'; }}, 1500);
      }});
    }}
  }});
}});
</script>
</body>
</html>
"#,
        ver = env!("CARGO_PKG_VERSION"),
        slug = html_escape(input.slug),
        models = html_escape(&models_badge),
        elig = html_escape(input.eligibility),
        shards = input.shards_written,
        callees = input.shards_with_callees,
        sites = input.shards_with_callsites,
        cands = input.candidates.len(),
        both = both_count,
        falsify_kpi = html_escape(&falsify_kpi),
        funnel_svg = funnel_svg,
        cards = cards,
        trail_section = trail_section,
        repro = html_escape(input.repro_command),
        files = input.files_indexed,
        syms = input.symbols_indexed,
    )
}

pub fn write_html_report(path: &Path, input: &HtmlReportInput<'_>) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    }
    fs::write(path, render_html_report(input)).map_err(|e| format!("write html report: {e}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_self_contained_html_and_escapes_xss() {
        let cands = vec![ConsensusCandidate {
            votes: 2,
            max_conf: 9,
            shard: "s-01".into(),
            file: "src/<script>.rs".into(),
            summary: "[m c=9 fn L1] <b>panic</b>".into(),
        }];
        let html = render_html_report(&HtmlReportInput {
            slug: "org/repo",
            eligibility: "WIDE_OPEN",
            files_indexed: 10,
            symbols_indexed: 50,
            shards_written: 4,
            shards_with_callees: 3,
            shards_with_callsites: 2,
            models_used: &["deepseek-chat".into(), "qwen3-coder".into()],
            candidates: &cands,
            falsify: None,
            trail_rows: &[],
            repro_command: "deepbug hunt . --provider ollama",
        });
        assert!(html.contains("<!DOCTYPE html>"));
        assert!(html.contains("src/&lt;script&gt;.rs"));
        assert!(!html.contains("src/<script>.rs"));
        assert!(html.contains("Copy as Issue / PR Comment"));
        assert!(html.contains("<svg "));

        // Verify tail candidates beyond `frep.entries.len()` still appear in HTML
        let empty_frep = FalsifyReport {
            verifier_label: "mock".into(),
            candidates_in: 0,
            confirmed: 0,
            killed_fp: 0,
            needs_review: 0,
            kills_by_gate: std::collections::BTreeMap::new(),
            entries: Vec::new(),
        };
        let html_tail = render_html_report(&HtmlReportInput {
            slug: "org/repo",
            eligibility: "WIDE_OPEN",
            files_indexed: 1,
            symbols_indexed: 1,
            shards_written: 1,
            shards_with_callees: 1,
            shards_with_callsites: 0,
            models_used: &[],
            candidates: &cands,
            falsify: Some(&empty_frep),
            trail_rows: &[],
            repro_command: "deepbug hunt .",
        });
        assert!(html_tail.contains("UNFALSIFIED (CAP)"));
    }
}
