#![forbid(unsafe_code)]
//! `deepbug` v5.0 — Zero-unsafe, zero-dependency autonomous neuro-symbolic OSS bug hunter.

use deepbug::autopilot;
use deepbug::bayesian::{self, CorrelationMatrix, DetectorSignal, EvoiPolicy, FormalStatus};
use deepbug::bench::{self, AblateBackend, AblateConfig, BenchFormat};
use deepbug::entropy;
use deepbug::falsify::{self, FalsifyBackend, FalsifyOptions};
use deepbug::hunt::{self, HuntBackend, HuntConfig};
use deepbug::proof;
use deepbug::provider::{self, ProviderConfig};
use deepbug::slicer::{self, SliceOptions};
use deepbug::{json, pipeline, policy, variant};

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

fn default_ds_fast_bin() -> PathBuf {
    env::var_os("DEEPBUG_SWARM_BIN")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            if cfg!(windows) {
                PathBuf::from("ds-fast.exe")
            } else {
                PathBuf::from("ds-fast")
            }
        })
}

fn print_usage() {
    eprintln!(
        "deepbug {} — Autonomous Neuro-Symbolic Open-Weight OSS Bug Hunter\n\
         USAGE:\n\
         \x20 deepbug doctor [<repo_dir>]\n\
         \x20 deepbug prove <repo_dir|source> [--json]\n\
         \x20 deepbug lean-verify <dir|source|spec.json> [--json] [--emit file.lean] [--timeout-ms N]\n\
         \x20 deepbug solve [repo|source] [--file REL] [--task TEXT] [--candidates K] [--max-rounds N] [--dry-run] [--json]\n\
         \x20     See deepbug solve --help for providers, pinned commands, property cases and the Lean gate.\n\
         \x20 deepbug entropy <repo_dir> [--top N] [--json]\n\
         \x20 deepbug calibrate --signals <lane:0|1[:conf],...> [--formal proven|discharged|neutral]\n\
         \x20 deepbug policy-gate <repo_dir> [<repo_dir2> ...] [--slug <owner/repo>]\n\
         \x20 deepbug slice <repo_dir> --slug <owner/repo> --out <tasks.jsonl> [--max-shards N] [--raw] [--no-contracts] [--math-lift]\n\
         \x20 deepbug hunt <repo_dir> --slug <owner/repo> --out-dir <dir> [OPTIONS]\n\
         \x20     [--provider ollama|vllm|sglang|deepseek|glm|openrouter|together|fireworks|groq|openai|custom|ds-fast]\n\
         \x20     [--base-url <url>] [--model <id>] [--model-b <id2>] [--api-key-env <ENV>]\n\
         \x20     [--max-shards N] [--max-tokens N] [--concurrency N] [--timeout S]\n\
         \x20     [--ds-fast <exe>] [--falsify] [--falsify-model <id>] [--raw] [--dry-run] [--no-github] [--no-html]\n\
         \x20 deepbug falsify <repo_dir> (--consensus <consensus.json> | --results <r1.jsonl> [...]) --out <falsified.json>\n\
         \x20     [--provider ...] [--base-url <url>] [--model <id>] [--api-key-env <ENV>] [--ds-fast <exe>]\n\
         \x20     [--deterministic-only] [--max-candidates N] [--keep-comments] [--trail <decision_trail.tsv>]\n\
         \x20 deepbug verify-loop <repo_dir> --repro-test <rel_path> --test-cmd <cmd>\n\
         \x20     [--patch-cmd <cmd>] [--full-suite <cmd>] [--max-iters N] [--trail <decision_trail.tsv>]\n\
         \x20 deepbug ablate <repo_dir> --slug <owner/repo> --out-dir <dir> [--max-shards N]\n\
         \x20     [--provider ...] [--base-url <url>] [--model <id>] [--ds-fast <exe>] [--dry-run]\n\
         \x20 deepbug variant <repo_dir> --needle <str> [--peer-dir <subpath>] [--safeguard <str>]\n\
         \x20 deepbug falsify-packet <repo_dir> --file <rel_path> --line <N> --symbol <name> --claim <text> [--keep-comments]\n\
         \x20 deepbug consensus <results1.jsonl> [<results2.jsonl> ...]\n\
         \x20 deepbug sarif --slug <owner/repo> --out <report.sarif> <results1.jsonl> [<results2.jsonl> ...]\n\
         \x20 deepbug bench <telemetry.jsonl> [--markdown | --json]\n\
         \x20 deepbug trail <decision_trail.tsv>\n\
         ENV:\n\
         \x20 DEEPSEEK_API_KEY / OPENROUTER_API_KEY / ZHIPU_API_KEY / TOGETHER_API_KEY / OPENAI_API_KEY\n\
         \x20 DEEPBUG_SWARM_BIN  Optional external JSONL swarm runner executable (`ds-fast`).",
        env!("CARGO_PKG_VERSION")
    );
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        print_usage();
        return ExitCode::from(2);
    }

    match args[1].as_str() {
        "-h" | "--help" | "help" => {
            print_usage();
            ExitCode::SUCCESS
        }
        "-V" | "--version" => {
            println!("deepbug {}", env!("CARGO_PKG_VERSION"));
            ExitCode::SUCCESS
        }
        "doctor" => {
            let repo = args.get(2).map(PathBuf::from);
            println!("{}", autopilot::run_doctor(repo.as_deref()));
            ExitCode::SUCCESS
        }
        "solve" => match deepbug::solve::cli(&args[2..]) {
            Ok((out, ok)) => {
                println!("{out}");
                ExitCode::from(u8::from(!ok))
            }
            Err(e) => {
                eprintln!("solve: {e}");
                ExitCode::from(2)
            }
        },
        "lean-verify" => match deepbug::lean_bridge::cli(&args[2..]) {
            Ok((out, ok)) => {
                println!("{out}");
                ExitCode::from(u8::from(!ok))
            }
            Err(e) => {
                eprintln!("lean-verify: {e}");
                ExitCode::from(2)
            }
        },
        "prove" => {
            if args.len() < 3 {
                print_usage();
                return ExitCode::from(2);
            }
            let path = PathBuf::from(&args[2]);
            let mut as_json = false;
            for flag in args.iter().skip(3) {
                match flag.as_str() {
                    "--json" => as_json = true,
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                }
            }
            let rep = match proof::analyze_path(&path) {
                Ok(rep) => rep,
                Err(e) => {
                    eprintln!("prove: {e}");
                    return ExitCode::from(2);
                }
            };
            if as_json {
                println!("{}", proof::report_to_json(&rep));
            } else {
                println!("{}", proof::report_to_markdown(&rep));
            }
            ExitCode::SUCCESS
        }
        "entropy" => {
            if args.len() < 3 {
                print_usage();
                return ExitCode::from(2);
            }
            let repo_dir = PathBuf::from(&args[2]);
            let mut top_n: usize = 20;
            let mut as_json = false;
            let mut i = 3;
            while i < args.len() {
                match args[i].as_str() {
                    "--top" if i + 1 < args.len() => {
                        top_n = args[i + 1].parse().unwrap_or(20);
                        i += 2;
                    }
                    "--json" => {
                        as_json = true;
                        i += 1;
                    }
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                }
            }
            let rep = entropy::analyze_repo(&repo_dir);
            if as_json {
                println!("{}", entropy::report_to_json(&rep, top_n));
            } else {
                println!("{}", entropy::report_to_markdown(&rep, top_n));
            }
            ExitCode::SUCCESS
        }
        "calibrate" => {
            let mut signals_raw = String::new();
            let mut formal = FormalStatus::Neutral;
            let mut has_comments = false;
            let mut alibi_stripped: Option<bool> = None;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--signals" if i + 1 < args.len() => {
                        signals_raw = args[i + 1].clone();
                        i += 2;
                    }
                    "--formal" => {
                        let Some(val) = args.get(i + 1) else {
                            eprintln!(
                                "missing value for --formal (expected proven|discharged|neutral)"
                            );
                            return ExitCode::from(2);
                        };
                        formal = match val.to_ascii_lowercase().as_str() {
                            "proven" => FormalStatus::Proven,
                            "discharged" => FormalStatus::Discharged,
                            "neutral" => FormalStatus::Neutral,
                            bad => {
                                eprintln!(
                                    "invalid --formal value: {bad} (expected proven|discharged|neutral)"
                                );
                                return ExitCode::from(2);
                            }
                        };
                        i += 2;
                    }
                    "--comments" => {
                        has_comments = true;
                        i += 1;
                    }
                    "--alibi-stripped" => {
                        let Some(val) = args.get(i + 1) else {
                            eprintln!(
                                "missing value for --alibi-stripped (expected true|false|bug|clean|1|0)"
                            );
                            return ExitCode::from(2);
                        };
                        alibi_stripped = match val.to_ascii_lowercase().as_str() {
                            "1" | "true" | "yes" | "bug" => Some(true),
                            "0" | "false" | "no" | "clean" => Some(false),
                            bad => {
                                eprintln!("invalid --alibi-stripped value: {bad}");
                                return ExitCode::from(2);
                            }
                        };
                        i += 2;
                    }
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                }
            }
            let mut signals = Vec::new();
            for item in signals_raw.split(',').filter(|s| !s.trim().is_empty()) {
                let raw = item.trim();
                let parse_flag = |tok: &str| -> Option<bool> {
                    match tok.trim().to_ascii_lowercase().as_str() {
                        "1" | "true" | "yes" | "bug" => Some(true),
                        "0" | "false" | "no" | "clean" => Some(false),
                        _ => None,
                    }
                };
                // Parse from right to preserve colons in model tags (e.g. `qwen3-coder:30b:1:9`).
                // Try 3-field `<lane>:<flag>:<conf>` FIRST so conf `0` or `1` is never misread as `<flag>`!
                let parsed = if let Some((rest, last)) = raw.rsplit_once(':') {
                    let three_field = if let Ok(conf) = last.trim().parse::<u32>()
                        && let Some((lane, flag_tok)) = rest.rsplit_once(':')
                        && let Some(flag) = parse_flag(flag_tok)
                        && !lane.trim().is_empty()
                        && !lane.trim().starts_with(':')
                        && !lane.trim().ends_with(':')
                    {
                        Some((lane.trim(), flag, conf))
                    } else {
                        None
                    };
                    if three_field.is_some() {
                        three_field
                    } else if let Some(flag) = parse_flag(last)
                        && !rest.trim().is_empty()
                        && !rest.trim().starts_with(':')
                        && !rest.trim().ends_with(':')
                    {
                        Some((rest.trim(), flag, 9u32))
                    } else {
                        None
                    }
                } else {
                    None
                };
                let Some((lane, flagged, conf)) = parsed else {
                    eprintln!(
                        "invalid --signals item `{raw}`: expected `<lane>:<0|1|true|false>[:<conf>]`"
                    );
                    return ExitCode::from(2);
                };
                signals.push(DetectorSignal::with_confidence(
                    bayesian::default_profile_for_label(lane),
                    flagged,
                    conf,
                ));
            }
            let res = bayesian::calibrate_with_confounder(
                &signals,
                formal,
                &CorrelationMatrix::empirical_default(),
                EvoiPolicy::default(),
                has_comments,
                alibi_stripped,
            );
            println!("{}", bayesian::calibration_to_json(&res));
            ExitCode::SUCCESS
        }
        "trail" => {
            if args.len() < 3 {
                print_usage();
                return ExitCode::from(2);
            }
            match autopilot::render_trail_summary(&PathBuf::from(&args[2])) {
                Ok(out) => {
                    println!("{out}");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("trail error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "policy-gate" => {
            if args.len() < 3 {
                print_usage();
                return ExitCode::from(2);
            }
            let mut dirs: Vec<PathBuf> = Vec::new();
            let mut slug: Option<String> = None;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--slug" if i + 1 < args.len() => {
                        slug = Some(args[i + 1].clone());
                        i += 2;
                    }
                    other if other.starts_with('-') => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                    dir => {
                        dirs.push(PathBuf::from(dir));
                        i += 1;
                    }
                }
            }
            if dirs.is_empty() {
                print_usage();
                return ExitCode::from(2);
            }
            if slug.is_some() && dirs.len() > 1 {
                eprintln!("error: --slug can only be used with a single <repo_dir>");
                return ExitCode::from(2);
            }
            for dir in &dirs {
                let mut rep = policy::audit_repo(dir);
                if let Some(ref s) = slug
                    && !matches!(
                        rep.eligibility,
                        policy::Eligibility::HardBlocked | policy::Eligibility::HumanDescOnly
                    )
                {
                    let effective_slug = hunt::resolve_canonical_slug(s);
                    if rep.is_sparse_checkout {
                        hunt::fetch_remote_policy_docs(&effective_slug, &mut rep);
                    }
                    if !matches!(
                        rep.eligibility,
                        policy::Eligibility::HardBlocked | policy::Eligibility::HumanDescOnly
                    ) {
                        hunt::fetch_org_policy_docs(&effective_slug, &mut rep);
                    }
                    if !matches!(
                        rep.eligibility,
                        policy::Eligibility::HardBlocked | policy::Eligibility::HumanDescOnly
                    ) {
                        hunt::check_pr_openness(&effective_slug, &mut rep);
                        hunt::check_autoclose_bot(&effective_slug, &mut rep);
                    }
                }
                println!("{}", policy::report_to_json(&rep));
            }
            ExitCode::SUCCESS
        }
        "slice" => {
            if args.len() < 3 {
                print_usage();
                return ExitCode::from(2);
            }
            let repo_dir = PathBuf::from(&args[2]);
            let mut slug = String::from("unknown/repo");
            let mut out = PathBuf::from("tasks.jsonl");
            let mut max_shards: usize = 30;
            let mut raw_baseline = false;
            let mut inject_contracts = true;
            let mut math_lift = false;
            let mut i = 3;
            while i < args.len() {
                match args[i].as_str() {
                    "--slug" if i + 1 < args.len() => {
                        slug = args[i + 1].clone();
                        i += 2;
                    }
                    "--out" if i + 1 < args.len() => {
                        out = PathBuf::from(&args[i + 1]);
                        i += 2;
                    }
                    "--max-shards" => {
                        let Some(val) = args.get(i + 1) else {
                            eprintln!("missing value for --max-shards");
                            return ExitCode::from(2);
                        };
                        match val.parse::<usize>() {
                            Ok(n) if n > 0 => max_shards = n,
                            _ => {
                                eprintln!(
                                    "invalid --max-shards value: {val} (expected positive integer)"
                                );
                                return ExitCode::from(2);
                            }
                        }
                        i += 2;
                    }
                    "--raw" => {
                        raw_baseline = true;
                        i += 1;
                    }
                    "--math-lift" => {
                        math_lift = true;
                        i += 1;
                    }
                    "--no-contracts" => {
                        inject_contracts = false;
                        i += 1;
                    }
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                }
            }
            match slicer::generate_shards_with_options(
                &repo_dir,
                &slug,
                &out,
                SliceOptions {
                    max_shards,
                    raw_baseline,
                    inject_contracts,
                    math_lift,
                },
            ) {
                Ok(st) => {
                    println!(
                        "{{\"status\":\"ok\",\"slug\":{},\"raw_baseline\":{},\"files_indexed\":{},\"symbols_indexed\":{},\"shards_written\":{},\"shards_with_callees\":{},\"shards_with_callsites\":{},\"out\":{}}}",
                        json::escape_str(&slug),
                        raw_baseline,
                        st.files_indexed,
                        st.symbols_indexed,
                        st.shards_written,
                        st.shards_with_callees,
                        st.shards_with_callsites,
                        json::escape_str(&out.display().to_string())
                    );
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("slice error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "variant" => {
            if args.len() < 3 {
                print_usage();
                return ExitCode::from(2);
            }
            let repo_dir = PathBuf::from(&args[2]);
            let mut peer_dir: Option<String> = None;
            let mut needle = String::new();
            let mut safeguard: Option<String> = None;
            let mut i = 3;
            while i < args.len() {
                match args[i].as_str() {
                    "--peer-dir" if i + 1 < args.len() => {
                        peer_dir = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--needle" if i + 1 < args.len() => {
                        needle = args[i + 1].clone();
                        i += 2;
                    }
                    "--safeguard" if i + 1 < args.len() => {
                        safeguard = Some(args[i + 1].clone());
                        i += 2;
                    }
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                }
            }
            if needle.is_empty() {
                eprintln!("--needle is required");
                return ExitCode::from(2);
            }
            match variant::variant_scan(
                &repo_dir,
                peer_dir.as_deref(),
                &needle,
                safeguard.as_deref(),
            ) {
                Ok(out) => {
                    println!("{out}");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("variant error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "falsify-packet" => {
            if args.len() < 3 {
                print_usage();
                return ExitCode::from(2);
            }
            let repo_dir = PathBuf::from(&args[2]);
            let mut rel_file = String::new();
            let mut target_line: usize = 1;
            let mut symbol = String::new();
            let mut claim = String::new();
            let mut strip_comments = true;
            let mut i = 3;
            while i < args.len() {
                match args[i].as_str() {
                    "--file" if i + 1 < args.len() => {
                        rel_file = args[i + 1].clone();
                        i += 2;
                    }
                    "--line" if i + 1 < args.len() => {
                        target_line = args[i + 1].parse().unwrap_or(1);
                        i += 2;
                    }
                    "--symbol" if i + 1 < args.len() => {
                        symbol = args[i + 1].clone();
                        i += 2;
                    }
                    "--claim" if i + 1 < args.len() => {
                        claim = args[i + 1].clone();
                        i += 2;
                    }
                    "--keep-comments" => {
                        strip_comments = false;
                        i += 1;
                    }
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                }
            }
            if rel_file.is_empty() || symbol.is_empty() || claim.is_empty() {
                eprintln!("--file, --symbol, and --claim are required");
                return ExitCode::from(2);
            }
            match variant::build_falsify_packet(
                &repo_dir,
                &rel_file,
                target_line,
                &symbol,
                &claim,
                strip_comments,
            ) {
                Ok(out) => {
                    println!("{out}");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("falsify-packet error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "falsify" => {
            if args.len() < 3 {
                print_usage();
                return ExitCode::from(2);
            }
            let repo_dir = PathBuf::from(&args[2]);
            let mut consensus_file: Option<PathBuf> = None;
            let mut result_files: Vec<PathBuf> = Vec::new();
            let mut out_file = PathBuf::from("falsified.json");
            let mut max_candidates = 10usize;
            let mut strip_comments = true;
            let mut deterministic_only = false;
            let mut provider_name: Option<String> = None;
            let mut base_url: Option<String> = None;
            let mut model: Option<String> = None;
            let mut api_key_env: Option<String> = None;
            let mut ds_fast_bin = default_ds_fast_bin();
            let mut ds_fast_explicit = false;
            let mut trail_path: Option<PathBuf> = None;
            let mut i = 3;
            while i < args.len() {
                match args[i].as_str() {
                    "--consensus" if i + 1 < args.len() => {
                        consensus_file = Some(PathBuf::from(&args[i + 1]));
                        i += 2;
                    }
                    "--results" if i + 1 < args.len() => {
                        i += 1;
                        while i < args.len() && !args[i].starts_with('-') {
                            result_files.push(PathBuf::from(&args[i]));
                            i += 1;
                        }
                    }
                    "--out" if i + 1 < args.len() => {
                        out_file = PathBuf::from(&args[i + 1]);
                        i += 2;
                    }
                    "--max-candidates" if i + 1 < args.len() => {
                        max_candidates = args[i + 1].parse().unwrap_or(10);
                        i += 2;
                    }
                    "--keep-comments" => {
                        strip_comments = false;
                        i += 1;
                    }
                    "--deterministic-only" => {
                        deterministic_only = true;
                        i += 1;
                    }
                    "--provider" if i + 1 < args.len() => {
                        provider_name = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--base-url" if i + 1 < args.len() => {
                        base_url = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--model" if i + 1 < args.len() => {
                        model = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--api-key-env" if i + 1 < args.len() => {
                        api_key_env = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--ds-fast" if i + 1 < args.len() => {
                        ds_fast_bin = PathBuf::from(&args[i + 1]);
                        ds_fast_explicit = true;
                        i += 2;
                    }
                    "--trail" if i + 1 < args.len() => {
                        trail_path = Some(PathBuf::from(&args[i + 1]));
                        i += 2;
                    }
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                }
            }
            if consensus_file.is_none() && result_files.is_empty() {
                eprintln!("either --consensus <file> or --results <file...> is required");
                return ExitCode::from(2);
            }
            let backend = if deterministic_only {
                FalsifyBackend::DeterministicOnly
            } else if provider_name.as_deref() == Some("ds-fast")
                || (ds_fast_explicit && provider_name.is_none() && base_url.is_none())
            {
                FalsifyBackend::DsFast {
                    bin: ds_fast_bin,
                    model: model.unwrap_or_else(|| "flash".into()),
                }
            } else if provider_name.is_some() || base_url.is_some() {
                let pname = provider_name.as_deref().unwrap_or("custom");
                match ProviderConfig::from_args(
                    pname,
                    base_url.as_deref(),
                    model.as_deref(),
                    api_key_env.as_deref(),
                    Some(2048),
                    Some(1),
                    180,
                ) {
                    Ok(pcfg) => FalsifyBackend::OpenAi(Box::new(pcfg)),
                    Err(e) => {
                        eprintln!("falsify provider error: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            } else {
                FalsifyBackend::DeterministicOnly
            };
            let opts = FalsifyOptions {
                repo_dir,
                max_candidates,
                strip_comments,
                backend,
                trail_path,
            };
            let res = if let Some(cpath) = consensus_file {
                match fs::read_to_string(&cpath) {
                    Ok(txt) => falsify::falsify_from_consensus_json(&txt, &opts),
                    Err(e) => Err(format!("read {}: {e}", cpath.display())),
                }
            } else {
                let refs: Vec<&std::path::Path> =
                    result_files.iter().map(PathBuf::as_path).collect();
                falsify::falsify_from_result_files(&refs, &opts)
            };
            match res {
                Ok(rep) => {
                    let out_json = falsify::report_to_json(&rep);
                    if let Some(parent) = out_file.parent()
                        && !parent.as_os_str().is_empty()
                    {
                        let _ = fs::create_dir_all(parent);
                    }
                    if let Err(e) = fs::write(&out_file, format!("{out_json}\n")) {
                        eprintln!("write falsified report error: {e}");
                        return ExitCode::FAILURE;
                    }
                    println!("{out_json}");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("falsify error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "verify-loop" => {
            if args.len() < 3 {
                print_usage();
                return ExitCode::from(2);
            }
            let repo_dir = PathBuf::from(&args[2]);
            let mut repro_test = String::new();
            let mut test_cmd = String::new();
            let mut patch_cmd: Option<String> = None;
            let mut full_suite: Option<String> = None;
            let mut max_iters: usize = 3;
            let mut trail_path: Option<PathBuf> = None;
            let mut i = 3;
            while i < args.len() {
                match args[i].as_str() {
                    "--repro-test" if i + 1 < args.len() => {
                        repro_test = args[i + 1].clone();
                        i += 2;
                    }
                    "--test-cmd" if i + 1 < args.len() => {
                        test_cmd = args[i + 1].clone();
                        i += 2;
                    }
                    "--patch-cmd" if i + 1 < args.len() => {
                        patch_cmd = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--full-suite" if i + 1 < args.len() => {
                        full_suite = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--max-iters" if i + 1 < args.len() => {
                        max_iters = args[i + 1].parse().unwrap_or(3);
                        i += 2;
                    }
                    "--trail" if i + 1 < args.len() => {
                        trail_path = Some(PathBuf::from(&args[i + 1]));
                        i += 2;
                    }
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                }
            }
            if repro_test.is_empty() || test_cmd.is_empty() {
                eprintln!("--repro-test and --test-cmd are required");
                return ExitCode::from(2);
            }
            match autopilot::run_verify_loop(
                &repo_dir,
                &repro_test,
                &test_cmd,
                patch_cmd.as_deref(),
                full_suite.as_deref(),
                max_iters,
                trail_path.as_deref(),
            ) {
                Ok(out) => {
                    println!("{out}");
                    if out.contains("\"pass_after_patch\":true") {
                        ExitCode::SUCCESS
                    } else {
                        ExitCode::FAILURE
                    }
                }
                Err(e) => {
                    eprintln!("verify-loop error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "ablate" => {
            if args.len() < 3 {
                print_usage();
                return ExitCode::from(2);
            }
            let repo_dir = PathBuf::from(&args[2]);
            let mut slug = String::from("unknown/repo");
            let mut out_dir = PathBuf::from("deepbug_ablate");
            let mut max_shards: usize = 12;
            let mut provider_name: Option<String> = None;
            let mut base_url: Option<String> = None;
            let mut model: Option<String> = None;
            let mut api_key_env: Option<String> = None;
            let mut ds_fast_bin = default_ds_fast_bin();
            let mut dry_run = false;
            let mut i = 3;
            while i < args.len() {
                match args[i].as_str() {
                    "--slug" if i + 1 < args.len() => {
                        slug = args[i + 1].clone();
                        i += 2;
                    }
                    "--out-dir" if i + 1 < args.len() => {
                        out_dir = PathBuf::from(&args[i + 1]);
                        i += 2;
                    }
                    "--max-shards" if i + 1 < args.len() => {
                        max_shards = args[i + 1].parse().unwrap_or(12);
                        i += 2;
                    }
                    "--provider" if i + 1 < args.len() => {
                        provider_name = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--base-url" if i + 1 < args.len() => {
                        base_url = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--model" if i + 1 < args.len() => {
                        model = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--api-key-env" if i + 1 < args.len() => {
                        api_key_env = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--ds-fast" if i + 1 < args.len() => {
                        ds_fast_bin = PathBuf::from(&args[i + 1]);
                        i += 2;
                    }
                    "--dry-run" => {
                        dry_run = true;
                        i += 1;
                    }
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                }
            }
            let backend = if dry_run {
                AblateBackend::DryRun
            } else if provider_name.as_deref() == Some("ds-fast")
                || (provider_name.is_none() && base_url.is_none())
            {
                AblateBackend::DsFast {
                    bin: ds_fast_bin,
                    model: model.unwrap_or_else(|| "flash".into()),
                }
            } else {
                let pname = provider_name.as_deref().unwrap_or("custom");
                match ProviderConfig::from_args(
                    pname,
                    base_url.as_deref(),
                    model.as_deref(),
                    api_key_env.as_deref(),
                    None,
                    None,
                    300,
                ) {
                    Ok(pcfg) => AblateBackend::OpenAi(Box::new(pcfg)),
                    Err(e) => {
                        eprintln!("ablate provider error: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            };
            match bench::run_ablation(&AblateConfig {
                repo_dir,
                slug,
                out_dir,
                max_shards,
                backend,
            }) {
                Ok(out) => {
                    println!("{out}");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("ablate error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "consensus" => {
            if args.len() < 3 {
                print_usage();
                return ExitCode::from(2);
            }
            let bufs: Vec<PathBuf> = args[2..].iter().map(PathBuf::from).collect();
            let refs: Vec<&std::path::Path> = bufs.iter().map(PathBuf::as_path).collect();
            match pipeline::summarize_consensus(&refs) {
                Ok(s) => {
                    println!("{s}");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("consensus error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "sarif" => {
            let mut slug = String::from("unknown/repo");
            let mut out = PathBuf::from("report.sarif");
            let mut inputs: Vec<PathBuf> = Vec::new();
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--slug" if i + 1 < args.len() => {
                        slug = args[i + 1].clone();
                        i += 2;
                    }
                    "--out" if i + 1 < args.len() => {
                        out = PathBuf::from(&args[i + 1]);
                        i += 2;
                    }
                    other => {
                        inputs.push(PathBuf::from(other));
                        i += 1;
                    }
                }
            }
            if inputs.is_empty() {
                print_usage();
                return ExitCode::from(2);
            }
            let refs: Vec<&std::path::Path> = inputs.iter().map(PathBuf::as_path).collect();
            match hunt::export_sarif_from_results(&slug, &refs, &out) {
                Ok(s) => {
                    println!("{s}");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("sarif error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "hunt" => {
            if args.len() < 3 {
                print_usage();
                return ExitCode::from(2);
            }
            let repo_dir = PathBuf::from(&args[2]);
            let mut slug = String::from("unknown/repo");
            let mut out_dir = PathBuf::from("deepbug_out");
            let mut max_shards: usize = 35;
            let mut ds_fast_bin = default_ds_fast_bin();
            let mut provider_name: Option<String> = None;
            let mut base_url: Option<String> = None;
            let mut model: Option<String> = None;
            let mut model_b: Option<String> = None;
            let mut api_key_env: Option<String> = None;
            let mut max_tokens: Option<u32> = None;
            let mut concurrency: Option<usize> = None;
            let mut timeout_secs: u64 = 300;
            let mut dry_run = false;
            let mut check_github = true;
            let mut run_falsifier = false;
            let mut falsifier_model: Option<String> = None;
            let mut emit_html = true;
            let mut raw_baseline = false;
            let mut i = 3;
            while i < args.len() {
                match args[i].as_str() {
                    "--slug" if i + 1 < args.len() => {
                        slug = args[i + 1].clone();
                        i += 2;
                    }
                    "--out-dir" if i + 1 < args.len() => {
                        out_dir = PathBuf::from(&args[i + 1]);
                        i += 2;
                    }
                    "--max-shards" if i + 1 < args.len() => {
                        max_shards = args[i + 1].parse().unwrap_or(35);
                        i += 2;
                    }
                    "--ds-fast" if i + 1 < args.len() => {
                        ds_fast_bin = PathBuf::from(&args[i + 1]);
                        i += 2;
                    }
                    "--provider" if i + 1 < args.len() => {
                        provider_name = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--base-url" if i + 1 < args.len() => {
                        base_url = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--model" if i + 1 < args.len() => {
                        model = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--model-b" if i + 1 < args.len() => {
                        model_b = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--api-key-env" if i + 1 < args.len() => {
                        api_key_env = Some(args[i + 1].clone());
                        i += 2;
                    }
                    "--max-tokens" if i + 1 < args.len() => {
                        max_tokens = args[i + 1].parse().ok();
                        i += 2;
                    }
                    "--concurrency" if i + 1 < args.len() => {
                        concurrency = args[i + 1].parse().ok();
                        i += 2;
                    }
                    "--timeout" if i + 1 < args.len() => {
                        timeout_secs = args[i + 1].parse().unwrap_or(300);
                        i += 2;
                    }
                    "--falsify" => {
                        run_falsifier = true;
                        i += 1;
                    }
                    "--falsify-model" if i + 1 < args.len() => {
                        falsifier_model = Some(args[i + 1].clone());
                        run_falsifier = true;
                        i += 2;
                    }
                    "--raw" => {
                        raw_baseline = true;
                        i += 1;
                    }
                    "--dry-run" => {
                        dry_run = true;
                        i += 1;
                    }
                    "--no-github" => {
                        check_github = false;
                        i += 1;
                    }
                    "--no-html" => {
                        emit_html = false;
                        i += 1;
                    }
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                }
            }
            let backend = if dry_run
                || provider_name.as_deref() == Some("ds-fast")
                || (provider_name.is_none() && base_url.is_none())
            {
                HuntBackend::DsFast { bin: ds_fast_bin }
            } else {
                let pname = provider_name.as_deref().unwrap_or("custom");
                let primary = match ProviderConfig::from_args(
                    pname,
                    base_url.as_deref(),
                    model.as_deref(),
                    api_key_env.as_deref(),
                    max_tokens,
                    concurrency,
                    timeout_secs,
                ) {
                    Ok(c) => c,
                    Err(e) => {
                        eprintln!("hunt provider error: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                // Auto-enable orthogonal 2nd model if user passed --model-b OR preset defines default_model_b when no explicit --model override
                let resolved_b = model_b.or_else(|| {
                    if model.is_none() {
                        provider::lookup_preset(pname)
                            .and_then(|p| p.default_model_b.map(str::to_string))
                    } else {
                        None
                    }
                });
                let secondary = if let Some(mb) = resolved_b {
                    match ProviderConfig::from_args(
                        pname,
                        base_url.as_deref(),
                        Some(&mb),
                        api_key_env.as_deref(),
                        max_tokens,
                        concurrency,
                        timeout_secs,
                    ) {
                        Ok(c) => Some(Box::new(c)),
                        Err(e) => {
                            eprintln!("hunt secondary model error: {e}");
                            return ExitCode::FAILURE;
                        }
                    }
                } else {
                    None
                };
                HuntBackend::OpenAi {
                    primary: Box::new(primary),
                    secondary,
                }
            };
            let cfg = HuntConfig {
                repo_dir,
                slug,
                out_dir,
                max_shards,
                backend,
                dry_run,
                check_github,
                run_falsifier,
                falsifier_model,
                emit_html,
                raw_baseline,
            };
            match hunt::run_hunt(&cfg) {
                Ok(s) => {
                    println!("{s}");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("hunt error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "bench" => {
            if args.len() < 3 {
                print_usage();
                return ExitCode::from(2);
            }
            let path = PathBuf::from(&args[2]);
            let mut fmt = BenchFormat::Text;
            for flag in args.iter().skip(3) {
                match flag.as_str() {
                    "--markdown" | "--md" => fmt = BenchFormat::Markdown,
                    "--json" => fmt = BenchFormat::Json,
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                }
            }
            match bench::summarize_telemetry_formatted(&path, fmt) {
                Ok(s) => {
                    println!("{s}");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("bench error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        _ => {
            print_usage();
            ExitCode::from(2)
        }
    }
}
