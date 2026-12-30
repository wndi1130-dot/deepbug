#![forbid(unsafe_code)]
//! `deepbug` — Multi-language neuro-symbolic OSS bug-hunting orchestrator.

use deepbug::{bench, hunt, json, pipeline, policy, slicer, variant};

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;

fn print_usage() {
    eprintln!(
        "deepbug {} — Multi-Language Neuro-Symbolic OSS Bug Hunter\n\
         USAGE:\n\
         \x20 deepbug policy-gate <repo_dir> [<repo_dir2> ...] [--slug <owner/repo>]\n\
         \x20 deepbug slice <repo_dir> --slug <owner/repo> --out <tasks.jsonl> [--max-shards N]\n\
         \x20 deepbug variant <repo_dir> --needle <str> [--peer-dir <subpath>] [--safeguard <str>]\n\
         \x20 deepbug falsify-packet <repo_dir> --file <rel_path> --line <N> --symbol <name> --claim <text> [--keep-comments]\n\
         \x20 deepbug consensus <results1.jsonl> <results2.jsonl> [<results3.jsonl> ...]\n\
         \x20 deepbug sarif --slug <owner/repo> --out <report.sarif> <results1.jsonl> [<results2.jsonl> ...]\n\
         \x20 deepbug hunt <repo_dir> --slug <owner/repo> --out-dir <dir> [--max-shards N] [--ds-fast <exe>] [--dry-run] [--no-github]\n\
         \x20 deepbug bench <telemetry.jsonl>\n\
         ENV:\n\
         \x20 DEEPBUG_SWARM_BIN  Default swarm runner executable used by `hunt` (overrides PATH lookup for `ds-fast`).",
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
                    "--max-shards" if i + 1 < args.len() => {
                        max_shards = args[i + 1].parse().unwrap_or(30);
                        i += 2;
                    }
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                }
            }
            match slicer::generate_shards(&repo_dir, &slug, &out, max_shards) {
                Ok(st) => {
                    println!(
                        "{{\"status\":\"ok\",\"slug\":{},\"files_indexed\":{},\"symbols_indexed\":{},\"shards_written\":{},\"shards_with_callees\":{},\"shards_with_callsites\":{},\"out\":{}}}",
                        json::escape_str(&slug),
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
            let mut ds_fast_bin = env::var_os("DEEPBUG_SWARM_BIN")
                .filter(|v| !v.is_empty())
                .map(PathBuf::from)
                .unwrap_or_else(|| {
                    if cfg!(windows) {
                        PathBuf::from("ds-fast.exe")
                    } else {
                        PathBuf::from("ds-fast")
                    }
                });
            let mut dry_run = false;
            let mut check_github = true;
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
                    "--dry-run" => {
                        dry_run = true;
                        i += 1;
                    }
                    "--no-github" => {
                        check_github = false;
                        i += 1;
                    }
                    other => {
                        eprintln!("unknown flag: {other}");
                        return ExitCode::from(2);
                    }
                }
            }
            let cfg = hunt::HuntConfig {
                repo_dir,
                slug,
                out_dir,
                max_shards,
                ds_fast_bin,
                dry_run,
                check_github,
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
            match bench::summarize_telemetry(&PathBuf::from(&args[2])) {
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
