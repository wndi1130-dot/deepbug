//! Short-lived workspaces and bounded direct child execution. A fresh directory
//! isolates filenames, not privileges. Only run programs you trust or sandbox
//! the entire CLI. No shell, inherited terminal or unbounded output pipe.
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

static SERIAL: AtomicU64 = AtomicU64::new(0);
const MAX_OUTPUT: u64 = 1024 * 1024;

pub(crate) struct Scratch(PathBuf);

impl Scratch {
    pub(crate) fn new() -> Result<Self, String> {
        let base = std::env::temp_dir();
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        for _ in 0..16 {
            let path = base.join(format!(
                "deepbug-{}-{stamp}-{}",
                std::process::id(),
                SERIAL.fetch_add(1, Ordering::Relaxed)
            ));
            let builder = fs::DirBuilder::new();
            #[cfg(unix)]
            let builder = {
                use std::os::unix::fs::DirBuilderExt;
                let mut builder = builder;
                builder.mode(0o700);
                builder
            };
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("create {}: {e}", path.display())),
            }
        }
        Err("no unique scratch directory".into())
    }

    pub(crate) fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        // Only a directory atomically created by this instance is ever owned.
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[derive(Debug)]
pub(crate) struct Output {
    pub code: Option<i32>,
    pub stdout: String,
    pub stderr: String,
    pub timed_out: bool,
}
impl Output {
    pub(crate) fn success(&self) -> bool {
        !self.timed_out && self.code == Some(0)
    }
}

fn read(path: &Path) -> io::Result<String> {
    let mut buf = Vec::new();
    File::open(path)?
        .take(MAX_OUTPUT + 1)
        .read_to_end(&mut buf)?;
    if buf.len() as u64 > MAX_OUTPUT {
        return Err(io::Error::other("child output exceeded 1 MiB"));
    }
    String::from_utf8(buf).map_err(|_| io::Error::other("non-UTF-8 process output"))
}

/// The owner of the Child always waits, including on timeout or a poll error.
/// Separate files avoid the pipe buffer deadlock and inherited-pipe EOF problem.
pub(crate) fn run(
    cmd: &mut Command,
    cwd: &Path,
    input: &[u8],
    timeout: Duration,
) -> Result<Output, String> {
    let io_dir = Scratch::new()?;
    let (stdin, stdout, stderr) = (
        io_dir.path().join("in"),
        io_dir.path().join("out"),
        io_dir.path().join("err"),
    );
    let capture = |path: &Path| OpenOptions::new().create_new(true).write(true).open(path);
    let start = Instant::now();
    let mut work = || -> io::Result<Output> {
        fs::write(&stdin, input)?;
        cmd.current_dir(cwd)
            .stdin(Stdio::from(File::open(&stdin)?))
            .stdout(Stdio::from(capture(&stdout)?))
            .stderr(Stdio::from(capture(&stderr)?))
            .env("TMP", cwd)
            .env("TEMP", cwd)
            .env("TMPDIR", cwd);
        #[cfg(windows)]
        {
            use std::os::windows::process::CommandExt;
            cmd.creation_flags(0x08000000);
        }
        let result = cmd.spawn();
        cmd.stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        let mut child = result?;
        let (status, timed_out) = loop {
            match child.try_wait() {
                Ok(Some(status)) => break (status, false),
                Ok(None) if start.elapsed() < timeout => {
                    std::thread::sleep(
                        Duration::from_millis(5).min(timeout.saturating_sub(start.elapsed())),
                    );
                }
                result => {
                    let _ = child.kill();
                    let status = child.wait()?;
                    result?;
                    break (status, true);
                }
            }
        };
        Ok(Output {
            code: status.code(),
            stdout: read(&stdout)?,
            stderr: read(&stderr)?,
            timed_out,
        })
    };
    work().map_err(|e| format!("{}: {e}", cmd.get_program().to_string_lossy()))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn timeout_reaps_direct_child() {
        if std::env::var_os("DEEPBUG_TEST_TIMEOUT_CHILD").is_some() {
            std::thread::sleep(Duration::from_secs(30));
            return;
        }
        let dir = Scratch::new().unwrap();
        let mut command = Command::new(std::env::current_exe().unwrap());
        command
            .args(["--exact", "execution::tests::timeout_reaps_direct_child"])
            .env("DEEPBUG_TEST_TIMEOUT_CHILD", "1");
        let result = run(&mut command, dir.path(), b"", Duration::from_millis(100)).unwrap();
        assert!(result.timed_out && !result.success(), "{result:?}");
        assert!(
            run(
                &mut Command::new(dir.path().join("missing")),
                dir.path(),
                b"",
                Duration::from_secs(1)
            )
            .is_err()
        );
    }
}
