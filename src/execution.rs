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

fn read(path: &Path, lossy: bool) -> io::Result<String> {
    let mut buf = Vec::new();
    File::open(path)?
        .take(MAX_OUTPUT + 1)
        .read_to_end(&mut buf)?;
    if !lossy && buf.len() as u64 > MAX_OUTPUT {
        return Err(io::Error::other("child output exceeded 1 MiB"));
    }
    if buf.len() as u64 > MAX_OUTPUT {
        buf.truncate(MAX_OUTPUT as usize);
    }
    if lossy {
        Ok(String::from_utf8_lossy(&buf).into_owned())
    } else {
        String::from_utf8(buf).map_err(|_| io::Error::other("non-UTF-8 process output"))
    }
}

fn kill_tree(pid: u32) {
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        let _ = Command::new("taskkill")
            .args(["/T", "/F", "/PID", &pid.to_string()])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .creation_flags(0x08000000)
            .status();
    }
    #[cfg(unix)]
    {
        let _ = Command::new("pkill")
            .args(["-KILL", "-P", &pid.to_string()])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
}

fn file_exceeded(path: &Path) -> bool {
    fs::metadata(path).is_ok_and(|m| m.len() > MAX_OUTPUT)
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
    let tmp_dir = io_dir.path().join("tmp");
    let (stdin, stdout, stderr) = (
        io_dir.path().join("in"),
        io_dir.path().join("out"),
        io_dir.path().join("err"),
    );
    let capture = |path: &Path| OpenOptions::new().create_new(true).write(true).open(path);
    let start = Instant::now();
    let mut work = || -> io::Result<Output> {
        fs::create_dir(&tmp_dir)?;
        fs::write(&stdin, input)?;
        cmd.current_dir(cwd)
            .stdin(Stdio::from(File::open(&stdin)?))
            .stdout(Stdio::from(capture(&stdout)?))
            .stderr(Stdio::from(capture(&stderr)?))
            .env("TMP", &tmp_dir)
            .env("TEMP", &tmp_dir)
            .env("TMPDIR", &tmp_dir);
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
        let pid = child.id();
        let mut overflowed = false;
        let (status, timed_out) = loop {
            if file_exceeded(&stdout) || file_exceeded(&stderr) {
                overflowed = true;
                kill_tree(pid);
                let _ = child.kill();
                let status = child.wait()?;
                break (status, false);
            }
            match child.try_wait() {
                Ok(Some(status)) => break (status, false),
                Ok(None) if start.elapsed() < timeout => {
                    std::thread::sleep(
                        Duration::from_millis(5).min(timeout.saturating_sub(start.elapsed())),
                    );
                }
                result => {
                    kill_tree(pid);
                    let _ = child.kill();
                    let status = child.wait()?;
                    result?;
                    break (status, true);
                }
            }
        };
        if overflowed {
            return Err(io::Error::other("child output exceeded 1 MiB"));
        }
        Ok(Output {
            code: status.code(),
            stdout: read(&stdout, timed_out)?,
            stderr: read(&stderr, true)?,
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
