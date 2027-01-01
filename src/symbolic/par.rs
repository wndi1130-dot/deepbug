//! Order-preserving parallel map over an index range.

use std::sync::atomic::{AtomicUsize, Ordering};

const MAX_THREADS: usize = 8;
/// Below this many items a thread costs more than it saves.
const ITEMS_PER_THREAD: usize = 4;

/// Parallelise large token streams only. A repository full of tiny surgical
/// patches should not pay two rounds of OS thread creation and teardown.
pub fn map<T: Send>(n: usize, bytes: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    if bytes < 128 * 1024 || n < 2 * ITEMS_PER_THREAD {
        return (0..n).map(f).collect();
    }
    let cores = std::thread::available_parallelism().map_or(1, usize::from);
    let threads = cores.min(MAX_THREADS).min(n / ITEMS_PER_THREAD);
    if threads < 2 {
        return (0..n).map(f).collect();
    }
    let next = AtomicUsize::new(0);
    let work = || {
        let mut out = Vec::new();
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            if i >= n {
                return out;
            }
            out.push((i, f(i)));
        }
    };
    let mut rows: Vec<(usize, T)> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads).map(|_| s.spawn(work)).collect();
        handles
            .into_iter()
            .flat_map(|h| match h.join() {
                Ok(part) => part,
                Err(panic) => std::panic::resume_unwind(panic),
            })
            .collect()
    });
    rows.sort_unstable_by_key(|r| r.0);
    rows.into_iter().map(|r| r.1).collect()
}

#[cfg(test)]
mod tests {
    use super::map;

    #[test]
    fn keeps_order_for_every_size() {
        for n in [0, 1, 3, 8, 257] {
            let expected: Vec<usize> = (0..n).map(|i| i * i).collect();
            for bytes in [100, 1_000_000] {
                assert_eq!(map(n, bytes, |i| i * i), expected);
            }
        }
    }
}
