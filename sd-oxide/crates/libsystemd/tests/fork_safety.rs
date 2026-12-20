// SPDX-License-Identifier: LGPL-2.1-or-later
//! The library in the child of a `fork()` of a process with several
//! threads: a program that forks and then, before `exec()`, calls
//! `sd_listen_fds()`, `sd_notify()` or the like in the child must not
//! hang there, as it does not with upstream's C.
//!
//! The hazard is a lock that another thread holds at the moment of the
//! `fork()`: in the child that thread does not exist and the lock is
//! never released. Rust's standard library keeps such a lock around the
//! environment (`std::env`), which C's `getenv()` does not have. Here
//! several threads read the whole of a large environment in a loop
//! (`std::env::vars_os()`, which holds that lock, shared, while it
//! copies), so that at any moment it is almost certainly held; then the
//! process forks, and the child calls the functions that read and unset
//! variables. With `std::env::remove_var()` in the library the first
//! child hangs on the lock and the test fails by timeout; with the C
//! library's `unsetenv()` every child finishes.
//!
//! The other threads never call `setenv()`: a thread inside glibc's
//! `setenv()` holds glibc's own lock, on which a forked child's
//! `unsetenv()` waits in upstream's C just the same.
#![forbid(unsafe_code)]
#![cfg(not(miri))]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use sd_libsystemd::cabi::{FdsPtr, Id128, NamesSlot, OptStr, Out};
use sd_libsystemd::sd_daemon::{
    sd_listen_fds, sd_listen_fds_with_names, sd_notify, sd_pid_notify, sd_pid_notify_with_fds, sd_watchdog_enabled,
};
use sd_libsystemd::sd_id128::{sd_id128_get_invocation, sd_id128_get_invocation_app_specific};
use sd_libsystemd::sys::{fork_run, Forked};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;

const INVOCATION: &str = "0123456789abcdef0123456789abcdef";

/// What a forked child does: every exported function that reads the
/// environment, with `unset_environment` set so that each also removes
/// its variables. The value says which call gave an unexpected result;
/// 0 is success.
fn child() -> i32 {
    let mut id = Id128::from_bytes([0; 16]);
    if sd_id128_get_invocation(Out::from_mut(Some(&mut id))) != 0 {
        return 1;
    }
    let mut hexed = String::new();
    for b in id.bytes() {
        hexed.push_str(&format!("{b:02x}"));
    }
    if hexed != INVOCATION {
        return 2;
    }
    let mut app = Id128::from_bytes([0; 16]);
    if sd_id128_get_invocation_app_specific(Id128::from_bytes([7; 16]), Out::from_mut(Some(&mut app))) != 0 {
        return 3;
    }
    // $LISTEN_PID is the parent: nothing was passed to the child.
    let mut names = NamesSlot::new();
    if sd_listen_fds_with_names(0, names.arg()) != 0 {
        return 4;
    }
    if sd_listen_fds(1) != 0 {
        return 5;
    }
    let mut usec = 0u64;
    // $WATCHDOG_PID is unset, so the watchdog is on for everybody.
    if sd_watchdog_enabled(1, Out::from_mut(Some(&mut usec))) <= 0 || usec != 12345 {
        return 6;
    }
    if sd_watchdog_enabled(0, Out::from_mut(None)) != 0 {
        return 7;
    }
    // Nobody listens on $NOTIFY_SOCKET: an error, not a hang.
    let state = c"READY=1";
    if sd_notify(0, OptStr::from_cstr(Some(state))) >= 0 {
        return 8;
    }
    if sd_pid_notify(0, 0, OptStr::from_cstr(Some(state))) >= 0 {
        return 9;
    }
    let (fds, n, _) = FdsPtr::from_slice(&[]);
    if sd_pid_notify_with_fds(0, 1, OptStr::from_cstr(Some(state)), fds, n) >= 0 {
        return 10;
    }
    // Unset by the call before: "not sent", 0.
    if sd_notify(1, OptStr::from_cstr(Some(state))) != 0 {
        return 11;
    }
    0
}

#[test]
fn a_forked_child_of_a_threaded_process_does_not_hang_on_the_environment() {
    // A large environment, so that reading all of it takes a while.
    for i in 0..20000 {
        std::env::set_var(format!("SD_OXIDE_FORK_TEST_{i}"), "x".repeat(64));
    }
    std::env::set_var("LISTEN_PID", std::process::id().to_string());
    std::env::set_var("LISTEN_FDS", "1");
    std::env::set_var("LISTEN_FDNAMES", "a");
    std::env::set_var("WATCHDOG_USEC", "12345");
    std::env::remove_var("WATCHDOG_PID");
    std::env::set_var("NOTIFY_SOCKET", "/nonexistent/sd-oxide-fork-test/notify");
    std::env::set_var("INVOCATION_ID", INVOCATION);

    let stop = Arc::new(AtomicBool::new(false));
    let readers: Vec<_> = (0..4)
        .map(|_| {
            let stop = stop.clone();
            std::thread::spawn(move || {
                let mut seen = 0usize;
                while !stop.load(Ordering::Relaxed) {
                    seen = seen.wrapping_add(std::env::vars_os().count());
                }
                seen
            })
        })
        .collect();
    std::thread::sleep(std::time::Duration::from_millis(50));

    let rounds: u32 = std::env::var("SD_FORK_ROUNDS").ok().and_then(|s| s.parse().ok()).unwrap_or(100);
    let mut outcomes = Vec::new();
    for round in 0..rounds {
        let outcome = fork_run(child, 10_000).unwrap();
        outcomes.push(outcome);
        if outcome != Forked::Exited(0) {
            eprintln!("round {round}: {outcome:?}");
            break;
        }
    }
    stop.store(true, Ordering::Relaxed);
    for r in readers {
        assert!(r.join().unwrap() > 0);
    }
    let good = outcomes.iter().filter(|o| **o == Forked::Exited(0)).count();
    println!("fork safety: {} forked children, {} finished", outcomes.len(), good);
    assert_eq!(outcomes.last(), Some(&Forked::Exited(0)), "a forked child hung or failed");
    assert_eq!(good as u32, rounds);
}
