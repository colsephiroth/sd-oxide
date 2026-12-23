// SPDX-License-Identifier: LGPL-2.1-or-later
//! The start of a Rust `libsystemd.so.0`: sd-daemon, sd-id128,
//! sd-login, sd-path, the sending functions of sd-journal and the
//! validators of sd-bus of systemd v263's public library, under upstream's
//! names, prototypes and symbol versions (`src/libsystemd/libsystemd.sym`).
//!
//! - [`sd_id128`], [`sd_daemon`], [`sd_login`], [`sd_path`],
//!   [`sd_journal_send`] and [`sd_bus`] hold the exported functions. Each is
//!   a `shim!` with a body in safe Rust.
//! - [`daemon`] holds the decisions of sd-daemon as verified functions of
//!   values; the ID logic is `sd_verified::id128`, with `sha256` and
//!   `hmac` under it.
//! - [`login`] holds the decisions of sd-login, verified as well.
//! - [`journal_send`] makes the message for the journal, verified as well.
//! - [`paths`] holds the tables and the decisions of sd-path.
//! - [`bus_message`] is the parser and reader of D-Bus messages, verified
//!   and not exported to C yet.
//! - [`cabi`] is the edge to the C caller and [`sys`] the edge to the
//!   kernel: the only two modules with `unsafe`. Their headers say what
//!   is trusted.
//! - `src/variadic.c` has the functions that are kept in C, the
//!   `printf()`-style ones: `sd_notifyf()`, `sd_pid_notifyf()` and
//!   `sd_pid_notifyf_with_fds()` format with `vasprintf()` and
//!   call [`sd_daemon::sd_oxide_pid_notify`]; `sd_journal_print()`,
//!   `sd_journal_send()` and the four like them call
//!   [`sd_journal_send::sd_journal_sendv`].
//!
//! `tools/build-libsystemd.sh` links the static library of this crate and
//! that C file into `libsystemd.so.0`, with a version script made from
//! upstream's. The library is partial: it has these functions and nothing
//! else of libsystemd, so only programs that use no other symbol can run
//! on it. The build option `-Dsd-oxide=true` puts the same functions into
//! upstream's full library instead.
//!
//! Not ported: upstream logs at debug level (`SYSTEMD_LOG_LEVEL=debug`)
//! when a notification cannot be sent or an argument is refused; nothing
//! is logged here.
#![deny(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]

pub mod bus_message;
pub mod cabi;
pub mod catalog;
pub mod daemon;
pub mod device;
pub mod journal_send;
pub mod login;
pub mod paths;
pub mod sd_bus;
pub mod sd_daemon;
pub mod sd_device;
pub mod sd_id128;
pub mod sd_journal_catalog;
pub mod sd_journal_send;
pub mod sd_login;
pub mod sd_path;
pub mod sys;
