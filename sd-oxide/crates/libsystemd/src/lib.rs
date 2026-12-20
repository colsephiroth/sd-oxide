// SPDX-License-Identifier: LGPL-2.1-or-later
//! The start of a Rust `libsystemd.so.0`: sd-daemon and sd-id128 of
//! systemd v263's public library, under upstream's names, prototypes and
//! symbol versions (`src/libsystemd/libsystemd.sym`).
//!
//! - [`sd_id128`] and [`sd_daemon`] hold the exported functions. Each is a
//!   `shim!` with a body in safe Rust.
//! - [`daemon`] holds the decisions of sd-daemon as verified functions of
//!   values; the ID logic is `sd_verified::id128`, with `sha256` and
//!   `hmac` under it.
//! - [`cabi`] is the edge to the C caller and [`sys`] the edge to the
//!   kernel: the only two modules with `unsafe`. Their headers say what
//!   is trusted.
//! - `src/variadic.c` has the three functions Rust cannot define, the
//!   `printf()`-style `sd_notifyf()`, `sd_pid_notifyf()` and
//!   `sd_pid_notifyf_with_fds()`: each formats with `vasprintf()` and
//!   calls [`sd_daemon::sd_oxide_pid_notify`].
//!
//! `tools/build-libsystemd.sh` links the static library of this crate and
//! that C file into `libsystemd.so.0`, with a version script made from
//! upstream's. The library is partial: it has these two APIs and nothing
//! else of libsystemd, so only programs that use no other symbol can run
//! on it. The build option `-Dsd-oxide=true` puts the same functions into
//! upstream's full library instead.
//!
//! Not ported: upstream logs at debug level (`SYSTEMD_LOG_LEVEL=debug`)
//! when a notification cannot be sent or an argument is refused; nothing
//! is logged here.
#![deny(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]

pub mod cabi;
pub mod daemon;
pub mod sd_daemon;
pub mod sd_id128;
pub mod sys;
