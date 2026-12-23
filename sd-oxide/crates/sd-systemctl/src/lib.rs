// SPDX-License-Identifier: LGPL-2.1-or-later
//! `sd-systemctl`: the `systemctl` command-line surface that ends before the
//! service manager is contacted — the reusable options/verbs framework
//! ([`cli`]) and systemctl's own parsing built on it ([`systemctl`]).
//!
//! This is the first increment (task C3): the command-line, verb, help and
//! old-name scaffold plus the reusable options/verbs framework. The verbs
//! that reach the manager or the unit-file store are not implemented; a
//! command line that would reach them is reported via
//! [`systemctl::Outcome::reached_bus`], and the compatibility commands
//! (halt/poweroff/reboot/shutdown) via [`systemctl::Outcome::deferred_compat`].
#![forbid(unsafe_code)]

pub mod cli;
pub mod systemctl;
