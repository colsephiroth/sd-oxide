// SPDX-License-Identifier: LGPL-2.1-or-later
//! `sd-systemctl`: the `systemctl` command-line surface that ends before the
//! service manager is contacted — the reusable options/verbs framework
//! ([`cli`]) and systemctl's own parsing built on it ([`systemctl`]).
//!
//! The command-line, verb, help and old-name scaffold and the reusable
//! options/verbs framework are task C3. Task C4 adds the file-based verbs
//! ([`file_verbs`]): with `--root=` and no running manager, `enable`,
//! `disable`, `reenable`, `link`, `revert`, `mask`, `unmask`, `add-wants`,
//! `add-requires`, `is-enabled`, `set-default` and `get-default` act on the
//! unit-file store through [`sd_unit_file::install`]. The verbs that reach
//! the manager (and the file verbs without `--root=`, and `preset` /
//! `preset-all` / `list-unit-files`, which wait on other tasks) are still
//! reported via [`systemctl::Outcome::reached_bus`], and the compatibility
//! commands (halt/poweroff/reboot/shutdown) via
//! [`systemctl::Outcome::deferred_compat`].
#![forbid(unsafe_code)]

pub mod cli;
pub mod file_verbs;
pub mod systemctl;
