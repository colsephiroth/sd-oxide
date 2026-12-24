// SPDX-License-Identifier: LGPL-2.1-or-later
//! The reusable command-line framework shared by systemd's CLI tools:
//! the option parser ([`options`]), verb dispatch ([`verbs`]), and the
//! closest-match search behind "did you mean …?" ([`levenshtein`]).
//!
//! These modules carry no program-specific knowledge; `crate::systemctl`
//! builds systemctl on top of them. They live here for now because
//! systemctl is their only consumer; when a second tool needs them they
//! should move to a crate of their own (e.g. `sd-cli`).

pub mod levenshtein;
pub mod options;
pub mod verbs;
