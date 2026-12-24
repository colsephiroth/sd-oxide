// SPDX-License-Identifier: LGPL-2.1-or-later
//! The reusable verb-dispatch framework, a port of the pre-bus part of
//! upstream's `src/shared/verbs.c` (`_dispatch_verb()` and `_verbs_find_verb()`).
//!
//! It finds the verb named by the first positional argument (or the default
//! verb when none is given), checks the argument count against the verb's
//! `min_args`/`max_args`, and — when the verb is unknown — produces the
//! "did you mean …?" suggestion via the shared closest-match search. What a
//! matched, well-formed verb then *does* (talking to the manager) is the
//! caller's concern and lies beyond this module.

use crate::cli::levenshtein::strv_find_closest;

/// Upstream's `VERB_ANY` sentinel for `min_args`/`max_args`.
pub const VERB_ANY: u32 = u32::MAX;

/// One verb in a program's table. Only the fields the pre-bus dispatch needs
/// are modelled. `min_args`/`max_args` count the verb itself, as upstream.
#[derive(Clone, Copy, Debug)]
pub struct VerbDef {
    pub name: &'static str,
    pub min_args: u32,
    pub max_args: u32,
    /// `VERB_DEFAULT`: run when no verb is given.
    pub default: bool,
}

/// What dispatch decided for a command line.
pub enum Dispatch {
    /// A matched, well-formed verb. The caller would now carry it out (which,
    /// for systemctl, means contacting the manager). Not modelled here.
    Run,
    /// A parse error with the exact message upstream logs (no trailing
    /// newline).
    Err(Vec<u8>),
}

fn verb_names(verbs: &[VerbDef]) -> Vec<&'static [u8]> {
    verbs.iter().map(|v| v.name.as_bytes()).collect()
}

/// Find the verb named `name`, or the default verb when `name` is `None`.
// port: src/shared/verbs.c _verbs_find_verb tested=systemctl_parse_differential
pub fn find_verb<'a>(verbs: &'a [VerbDef], name: Option<&[u8]>) -> Option<&'a VerbDef> {
    verbs.iter().find(|v| match name {
        Some(n) => v.name.as_bytes() == n,
        None => v.default,
    })
}

/// Dispatch logic of `_dispatch_verb()` up to the point a verb would run.
///
/// `args` is the positional argument vector (the verb is `args[0]`), exactly
/// what upstream passes in.
// port: src/shared/verbs.c _dispatch_verb partial
pub fn dispatch_verb(verbs: &[VerbDef], args: &[Vec<u8>]) -> Dispatch {
    let name: Option<&[u8]> = args.first().map(Vec::as_slice);
    let mut left = args.len() as u64;

    let Some(verb) = find_verb(verbs, name) else {
        let names = verb_names(verbs);
        if let Some(n) = name {
            if let Some(i) = strv_find_closest(&names, n) {
                let found = names.get(i).copied().unwrap_or(b"");
                let mut m = b"Unknown command verb '".to_vec();
                m.extend_from_slice(n);
                m.extend_from_slice(b"', did you mean '");
                m.extend_from_slice(found);
                m.extend_from_slice(b"'?");
                return Dispatch::Err(m);
            }
            let mut m = b"Unknown command verb '".to_vec();
            m.extend_from_slice(n);
            m.extend_from_slice(b"'.");
            return Dispatch::Err(m);
        }
        // No verb given and no default defined.
        if names.len() >= 2 {
            let joined = names.join(&b", "[..]);
            let mut m = b"Command verb required (one of ".to_vec();
            m.extend_from_slice(&joined);
            m.extend_from_slice(b").");
            return Dispatch::Err(m);
        }
        let mut m = b"Command verb '".to_vec();
        m.extend_from_slice(names.first().copied().unwrap_or(b""));
        m.extend_from_slice(b"' required.");
        return Dispatch::Err(m);
    };

    if name.is_none() {
        left = 1;
    }
    if verb.min_args != VERB_ANY && left < u64::from(verb.min_args) {
        return Dispatch::Err(b"Too few arguments.".to_vec());
    }
    if verb.max_args != VERB_ANY && left > u64::from(verb.max_args) {
        return Dispatch::Err(b"Too many arguments.".to_vec());
    }

    Dispatch::Run
}
