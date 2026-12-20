// SPDX-License-Identifier: LGPL-2.1-or-later
//! `extract_first_word()` of systemd v263's `src/basic/extract-word.c`,
//! which the build takes from here with `-Dsd-oxide=true`.
//! `extract_first_word_and_warn()` and `extract_many_words_internal()` stay
//! C (one logs, the other is variadic) and call this one.
//!
//! The entry point is a `shim!` whose body only reads the flags; the rest
//! is [`ret_word`], which sits in `verus!` and is checked by [Verus]. It
//! proves, on top of `cmem`'s contracts and `words::extract()`'s:
//!
//! - nothing panics, and the cursor is only moved to NULL or to a position
//!   inside the input or at its end (the precondition of `cursor_move()`);
//! - the result is the one `sd_unit_file::words::extract_spec()` gives:
//!   for a word, 1 with exactly that word in `*ret`; with no word left, 0
//!   with NULL in `*ret`; for a syntax error `-EINVAL` with `*ret`
//!   untouched;
//! - a word with a NUL byte in it is `-EINVAL`, never a shorter string
//!   (no input reaches that: `cunescape_one()` refuses `\0`), and when
//!   `malloc()` fails it is `-ENOMEM`; in both cases `*ret` is untouched.
//!
//! Not stated in a postcondition: where the cursor is left. It is what the
//! code says (NULL after the last word, the position after the word, or
//! the byte a syntax error is reported at; unmoved when `malloc()`
//! fails), and `tests/extract_word.rs` checks it against the expectations
//! of upstream's `src/test/test-extract-word.c`.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus

use crate::cmem::{cursor_bytes, cursor_move, dup, neg, out_put, out_put_null, Cursor, CursorArg, OptStr, Out, OutStr, EINVAL};
#[cfg(verus_keep_ghost)]
use crate::cmem::{has_nul, ENOMEM};
use crate::shim;
use core::ffi::c_int;
#[cfg(verus_keep_ghost)]
use sd_unit_file::words::{extract_spec, Step};
use sd_unit_file::words::{self, extract, Extracted, Opts};
use vstd::prelude::*;

/// `EXTRACT_KEEP_QUOTE`, `EXTRACT_UNQUOTE`.
const KEEP_QUOTE: c_int = 1 << 4;
const UNQUOTE: c_int = 1 << 5;

verus! {

/// `extract_first_word()` from where `*p` was read: moves the cursor,
/// writes `*ret` and gives the return value.
pub fn ret_word(cur: Cursor<'_>, out: &mut OutStr<'_>, seps: &[u8], o: &Opts) -> (c: i32)
    ensures
        match cur.input() {
            // Called after the last word.
            None => c == 0 && final(out)@ == Some(None::<Seq<u8>>),
            Some(input) => match extract_spec(input, seps@, *o) {
                Step::Done { word: None, .. } => c == 0 && final(out)@ == Some(None::<Seq<u8>>),
                Step::Done { word: Some(w), .. } => {
                    ||| c == 1 && final(out)@ == Some(Some(w)) && !has_nul(w)
                    ||| c == -EINVAL && has_nul(w) && final(out)@ == old(out)@
                    ||| c == -ENOMEM && final(out)@ == old(out)@
                },
                Step::Failed { .. } => c == -EINVAL && final(out)@ == old(out)@,
            },
        },
        c < 0 ==> final(out)@ == old(out)@,
{
    let input = match cursor_bytes(&cur) {
        Some(input) => input,
        None => {
            cursor_move(cur, None);
            out_put_null(out);
            return 0;
        },
    };
    match extract(input, seps, o) {
        Extracted::Done { word: None, next: _ } => {
            cursor_move(cur, None);
            out_put_null(out);
            0
        },
        Extracted::Done { word: Some(w), next } => match dup(w.as_slice()) {
            Ok(s) => {
                cursor_move(cur, next);
                out_put(out, s);
                1
            },
            Err(e) => neg(e),
        },
        Extracted::Failed { error: _, at } => {
            cursor_move(cur, Some(at));
            neg(EINVAL)
        },
    }
}

} // verus!
shim! {
    /// `int extract_first_word(const char **p, char **ret, const char *separators, ExtractFlags flags)`
    fn extract_first_word<'a>(p: CursorArg<'a>, ret: Out<'a>, separators: OptStr<'a>, flags: c_int) -> c_int {
        let mut ret = ret;
        // assert(!FLAGS_SET(flags, EXTRACT_KEEP_QUOTE | EXTRACT_UNQUOTE));
        if flags & (KEEP_QUOTE | UNQUOTE) == KEEP_QUOTE | UNQUOTE {
            std::process::abort();
        }
        // The nine flags are the low bits; upstream looks at no others.
        let opts = words::opts((flags & 0x1ff) as u16);
        ret_word(p, &mut ret, separators.unwrap_or(words::WHITESPACE), &opts)
    }
}
