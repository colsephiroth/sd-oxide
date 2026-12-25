// SPDX-License-Identifier: LGPL-2.1-or-later
//! Shell-style `KEY=value` files such as `/etc/os-release` and
//! `/etc/machine-info`, ported from `parse_env_file_internal()` in systemd
//! v263's `src/basic/env-file.c`.
//!
//! [`parse`] is the state machine alone, on bytes: it returns every
//! assignment in file order and leaves it to the caller what to do with
//! them (upstream's callers differ there: `parse_env_file()` wants valid
//! UTF-8 and keeps the last value of the keys it asks for).
//!
//! The code sits in `verus!`, and Verus proves that nothing here panics:
//! every index is in bounds, no arithmetic overflows, every loop ends. It
//! has no specification beyond that; `tests/specifier_differential.rs`
//! compares its results with v263 through `$SYSTEMD_OS_RELEASE`.
//!
//! To check: `tools/verus.sh`.
// Verus proves the indexing in bounds.
#![allow(clippy::indexing_slicing)]

use vstd::prelude::*;

verus! {

/// One `KEY=value` of an environment file.
pub struct Assignment {
    pub key: Vec<u8>,
    /// `None` where upstream passes `NULL`: nothing follows the `=`.
    pub value: Option<Vec<u8>>,
}

enum State {
    PreKey,
    Key,
    PreValue,
    Value,
    ValueEscape,
    SingleQuoteValue,
    DoubleQuoteValue,
    DoubleQuoteValueEscape,
    Comment,
    CommentEscape,
}

/// `strchr(WHITESPACE, c)`
fn whitespace(c: u8) -> (r: bool)
    ensures
        r == (c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'),
{
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

/// `strchr(NEWLINE, c)`
fn newline(c: u8) -> (r: bool)
    ensures
        r == (c == b'\n' || c == b'\r'),
{
    c == b'\n' || c == b'\r'
}

/// True when `s` holds no line-ending byte (`\n` or `\r`).
pub open spec fn no_line_end(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] != b'\n' && s[i] != b'\r'
}

/// The states in which a key is being built: a non-empty key has been seen
/// and no newline has reset it yet.
spec fn key_active(s: State) -> bool {
    match s {
        State::Key
        | State::PreValue
        | State::Value
        | State::ValueEscape
        | State::SingleQuoteValue
        | State::DoubleQuoteValue
        | State::DoubleQuoteValueEscape => true,
        _ => false,
    }
}

/// The length of `cut(v, n)`: the first `n` bytes, or all of `v`.
spec fn cut_len(vlen: nat, n: Option<usize>) -> nat {
    match n {
        Some(k) => if (k as nat) < vlen { k as nat } else { vlen },
        None => vlen,
    }
}

/// An ordinary byte: one that the parser copies straight into a key or a
/// value, triggering none of the state machine's branches. It is not
/// whitespace (so no `=` run is split, no trailing trim happens), not `=`
/// (which ends a key), not a quote or backslash (which open quoting or
/// escaping in a value), and not the NUL that ends the input.
pub open spec fn plain_byte(b: u8) -> bool {
    &&& b != b' '
    &&& b != b'\t'
    &&& b != b'\n'
    &&& b != b'\r'
    &&& b != b'='
    &&& b != b'\''
    &&& b != b'"'
    &&& b != b'\\'
    &&& b != 0
}

/// `c` is a single plain `KEY=value` line with its `=` at index `p`: a
/// non-empty run of ordinary bytes not opening with a comment marker (`#`
/// or `;`), then `=`, then a non-empty run of ordinary bytes, then a final
/// newline. This is the "plain file of one line" hypothesis of row 2; the
/// quoting, comment, continuation and escape machinery is excluded by
/// construction.
pub open spec fn plain_line_at(c: Seq<u8>, p: int) -> bool {
    &&& 1 <= p
    &&& p + 1 < c.len() - 1
    &&& c[p] == b'='
    &&& c[c.len() - 1] == b'\n'
    &&& c[0] != b'#'
    &&& c[0] != b';'
    &&& forall|i: int| 0 <= i < p ==> plain_byte(#[trigger] c[i])
    &&& forall|i: int| p < i < c.len() - 1 ==> plain_byte(#[trigger] c[i])
}

/// `c` is a single plain `KEY=value` line (see [`plain_line_at`]).
pub open spec fn plain_line(c: Seq<u8>) -> bool {
    exists|p: int| #[trigger] plain_line_at(c, p)
}

/// The configuration of [`parse`]'s loop when it has consumed `i` bytes of a
/// plain line `c` whose `=` is at `p`. Everything but `out` is pinned here;
/// `out` is tracked directly in the loop invariant.
spec fn row2_cfg(
    c: Seq<u8>,
    p: int,
    i: int,
    state: State,
    key: Seq<u8>,
    value: Seq<u8>,
    has_value: bool,
    lkw: Option<usize>,
    lvw: Option<usize>,
) -> bool {
    if i == 0 {
        &&& state is PreKey
        &&& key.len() == 0
        &&& value.len() == 0
        &&& !has_value
    } else if 1 <= i <= p {
        &&& state is Key
        &&& key == c.subrange(0, i)
        &&& value.len() == 0
        &&& !has_value
        &&& lkw is None
    } else if i == p + 1 {
        &&& state is PreValue
        &&& key == c.subrange(0, p)
        &&& value.len() == 0
        &&& !has_value
        &&& lkw is None
        &&& lvw is None
    } else if p + 1 < i < c.len() {
        &&& state is Value
        &&& key == c.subrange(0, p)
        &&& value == c.subrange(p + 1, i)
        &&& has_value
        &&& lkw is None
        &&& lvw is None
    } else {
        state is PreKey
    }
}

/// `strchr(SHELL_NEED_ESCAPE, c)`
fn shell_need_escape(c: u8) -> bool {
    c == b'"' || c == b'\\' || c == b'`' || c == b'$'
}

/// The first `n` bytes of `v`, all of it when `n` is `None`.
fn cut(v: &[u8], n: Option<usize>) -> (out: Vec<u8>)
    ensures
        out@.len() == cut_len(v@.len(), n),
        forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i] == v@[i],
{
    let end = match n {
        Some(n) => if n < v.len() {
            n
        } else {
            v.len()
        },
        None => v.len(),
    };
    let mut out = Vec::new();
    let mut i = 0;
    while i < end
        invariant
            end <= v.len(),
            i <= end,
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] out@[j] == v@[j],
        decreases end - i,
    {
        out.push(v[i]);
        i += 1;
    }
    out
}

/// `parse_env_file_internal()`: the assignments of an environment file, in
/// the order they appear. Parsing stops at a NUL byte, where upstream's
/// string ends.
// port: src/basic/env-file.c parse_env_file_internal tested=specifier_differential
pub fn parse(contents: &[u8]) -> (out: Vec<Assignment>)
    ensures
        // Row 1: every key is non-empty and holds no line end.
        forall|j: int| 0 <= j < out@.len() ==> #[trigger] out@[j].key@.len() > 0,
        forall|j: int| 0 <= j < out@.len() ==> no_line_end(#[trigger] out@[j].key@),
        // Row 2: a single plain `KEY=value` line parses to exactly that pair.
        forall|p: int| #[trigger] plain_line_at(contents@, p) ==> (
            out@.len() == 1
            && out@[0].key@ == contents@.subrange(0, p)
            && (out@[0].value matches Some(v) && v@ == contents@.subrange(p + 1, contents@.len() - 1))
        ),
{
    let mut out: Vec<Assignment> = Vec::new();
    let mut key: Vec<u8> = Vec::new();
    // `value` is NULL upstream until the first byte is stored.
    let mut value: Vec<u8> = Vec::new();
    let mut has_value = false;
    let mut last_value_whitespace: Option<usize> = None;
    let mut last_key_whitespace: Option<usize> = None;
    let mut state = State::PreKey;

    // The `=` of the plain line, if `contents` is one. Chosen once so the
    // whole loop speaks of the same split; meaningless, and unused, when
    // `contents` is not a plain line.
    let ghost p: int = if plain_line(contents@) {
        choose|p: int| plain_line_at(contents@, p)
    } else {
        0
    };
    proof {
        if plain_line(contents@) {
            assert(plain_line_at(contents@, p));
            // No byte of a plain line is NUL, so the loop runs its full length.
            assert forall|k: int| 0 <= k < contents@.len() implies #[trigger] contents@[k]
                != 0 by {
                if 0 <= k < p {
                    assert(plain_byte(contents@[k]));
                } else if k == p {
                    assert(contents@[k] == b'=');
                } else if p < k < contents@.len() - 1 {
                    assert(plain_byte(contents@[k]));
                } else {
                    assert(contents@[k] == b'\n');
                }
            }
        }
    }

    let mut i = 0;
    while i < contents.len() && contents[i] != 0
        invariant
            i <= contents.len(),
            no_line_end(key@),
            forall|j: int| 0 <= j < out@.len() ==>
                (#[trigger] out@[j]).key@.len() > 0 && no_line_end(out@[j].key@),
            key_active(state) ==> key@.len() >= 1,
            key_active(state) ==> (last_key_whitespace matches Some(n) ==> n >= 1),
            // Row 2, under the plain-line hypothesis.
            plain_line(contents@) ==> plain_line_at(contents@, p),
            plain_line(contents@) ==> (forall|k: int|
                0 <= k < contents@.len() ==> #[trigger] contents@[k] != 0),
            plain_line(contents@) ==> row2_cfg(
                contents@, p, i as int, state, key@, value@, has_value,
                last_key_whitespace, last_value_whitespace),
            plain_line(contents@) && i < contents.len() ==> out@.len() == 0,
            plain_line(contents@) && i == contents.len() ==> (
                out@.len() == 1
                && out@[0].key@ == contents@.subrange(0, p)
                && (out@[0].value matches Some(v)
                    && v@ == contents@.subrange(p + 1, contents@.len() - 1))),
        decreases contents.len() - i,
    {
        let c = contents[i];
        i += 1;
        proof {
            // Pin the byte just read so the state machine's branches resolve
            // on a plain line: ordinary bytes in the key and value runs, `=`
            // at the split, `\n` at the end.
            if plain_line(contents@) {
                let i0: int = i as int - 1;
                if 0 <= i0 < p {
                    assert(plain_byte(contents@[i0]));
                } else if p < i0 < contents@.len() - 1 {
                    assert(plain_byte(contents@[i0]));
                }
            }
        }
        match state {
            State::PreKey => {
                if c == b'#' || c == b';' {
                    state = State::Comment;
                } else if !whitespace(c) {
                    state = State::Key;
                    last_key_whitespace = None;
                    key.push(c);
                }
            },
            State::Key => {
                if newline(c) {
                    state = State::PreKey;
                    key = Vec::new();
                } else if c == b'=' {
                    state = State::PreValue;
                    last_value_whitespace = None;
                } else {
                    if !whitespace(c) {
                        last_key_whitespace = None;
                    } else if last_key_whitespace.is_none() {
                        last_key_whitespace = Some(key.len());
                    }
                    key.push(c);
                }
            },
            State::PreValue => {
                if newline(c) {
                    state = State::PreKey;
                    // strip trailing whitespace from key
                    out.push(
                        Assignment {
                            key: cut(key.as_slice(), last_key_whitespace),
                            value: if has_value {
                                Some(cut(value.as_slice(), None))
                            } else {
                                None
                            },
                        },
                    );
                    key = Vec::new();
                    value = Vec::new();
                    has_value = false;
                } else if c == b'\'' {
                    state = State::SingleQuoteValue;
                } else if c == b'"' {
                    state = State::DoubleQuoteValue;
                } else if c == b'\\' {
                    state = State::ValueEscape;
                } else if !whitespace(c) {
                    state = State::Value;
                    value.push(c);
                    has_value = true;
                }
            },
            State::Value => {
                if newline(c) {
                    state = State::PreKey;
                    // Chomp off trailing whitespace from value, strip
                    // trailing whitespace from key
                    out.push(
                        Assignment {
                            key: cut(key.as_slice(), last_key_whitespace),
                            value: if has_value {
                                Some(cut(value.as_slice(), last_value_whitespace))
                            } else {
                                None
                            },
                        },
                    );
                    key = Vec::new();
                    value = Vec::new();
                    has_value = false;
                } else if c == b'\\' {
                    state = State::ValueEscape;
                    last_value_whitespace = None;
                } else {
                    if !whitespace(c) {
                        last_value_whitespace = None;
                    } else if last_value_whitespace.is_none() {
                        last_value_whitespace = Some(value.len());
                    }
                    value.push(c);
                    has_value = true;
                }
            },
            State::ValueEscape => {
                state = State::Value;
                if !newline(c) {
                    // Escaped newlines we eat up entirely
                    value.push(c);
                    has_value = true;
                }
            },
            State::SingleQuoteValue => {
                if c == b'\'' {
                    state = State::PreValue;
                } else {
                    value.push(c);
                    has_value = true;
                }
            },
            State::DoubleQuoteValue => {
                if c == b'"' {
                    state = State::PreValue;
                } else if c == b'\\' {
                    state = State::DoubleQuoteValueEscape;
                } else {
                    value.push(c);
                    has_value = true;
                }
            },
            State::DoubleQuoteValueEscape => {
                state = State::DoubleQuoteValue;
                if shell_need_escape(c) {
                    // If this is a char that needs escaping, just unescape it.
                    value.push(c);
                    has_value = true;
                } else if c != b'\n' {
                    // If other char than what needs escaping, keep the "\"
                    // in place, like the real shell does.
                    value.push(b'\\');
                    value.push(c);
                    has_value = true;
                }
                // Escaped newlines (aka "continuation lines") are eaten up entirely
            },
            State::Comment => {
                if c == b'\\' {
                    state = State::CommentEscape;
                } else if newline(c) {
                    state = State::PreKey;
                }
            },
            State::CommentEscape => {
                if newline(c) {
                    state = State::PreKey;
                } else {
                    state = State::Comment;
                }
            },
        }
        proof {
            // Close the row-2 invariant for the byte just consumed: the key
            // and value runs each grow by one ordinary byte, and the final
            // newline pushes the one pair (its key and value are copied
            // whole, since no trailing whitespace was ever marked).
            if plain_line(contents@) {
                let i0: int = i as int - 1;
                if 0 <= i0 < p {
                    assert(state is Key);
                    assert(key@ =~= contents@.subrange(0, i as int));
                    assert(value@.len() == 0);
                    assert(!has_value);
                    assert(last_key_whitespace is None);
                } else if i0 == p {
                    assert(state is PreValue);
                    assert(key@ =~= contents@.subrange(0, p));
                    assert(value@.len() == 0);
                    assert(!has_value);
                    assert(last_key_whitespace is None);
                } else if i0 == p + 1 {
                    assert(state is Value);
                    assert(key@ =~= contents@.subrange(0, p));
                    assert(value@ =~= contents@.subrange(p + 1, i as int));
                    assert(has_value);
                    assert(last_key_whitespace is None);
                    assert(last_value_whitespace is None);
                } else if p + 1 < i0 < contents@.len() - 1 {
                    assert(state is Value);
                    assert(key@ =~= contents@.subrange(0, p));
                    assert(value@ =~= contents@.subrange(p + 1, i as int));
                    assert(has_value);
                    assert(last_key_whitespace is None);
                    assert(last_value_whitespace is None);
                } else {
                    assert(i0 == contents@.len() - 1);
                    assert(state is PreKey);
                    assert(out@[0].key@ =~= contents@.subrange(0, p));
                    assert(out@[0].value matches Some(v)
                        && v@ =~= contents@.subrange(p + 1, contents@.len() - 1));
                }
            }
        }
    }

    let (pending, in_value) = match state {
        State::Value => (true, true),
        State::PreValue | State::ValueEscape | State::SingleQuoteValue | State::DoubleQuoteValue
        | State::DoubleQuoteValueEscape => (true, false),
        _ => (false, false),
    };
    proof {
        // Under the plain-line hypothesis the loop ends at the newline with
        // the one pair already pushed and the machine back in `PreKey`, so
        // nothing pends and `out` is final.
        if plain_line(contents@) {
            assert(i == contents.len());
            assert(state is PreKey);
            assert(!pending);
        }
    }
    if pending {
        out.push(
            Assignment {
                key: cut(key.as_slice(), last_key_whitespace),
                value: if has_value {
                    Some(cut(value.as_slice(), if in_value {
                        last_value_whitespace
                    } else {
                        None
                    }))
                } else {
                    None
                },
            },
        );
    }
    proof {
        // Each plain line's `=` is unique, so the row-2 postcondition holds
        // for every split that satisfies the hypothesis.
        assert forall|q: int| #[trigger] plain_line_at(contents@, q) implies (
            out@.len() == 1
            && out@[0].key@ == contents@.subrange(0, q)
            && (out@[0].value matches Some(v)
                && v@ == contents@.subrange(q + 1, contents@.len() - 1))
        ) by {
            assert(plain_line(contents@));
            lemma_eq_unique(contents@, p, q);
        }
    }
    out
}

/// In a plain line there is only one `=`: any two splits that satisfy the
/// hypothesis are the same index.
proof fn lemma_eq_unique(c: Seq<u8>, p: int, q: int)
    requires
        plain_line_at(c, p),
        plain_line_at(c, q),
    ensures
        p == q,
{
    // `c[p] == b'='` and every ordinary byte differs from `=`, so neither
    // index can lie in the other's key or value run.
    if p < q {
        assert(plain_byte(c[p]));
    } else if q < p {
        assert(plain_byte(c[q]));
    }
}

} // verus!

/// `parse_env_file()` for one key: the last value assigned to `key`.
/// `Ok(None)` when the key is absent or its last assignment has no value.
/// `Err(())` when any key or value in the file is not valid UTF-8, which
/// makes upstream give up on the whole file with `-EINVAL`.
// port: src/basic/env-file.c parse_env_file_push partial
// port: src/basic/env-file.c check_utf8ness_and_warn partial
#[allow(clippy::result_unit_err)]
pub fn last_value(contents: &[u8], key: &[u8]) -> Result<Option<Vec<u8>>, ()> {
    let mut found = None;
    for a in parse(contents) {
        if std::str::from_utf8(&a.key).is_err() || a.value.as_deref().is_some_and(|v| std::str::from_utf8(v).is_err())
        {
            return Err(());
        }
        if a.key == key {
            found = a.value;
        }
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pairs(s: &str) -> Vec<(String, Option<String>)> {
        parse(s.as_bytes())
            .into_iter()
            .map(|a| {
                (
                    String::from_utf8_lossy(&a.key).into_owned(),
                    a.value.map(|v| String::from_utf8_lossy(&v).into_owned()),
                )
            })
            .collect()
    }

    fn pair(k: &str, v: &str) -> (String, Option<String>) {
        (k.to_owned(), Some(v.to_owned()))
    }

    #[test]
    fn quoting() {
        assert_eq!(pairs("A=b\n"), [pair("A", "b")]);
        assert_eq!(pairs("A = b c  \n"), [pair("A", "b c")]);
        assert_eq!(pairs("A=\"b c\" 'd' e"), [pair("A", "b cde")]);
        assert_eq!(pairs("A=\"x\\$y\\n\""), [pair("A", "x$y\\n")]);
        assert_eq!(pairs("A=b \"c\""), [pair("A", "b \"c\"")]);
        assert_eq!(pairs("A=b\\\nc\n"), [pair("A", "bc")]);
        assert_eq!(pairs("# c\n; d\nA=1\nB\nC=2"), [pair("A", "1"), pair("C", "2")]);
        assert_eq!(pairs("A=\nB=''\n"), [("A".to_owned(), None), ("B".to_owned(), None)]);
    }

    #[test]
    fn last_assignment_wins() {
        assert_eq!(last_value(b"ID=a\nID=b\n", b"ID"), Ok(Some(b"b".to_vec())));
        assert_eq!(last_value(b"ID=a\nID=\n", b"ID"), Ok(None));
        assert_eq!(last_value(b"ID=a\nX=\xff\n", b"ID"), Err(()));
    }
}
