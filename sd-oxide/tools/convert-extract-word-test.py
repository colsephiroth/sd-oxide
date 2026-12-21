#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# Convert the extract_first_word() and extract_first_word_and_warn() tests in
# upstream's src/test/test-extract-word.c into a list of steps for
# crates/sd-unit-file/tests/extract_word_upstream.rs, so the upstream cases
# are carried over exactly rather than retyped.
#
#   tools/convert-extract-word-test.py ../src/test/test-extract-word.c \
#       crates/sd-unit-file/tests/extract_word_upstream.rs \
#       [crates/sd-oxide-ffi/tests/extract_word_upstream.rs]
#
# The optional third file gets the same steps for the C entry point of
# crates/sd-oxide-ffi, called the way C calls it.
import re, sys
src = open(sys.argv[1]).read()
start = src.index('TEST(extract_first_word) {')
end = src.index('TEST(extract_many_words) {')
body = src[start:end]

def stmts(text):
    out, cur, i, depth = [], '', 0, 0
    while i < len(text):
        c = text[i]
        if c == '"':
            j = i + 1
            while text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            cur += text[i:j+1]; i = j + 1; continue
        if c == "'" :
            j = i + 1
            while text[j] != "'":
                j += 2 if text[j] == '\\' else 1
            cur += text[i:j+1]; i = j + 1; continue
        if c == '/' and text[i:i+2] == '/*':
            j = text.index('*/', i); i = j + 2; continue
        if c == '/' and text[i:i+2] == '//':
            j = text.index('\n', i); i = j; continue
        if c == '{': depth += 1
        if c == '}': depth -= 1
        if c == ';' or c in '{}':
            if cur.strip(): out.append(cur.strip())
            cur = ''; i += 1; continue
        cur += c; i += 1
    return out

def cstr_concat(expr):
    """Parse adjacent C string literals and WHITESPACE macro into bytes."""
    expr = expr.strip()
    out = b''
    i = 0
    while i < len(expr):
        if expr[i].isspace(): i += 1; continue
        if expr.startswith('WHITESPACE', i):
            out += b' \t\n\r'; i += len('WHITESPACE'); continue
        if expr[i] != '"': raise ValueError('bad string expr: ' + expr)
        j = i + 1
        while expr[j] != '"':
            if expr[j] == '\\':
                e = expr[j+1]
                if e in 'xX':
                    m = re.match(r'[0-9a-fA-F]+', expr[j+2:])
                    out += bytes([int(m.group(0), 16) & 0xff]); j += 2 + len(m.group(0)); continue
                if e in '01234567':
                    m = re.match(r'[0-7]{1,3}', expr[j+1:])
                    out += bytes([int(m.group(0), 8)]); j += 1 + len(m.group(0)); continue
                simple = {'n': b'\n', 't': b'\t', 'r': b'\r', '\\': b'\\', '"': b'"', "'": b"'", 'a': b'\a', 'b': b'\b', 'f': b'\f', 'v': b'\v', '?': b'?'}
                out += simple[e]; j += 2; continue
            out += expr[j].encode('utf-8'); j += 1
        i = j + 1
    return out

def rs_bytes(b):
    s = ''
    for x in b:
        c = chr(x)
        if c == '"': s += '\\"'
        elif c == '\\': s += '\\\\'
        elif 0x20 <= x < 0x7f: s += c
        else: s += '\\x%02x' % x
    return 'b"%s"' % s

def flags(expr):
    expr = expr.strip()
    if expr == '0': return 'F::NONE'
    parts = [x.strip() for x in expr.split('|')]
    return ' | '.join('F::' + x.replace('EXTRACT_', '') for x in parts)

def sep(expr):
    expr = expr.strip()
    if expr == 'NULL': return 'None'
    return 'Some(&%s[..])' % rs_bytes(cstr_concat(expr))

def split_args(s):
    args, cur, depth, i = [], '', 0, 0
    while i < len(s):
        c = s[i]
        if c == '"':
            j = i + 1
            while s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            cur += s[i:j+1]; i = j + 1; continue
        if c == '(': depth += 1
        if c == ')': depth -= 1
        if c == ',' and depth == 0:
            args.append(cur.strip()); cur = ''; i += 1; continue
        cur += c; i += 1
    if cur.strip(): args.append(cur.strip())
    return args

def call(expr):
    m = re.match(r'(extract_first_word(?:_and_warn)?)\((.*)\)$', expr, re.S)
    if not m: raise ValueError('bad call ' + expr)
    a = split_args(m.group(2))
    warn = m.group(1).endswith('_and_warn')
    return 'warn' if warn else 'plain', sep(a[2]), flags(a[3])

steps = []
unhandled = []
def squeeze(st):
    """Collapse whitespace outside string literals."""
    out, i = '', 0
    while i < len(st):
        c = st[i]
        if c in '"\'':
            j = i + 1
            while st[j] != c:
                j += 2 if st[j] == '\\' else 1
            out += st[i:j+1]; i = j + 1; continue
        if c.isspace():
            if not out.endswith(' '): out += ' '
            i += 1; continue
        out += c; i += 1
    return out.strip()

for st in stmts(body):
    st = squeeze(st)
    if st.startswith('TEST(') or st.startswith('const char') or st.startswith('char *') or st.startswith('free('):
        continue
    m = re.match(r'p = original = (.*)$', st) or re.match(r'p = (".*)$', st)
    if m:
        steps.append('Step::Input(%s)' % rs_bytes(cstr_concat(m.group(1)))); continue
    m = re.match(r'ASSERT_OK_POSITIVE\((.*)\)$', st)
    if m:
        k, s_, f = call(m.group(1)); steps.append('Step::Call(%s, %s, %s, Ok(true))' % (str(k == 'warn').lower(), s_, f)); continue
    m = re.match(r'ASSERT_OK_EQ\((.*), (\d+)\)$', st)
    if m:
        k, s_, f = call(m.group(1)); steps.append('Step::Call(%s, %s, %s, Ok(%s))' % (str(k == 'warn').lower(), s_, f, 'true' if m.group(2) != '0' else 'false')); continue
    m = re.match(r'ASSERT_ERROR\((.*), EINVAL\)$', st)
    if m:
        k, s_, f = call(m.group(1)); steps.append('Step::Call(%s, %s, %s, Err(()))' % (str(k == 'warn').lower(), s_, f)); continue
    m = re.match(r'ASSERT_STREQ\(t, (.*)\)$', st)
    if m:
        steps.append('Step::Word(%s)' % rs_bytes(cstr_concat(m.group(1)))); continue
    if st == 'ASSERT_NULL(t)': steps.append('Step::NoWord'); continue
    if st == 'ASSERT_NOT_NULL(t)': steps.append('Step::SomeWord'); continue
    m = re.match(r'ASSERT_STREQ\(p, (.*)\)$', st)
    if m: steps.append('Step::PIs(%s)' % rs_bytes(cstr_concat(m.group(1)))); continue
    if st == 'ASSERT_NULL(p)': steps.append('Step::PNull'); continue
    if st == 'ASSERT_TRUE(isempty(p))': steps.append('Step::PEmpty'); continue
    m = re.match(r'ASSERT_PTR_EQ\(p, original \+ (\d+)\)$', st)
    if m: steps.append('Step::PAt(%s)' % m.group(1)); continue
    m = re.match(r'ASSERT_NOT_NULL\(startswith\(p, (.*)\)\)$', st)
    if m: steps.append('Step::PStarts(%s)' % rs_bytes(cstr_concat(m.group(1)))); continue
    unhandled.append(st)

print('\n'.join('UNHANDLED: ' + u for u in unhandled), file=sys.stderr)
print(len(steps), 'steps', file=sys.stderr)
with open(sys.argv[2], 'w') as f:
    f.write('''// SPDX-License-Identifier: LGPL-2.1-or-later
//! The `extract_first_word` and `extract_first_word_and_warn` tests from
//! systemd v263's `src/test/test-extract-word.c`, converted mechanically to
//! a list of steps. Regenerate with tools/convert-extract-word-test.py.
//! Do not edit by hand.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::panic, clippy::indexing_slicing)]

use sd_unit_file::words::{extract_first_word, extract_first_word_and_warn, ExtractFlags as F};

enum Step {
    /// `p = original = "..."`
    Input(&'static [u8]),
    /// A call: and_warn, separators, flags, and the expected result:
    /// `Ok(true)` a word, `Ok(false)` none, `Err(())` -EINVAL.
    Call(bool, Option<&'static [u8]>, F, Result<bool, ()>),
    /// `ASSERT_STREQ(t, "...")`
    Word(&'static [u8]),
    /// `ASSERT_NULL(t)`
    NoWord,
    /// `ASSERT_NOT_NULL(t)`
    SomeWord,
    /// `ASSERT_STREQ(p, "...")`
    PIs(&'static [u8]),
    /// `ASSERT_NULL(p)`
    PNull,
    /// `ASSERT_TRUE(isempty(p))`
    PEmpty,
    /// `ASSERT_PTR_EQ(p, original + N)`
    PAt(usize),
    /// `ASSERT_NOT_NULL(startswith(p, "..."))`
    PStarts(&'static [u8]),
}

#[rustfmt::skip]
fn steps() -> Vec<Step> {
    vec![
''')
    for s_ in steps:
        f.write('        %s,\n' % s_)
    f.write('''    ]
}

#[test]
fn upstream_extract_word_tests() {
    let mut original: &[u8] = b"";
    let mut p: Option<&[u8]> = None;
    let mut t: Option<Vec<u8>> = None;
    let offset = |original: &[u8], p: &[u8]| p.as_ptr() as usize - original.as_ptr() as usize;
    for (n, step) in steps().iter().enumerate() {
        let ctx = || format!("step {n}, input {:?}", String::from_utf8_lossy(original));
        match step {
            Step::Input(s) => {
                original = s;
                p = Some(s);
            }
            Step::Call(warn, sep, flags, want) => {
                let r = if *warn {
                    extract_first_word_and_warn(&mut p, *sep, *flags).map(|(w, _)| w)
                } else {
                    extract_first_word(&mut p, *sep, *flags)
                };
                match (&r, want) {
                    (Ok(w), Ok(some)) => assert_eq!(w.is_some(), *some, "{}", ctx()),
                    (Err(_), Err(())) => {}
                    _ => panic!("{}: got {r:?}, want {want:?}", ctx()),
                }
                // Upstream leaves t untouched on error.
                if let Ok(w) = r {
                    t = w;
                }
            }
            Step::Word(w) => assert_eq!(t.as_deref(), Some(*w), "{}", ctx()),
            Step::NoWord => assert_eq!(t, None, "{}", ctx()),
            Step::SomeWord => assert!(t.is_some(), "{}", ctx()),
            Step::PIs(s) => assert_eq!(p, Some(*s), "{}", ctx()),
            Step::PNull => assert_eq!(p, None, "{}", ctx()),
            Step::PEmpty => assert!(p.is_none_or(|p| p.is_empty() || p[0] == 0), "{}: p = {p:?}", ctx()),
            Step::PAt(at) => {
                let got = p.map(|p| offset(original, p));
                assert_eq!(got, Some(*at), "{}", ctx());
            }
            Step::PStarts(s) => assert!(p.is_some_and(|p| p.starts_with(s)), "{}: p = {p:?}", ctx()),
        }
    }
}
''')

if len(sys.argv) > 3:
    with open(sys.argv[3], 'w') as f:
        f.write('''// SPDX-License-Identifier: LGPL-2.1-or-later
//! The `extract_first_word` and `extract_first_word_and_warn` tests from
//! systemd v263's `src/test/test-extract-word.c`, converted mechanically to
//! a list of steps and run against the C entry point `extract_first_word()`
//! of this crate, with a `const char **` cursor and a `char **` result as C
//! passes them. `extract_first_word_and_warn()` stays C in the swapped
//! build; its steps are run with what it does around the call (try again
//! with `EXTRACT_UNESCAPE_RELAX`, from where the cursor was).
//! Regenerate with tools/convert-extract-word-test.py. Do not edit by hand.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::panic, clippy::indexing_slicing)]

use sd_oxide_ffi::cmem::{CursorArg, CursorSlot, OptStr, Out, RetSlot};
use sd_oxide_ffi::extract_word::extract_first_word;
use sd_unit_file::words::ExtractFlags as F;
use std::ffi::{c_int, CStr, CString};

enum Step {
    /// `p = original = "..."`
    Input(&'static [u8]),
    /// A call: and_warn, separators, flags, and the expected result:
    /// `Ok(true)` a word, `Ok(false)` none, `Err(())` -EINVAL.
    Call(bool, Option<&'static [u8]>, F, Result<bool, ()>),
    /// `ASSERT_STREQ(t, "...")`
    Word(&'static [u8]),
    /// `ASSERT_NULL(t)`
    NoWord,
    /// `ASSERT_NOT_NULL(t)`
    SomeWord,
    /// `ASSERT_STREQ(p, "...")`
    PIs(&'static [u8]),
    /// `ASSERT_NULL(p)`
    PNull,
    /// `ASSERT_TRUE(isempty(p))`
    PEmpty,
    /// `ASSERT_PTR_EQ(p, original + N)`
    PAt(usize),
    /// `ASSERT_NOT_NULL(startswith(p, "..."))`
    PStarts(&'static [u8]),
}

#[rustfmt::skip]
fn steps() -> Vec<Step> {
    vec![
''')
        for s_ in steps:
            f.write('        %s,\n' % s_)
        f.write('''    ]
}

/// One call of the entry point with `*p == original + at` (NULL for
/// `None`): the return value and where `*p` is afterwards. `t` is `*ret`.
fn call(original: &CStr, at: Option<usize>, sep: Option<&CStr>, flags: F, t: &mut RetSlot) -> (c_int, Option<usize>) {
    let rest = at.map(|at| CStr::from_bytes_with_nul(&original.to_bytes_with_nul()[at..]).unwrap());
    let mut slot = CursorSlot::new(rest);
    let r = extract_first_word(CursorArg::from_slot(&mut slot), Out::from_slot(t), OptStr::from_cstr(sep), c_int::from(flags.bits()));
    (r, slot.offset().map(|o| o + at.unwrap_or(0)))
}

#[test]
fn upstream_extract_word_tests() {
    let mut original = CString::default();
    let mut p: Option<usize> = None;
    // `t` of the C test: the word of the last successful call.
    let mut t: Option<Vec<u8>> = None;
    for (n, step) in steps().iter().enumerate() {
        let ctx = || format!("step {n}, input {:?}", original);
        let rest = |p: Option<usize>| p.map(|at| &original.to_bytes()[at..]);
        match step {
            Step::Input(s) => {
                // As in C, the string ends at its first NUL.
                let end = s.iter().position(|&c| c == 0).unwrap_or(s.len());
                original = CString::new(&s[..end]).unwrap();
                p = Some(0);
            }
            Step::Call(warn, sep, flags, want) => {
                let sep = sep.map(|s| CString::new(s).unwrap());
                let mut slot = RetSlot::new();
                let save = p;
                let (mut r, mut after) = call(&original, p, sep.as_deref(), *flags, &mut slot);
                // extract_first_word_and_warn(): "retry it with
                // EXTRACT_UNESCAPE_RELAX" from the saved position.
                if *warn && r < 0 && !flags.contains(F::UNESCAPE_RELAX) {
                    assert!(slot.is_null(), "{}: *ret written on failure", ctx());
                    (r, after) = call(&original, save, sep.as_deref(), *flags | F::UNESCAPE_RELAX, &mut slot);
                }
                p = after;
                match (r, want) {
                    (1, Ok(true)) | (0, Ok(false)) => t = slot.take(),
                    // Upstream leaves t untouched on error.
                    (-22, Err(())) => assert!(slot.is_null(), "{}: *ret written on failure", ctx()),
                    _ => panic!("{}: got {r}, want {want:?}", ctx()),
                }
                if r == 0 {
                    assert_eq!(t, None, "{}", ctx());
                }
            }
            Step::Word(w) => assert_eq!(t.as_deref(), Some(*w), "{}", ctx()),
            Step::NoWord => assert_eq!(t, None, "{}", ctx()),
            Step::SomeWord => assert!(t.is_some(), "{}", ctx()),
            Step::PIs(s) => assert_eq!(rest(p), Some(*s), "{}", ctx()),
            Step::PNull => assert_eq!(p, None, "{}", ctx()),
            Step::PEmpty => assert!(rest(p).is_none_or(<[u8]>::is_empty), "{}: p = {p:?}", ctx()),
            Step::PAt(at) => assert_eq!(p, Some(*at), "{}", ctx()),
            Step::PStarts(s) => assert!(rest(p).is_some_and(|p| p.starts_with(s)), "{}: p = {p:?}", ctx()),
        }
    }
}
''')
