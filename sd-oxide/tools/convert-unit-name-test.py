#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# Convert the tests of upstream's src/test/test-unit-name.c for the
# functions that crates/sd-oxide-ffi provides into
# crates/sd-oxide-ffi/tests/unit_name_upstream.rs, so the upstream cases are
# carried over exactly rather than retyped. Only the statements of the
# TEST() bodies are converted: calls of the `test_..._one()` helpers and
# `ASSERT_TRUE/FALSE(function(...))`. The helpers themselves are written by
# hand in tests/common/mod.rs, after upstream's.
#
#   tools/convert-unit-name-test.py ../src/test/test-unit-name.c \
#       crates/sd-oxide-ffi/tests/unit_name_upstream.rs
import re, sys

# TEST() name -> converted; the rest of the file tests functions that are
# not swapped (mangling, unit_name_from_path(), app IDs) or needs a manager.
TESTS = ['unit_name_is_valid', 'unit_name_replace_instance', 'unit_name_is_hashed',
         'unit_name_from_path_instance', 'unit_name_to_path', 'unit_instance_is_valid',
         'unit_prefix_is_valid', 'slice_name_is_valid', 'build_parent_slice', 'unit_name_template',
         'unit_name_path_unescape', 'unit_name_to_prefix', 'unit_name_prefix_equal']

def c_bytes(lit):
    out, j = b'', 1
    while lit[j] != '"':
        if lit[j] == '\\':
            e = lit[j + 1]
            if e in 'xX':
                m = re.match(r'[0-9a-fA-F]+', lit[j + 2:])
                out += bytes([int(m.group(0), 16) & 0xff]); j += 2 + len(m.group(0)); continue
            if e in '01234567':
                m = re.match(r'[0-7]{1,3}', lit[j + 1:])
                out += bytes([int(m.group(0), 8)]); j += 1 + len(m.group(0)); continue
            out += {'n': b'\n', 't': b'\t', 'r': b'\r', '\\': b'\\', '"': b'"', "'": b"'"}[e]; j += 2; continue
        out += lit[j].encode('utf-8'); j += 1
    assert j == len(lit) - 1, lit
    return out

def rs_bytes(b):
    s = ''
    for x in b:
        c = chr(x)
        if c == '"': s += '\\"'
        elif c == '\\': s += '\\\\'
        elif 0x20 <= x < 0x7f: s += c
        else: s += '\\x%02x' % x
    return 'S(b"%s")' % s

def split_args(s):
    args, cur, depth, i = [], '', 0, 0
    while i < len(s):
        c = s[i]
        if c == '"':
            j = i + 1
            while s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            cur += s[i:j + 1]; i = j + 1; continue
        if c == '(': depth += 1
        if c == ')': depth -= 1
        if c == ',' and depth == 0:
            args.append(cur.strip()); cur = ''; i += 1; continue
        cur += c; i += 1
    if cur.strip(): args.append(cur.strip())
    return args

def arg(a):
    a = re.sub(r'/\*.*?\*/', '', a).strip()
    if a.startswith('"'): return rs_bytes(c_bytes(a))
    if a == 'NULL': return 'None'
    if a == 'SPECIAL_ROOT_SLICE': return rs_bytes(b'-.slice')
    if a in ('true', 'false') or re.fullmatch(r'-?\d+', a): return a
    if re.fullmatch(r'-E[A-Z]+', a): return a
    if re.fullmatch(r'UNIT_NAME_[A-Z]+(\|UNIT_NAME_[A-Z]+)*', a): return a.replace('UNIT_NAME_', '').replace('|', ' | ')
    raise ValueError('argument not understood: ' + a)

def statements(body):
    out, cur, i = [], '', 0
    while i < len(body):
        c = body[i]
        if c == '"':
            j = i + 1
            while body[j] != '"':
                j += 2 if body[j] == '\\' else 1
            cur += body[i:j + 1]; i = j + 1; continue
        if c == ';':
            if cur.strip(): out.append(cur.strip())
            cur = ''; i += 1; continue
        cur += c; i += 1
    return out

src = open(sys.argv[1], encoding='utf-8').read()
lines, count = [], 0
for name in TESTS:
    start = src.index('TEST(%s) {' % name)
    end = src.index('\n}\n', start)
    lines.append('    // TEST(%s)' % name)
    for st in statements(src[src.index('{', start) + 1:end]):
        st = re.sub(r'^(\s*/\*.*?\*/\s*)+', '', st, flags=re.S)
        if 'FALLBACK_DEFAULT_TARGET' in st:
            # A value of the build's configuration, not a fixed string.
            continue
        m = re.fullmatch(r'(test_\w+_one)\((.*)\)', st, re.S)
        if m:
            lines.append('    %s(%s);' % (m.group(1), ', '.join(arg(a) for a in split_args(m.group(2)))))
            count += 1
            continue
        m = re.fullmatch(r'ASSERT_(TRUE|FALSE)\((\w+)\((.*)\)\)', st, re.S)
        if m:
            lines.append('    assert!(%s%s(%s));' % ('' if m.group(1) == 'TRUE' else '!', m.group(2),
                                                 ', '.join(arg(a) for a in split_args(m.group(3)))))
            count += 1
            continue
        raise ValueError('statement not understood in TEST(%s): %s' % (name, st))

with open(sys.argv[2], 'w', encoding='utf-8') as f:
    f.write('''// SPDX-License-Identifier: LGPL-2.1-or-later
//! The tests of systemd v263's `src/test/test-unit-name.c` for the
//! functions this crate provides, converted mechanically: the statements
//! of %d TEST() bodies, %d cases. The helpers they call are in
//! `common/mod.rs`. Regenerate with tools/convert-unit-name-test.py. Do not
//! edit by hand.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::panic)]

mod common;
use common::*;

#[rustfmt::skip]
#[test]
fn upstream_unit_name_tests() {
''' % (len(TESTS), count))
    f.write('\n'.join(lines))
    f.write('\n}\n')
print(count, 'cases', file=sys.stderr)
