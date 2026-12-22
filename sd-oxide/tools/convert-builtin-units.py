#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Turn systemd's built-in unit files into crates/sd-unit-file/src/builtin_units.rs.

    tools/convert-builtin-units.py BUILD_DIR/src/core/builtin-units.inc \
        > crates/sd-unit-file/src/builtin_units.rs

The input is what src/core/generate-builtin-units.py makes of the unit files
meson lists as `embedded_units` in a v263 build directory: one line
`{ "NAME", "DATA" },` per unit, DATA being the unit file without comments
and empty lines, as a C string literal with `\\\\`, `\\"` and `\\n` escaped.
"""
import re
import sys

rows = []
for line in open(sys.argv[1]):
    line = line.rstrip("\n")
    if not line:
        continue
    m = re.fullmatch(r'\{ "([^"\\]+)", "((?:[^"\\]|\\[\\"n])*)" \},', line)
    if not m:
        sys.exit(f"cannot read this line: {line[:60]}")
    rows.append(m.groups())

print("// SPDX-License-Identifier: LGPL-2.1-or-later")
print("//! The unit files systemd v263 carries in the manager itself:")
print("//! `builtin-units.inc`, converted by `tools/convert-builtin-units.py`.")
print("//! Do not edit.")
print()
print("/// Name and contents, in upstream's order. The escapes of a C string")
print("/// literal that occur (backslash, double quote and `n` after a")
print("/// backslash) mean the same in Rust.")
print("pub const UNITS: &[(&str, &str)] = &[")
for name, data in rows:
    print(f'    ("{name}", "{data}"),')
print("];")
