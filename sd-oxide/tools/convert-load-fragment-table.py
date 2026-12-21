#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Turn systemd's table of unit settings into crates/sd-unit-file/src/settings_table.rs.

    tools/convert-load-fragment-table.py BUILD_DIR/src/core/load-fragment-gperf.gperf \
        > crates/sd-unit-file/src/settings_table.rs

The input is what meson makes of src/core/load-fragment-gperf.gperf.in in a
v263 build directory, so it holds the settings that build was configured
with (the ones of seccomp, SELinux and the like come and go with their
library). Each line maps `Section.Key` to a `config_parse_*()` function, an
argument for it and the field it fills in. The field is of no use here.
"""
import re
import sys

rows = []
for line in open(sys.argv[1]):
    m = re.match(r"^([A-Za-z]+)\.([A-Za-z0-9-]+),\s*(\w+),\s*([^,]+?),\s*(.*)$", line.rstrip())
    if m:
        section, key, func, ltype, _ = m.groups()
        rows.append((section, key, func, ltype))
rows.sort()

print("// SPDX-License-Identifier: LGPL-2.1-or-later")
print("//! The settings of unit files: systemd v263's `load-fragment-gperf.gperf`,")
print("//! converted by `tools/convert-load-fragment-table.py`. Do not edit.")
print()
print("/// One line of the table: `Section.Key`, the `config_parse_*()` function")
print("/// that reads the value (`NULL` for the keys of `[Install]`, which the")
print("/// manager skips), and the function's `ltype` argument as written.")
print("pub struct Item {")
print("    pub section: &'static str,")
print("    pub key: &'static str,")
print("    pub parser: &'static str,")
print("    pub ltype: &'static str,")
print("}")
print()
print("/// Sorted by section, then key.")
print("pub const ITEMS: &[Item] = &[")
for section, key, func, ltype in rows:
    print(f'    Item {{ section: "{section}", key: "{key}", parser: "{func}", ltype: "{ltype}" }},')
print("];")
