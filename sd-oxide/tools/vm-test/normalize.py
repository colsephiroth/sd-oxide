#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Prints the "SDO:" lines of a console log of the VM test, with the unit
lists of `systemctl show` (After=, Before=, Requires=, Wants=) sorted: the
manager keeps them in hash sets seeded per boot, so their order differs
from one boot of the same build to the next. Trailing blanks are dropped."""
import re
import sys

for line in open(sys.argv[1], errors="replace"):
    line = line.rstrip()
    if not line.startswith("SDO"):
        continue
    m = re.match(r"(SDO:   (?:After|Before|Requires|Wants)=)(.*)", line)
    print(m.group(1) + " ".join(sorted(m.group(2).split(" "))) if m else line)
