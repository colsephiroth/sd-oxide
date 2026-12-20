#!/bin/sh
# SPDX-License-Identifier: LGPL-2.1-or-later
# Prints the names of the C functions that crates/sd-oxide-ffi exports, one
# per line: the function of each `shim! { ... fn NAME<'a>(...) ... }`. The
# build (tools/build-ffi-object.sh) keeps exactly these symbols global, and
# tools/progress.py marks exactly these functions as swapped.
set -eu
cd "$(dirname "$0")/.."
awk '
    /^shim! \{/ { inside = 1; next }
    inside && /^    fn [a-z0-9_]+</ { name = $2; sub(/<.*/, "", name); print name; inside = 0 }
' crates/sd-oxide-ffi/src/*.rs | sort
