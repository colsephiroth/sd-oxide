#!/bin/sh
# SPDX-License-Identifier: LGPL-2.1-or-later
# Prints the names of the C functions that crates/libsystemd defines, one
# per line, sorted: the function of each `shim! { ... fn NAME<'a>(...) ... }`
# in its Rust, and with --public instead the functions of libsystemd.so.0
# among them (not the internal sd_oxide_*) plus the three in variadic.c.
# tools/build-libsystemd.sh exports exactly the --public list;
# tools/build-ffi-object.sh keeps the plain list global in the object for
# systemd's build; tools/progress.py marks the --public list as swapped.
set -eu
cd "$(dirname "$0")/.."
{
    awk '
        /^shim! \{/ { inside = 1; next }
        inside && /^    fn [a-z0-9_]+</ { name = $2; sub(/<.*/, "", name); print name; inside = 0 }
    ' crates/libsystemd/src/*.rs
    if [ "${1:-}" = --public ]; then
        sed -n 's/^_public_ .*[ *]\([a-z0-9_]*\)(.*/\1/p' crates/libsystemd/src/variadic.c
    fi
} | if [ "${1:-}" = --public ]; then grep -v '^sd_oxide_'; else cat; fi | sort
