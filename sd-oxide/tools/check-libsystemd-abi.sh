#!/bin/sh
# SPDX-License-Identifier: LGPL-2.1-or-later
# Compares the ELF interface of the Rust libsystemd.so.0 with that of a
# libsystemd.so.0 built from upstream v263.
#
#   check-libsystemd-abi.sh UPSTREAM_LIBRARY [OURS]
#
# OURS defaults to target/libsystemd/libsystemd.so.0, which
# tools/build-libsystemd.sh makes. Checked with readelf:
#   - the SONAME is the same (libsystemd.so.0);
#   - every function ours exports is exported by upstream's under the same
#     version node (name@@LIBSYSTEMD_nnn), and ours exports nothing else;
#   - ours defines the same version nodes, all of them, so a program linked
#     against upstream's finds every node it asks for.
# What it does not check: prototypes (the differential tests call every
# function through upstream's sd-daemon.h, sd-id128.h, sd-login.h and
# sd-path.h), and
# the symbols of upstream's library that ours does not have yet, which it
# counts.
# Prints one line and exits 1 on any difference.
set -eu
theirs=$1
ours=${2:-$(dirname "$0")/../target/libsystemd/libsystemd.so.0}
READELF=${READELF:-readelf}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

soname() { "$READELF" -dW "$1" | sed -n 's/.*(SONAME).*\[\(.*\)\]/\1/p'; }
# Defined, global, default-version functions: NAME@@NODE.
functions() {
    "$READELF" --dyn-syms -W "$1" |
        awk '$4 == "FUNC" && ($5 == "GLOBAL" || $5 == "WEAK") && $7 != "UND" && $8 ~ /@@/ { print $8 }' | sort
}
nodes() { "$READELF" -VW "$1" | sed -n 's/.*Name: \(LIBSYSTEMD_[0-9]*\).*/\1/p' | sort -u; }

functions "$theirs" > "$tmp/theirs"
functions "$ours" > "$tmp/ours"
nodes "$theirs" > "$tmp/theirs.nodes"
nodes "$ours" > "$tmp/ours.nodes"

differences=0
if [ "$(soname "$ours")" != "$(soname "$theirs")" ]; then
    echo "SONAME: ours $(soname "$ours"), upstream's $(soname "$theirs")" >&2
    differences=$((differences + 1))
fi
# Ours, but not upstream's under that version.
comm -23 "$tmp/ours" "$tmp/theirs" > "$tmp/extra"
if [ -s "$tmp/extra" ]; then
    echo "exported by ours, not by upstream's under that version:" >&2
    cat "$tmp/extra" >&2
    differences=$((differences + $(wc -l < "$tmp/extra")))
fi
if ! cmp -s "$tmp/ours.nodes" "$tmp/theirs.nodes"; then
    echo "version nodes differ:" >&2
    diff "$tmp/ours.nodes" "$tmp/theirs.nodes" >&2 || true
    differences=$((differences + 1))
fi
echo "abi: soname $(soname "$ours"), $(wc -l < "$tmp/ours") of upstream's $(wc -l < "$tmp/theirs") functions exported," \
    "$(wc -l < "$tmp/ours.nodes") version nodes, $differences differences"
[ "$differences" -eq 0 ]
