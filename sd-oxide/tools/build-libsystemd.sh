#!/bin/sh
# SPDX-License-Identifier: LGPL-2.1-or-later
# Builds the Rust libsystemd.so.0: the static library of crates/libsystemd
# and its variadic.c, linked into one shared object.
#
#   build-libsystemd.sh [OUTDIR]         default: target/libsystemd
#
# OUTDIR gets libsystemd.so.0, the symlink libsystemd.so for `cc -lsystemd`,
# and libsystemd.sym, the version script. The script is upstream's
# src/libsystemd/libsystemd.sym with the symbols this library does not
# have taken out, and nothing else changed: every version node stays, so
# each symbol has the node it has upstream. The library's SONAME is
# libsystemd.so.0. The script fails unless the exported symbols are
# exactly those of tools/libsystemd-symbols.sh --public.
#
# Two paths in it depend on the distribution's layout. They are Debian's
# unless the environment names others: SD_OXIDE_LIBDIR (meson's libdir, with
# the prefix) and SD_OXIDE_SPLIT_BIN (0 where /usr/sbin is a link to
# /usr/bin). The tests pass those of the build they compare with.
#
# The library is PARTIAL: sd-daemon, sd-id128, sd-login, sd-path, the
# sending functions of sd-journal and four functions of sd-bus. A program that needs any other symbol of libsystemd does not
# start with it.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$here/..
out=${1:-$root/target/libsystemd}
CARGO=${CARGO:-cargo}
CC=${CC:-cc}
mkdir -p "$out"
out=$(cd "$out" && pwd)

"$CARGO" build --quiet --release --locked -p libsystemd --manifest-path "$root/Cargo.toml"
lib=${CARGO_TARGET_DIR:-$root/target}/release/libsd_libsystemd.a

"$here/libsystemd-symbols.sh" --public > "$out/symbols"
# upstream's version script, restricted to those symbols
awk -v keep="$out/symbols" '
    BEGIN { while ((getline s < keep) > 0) have[s] = 1 }
    /^[ \t]+[a-z0-9_]+;[ \t]*$/ { s = $1; sub(/;$/, "", s); if (!(s in have)) next; if (label != "") print label; label = "" }
    # ld refuses a "global:" with nothing after it: printed with its first symbol
    /^global:/ { label = $0; next }
    /^(local:|\})/ { label = "" }
    { print }
' "$root/../src/libsystemd/libsystemd.sym" > "$out/libsystemd.sym"

"$CC" -O2 -fPIC -fvisibility=hidden -Wall -Wextra -Werror -c "$root/crates/libsystemd/src/variadic.c" -o "$out/variadic.o"
# shellcheck disable=SC2046
"$CC" -shared -o "$out/libsystemd.so.0" \
    -Wl,-soname,libsystemd.so.0 -Wl,--version-script="$out/libsystemd.sym" \
    -Wl,--gc-sections -Wl,-z,relro -Wl,-z,now -Wl,--no-undefined \
    $(sed 's/^/-Wl,-u,/' "$out/symbols") \
    "$out/variadic.o" "$lib" -lgcc_s -lc
ln -sf libsystemd.so.0 "$out/libsystemd.so"

# what the library exports, without the version nodes themselves
readelf --dyn-syms -W "$out/libsystemd.so.0" |
    awk '$4 == "FUNC" && $7 != "UND" { s = $8; sub(/@.*/, "", s); print s }' | sort > "$out/exported"
if ! cmp -s "$out/symbols" "$out/exported"; then
    echo "build-libsystemd.sh: the exported functions are not the expected ones:" >&2
    diff "$out/symbols" "$out/exported" >&2 || true
    exit 1
fi
echo "$out/libsystemd.so.0"
