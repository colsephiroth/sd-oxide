#!/bin/sh
# SPDX-License-Identifier: LGPL-2.1-or-later
# Builds crates/sd-oxide-ffi and turns the static library into one
# relocatable object for systemd's libbasic: called by src/basic/meson.build
# when the build is configured with -Dsd-oxide=true.
#
#   build-ffi-object.sh OUTPUT.o DEPFILE CARGO_TARGET_DIR
#
# The object has the members of the static library that the exported
# functions need (the shims, the ports, parts of Rust's std), linked with
# `ld -r`, and then only the exported C functions
# (tools/ffi-symbols.sh) are left global: nothing of Rust's runtime shows
# in libsystemd-shared's symbol table or can clash with another object.
# The script fails if an exported function is missing from the object.
set -eu
out=$1
depfile=$2
target=$3
here=$(cd "$(dirname "$0")" && pwd)
root=$here/..
CARGO=${CARGO:-cargo}
LD=${LD:-ld}
OBJCOPY=${OBJCOPY:-objcopy}
NM=${NM:-nm}

"$CARGO" build --quiet --release --locked -p sd-oxide-ffi \
    --manifest-path "$root/Cargo.toml" --target-dir "$target" ${CARGO_BUILD_JOBS:+-j"$CARGO_BUILD_JOBS"}
lib=$target/release/libsd_oxide_ffi.a

"$here/ffi-symbols.sh" > "$out.symbols"
# Only the members that the exported functions need: the library also has
# parts of Rust's runtime nothing here calls, and some of those want libm,
# which not every program of systemd links.
"$LD" -r $(sed 's/^/-u /' "$out.symbols") "$lib" -o "$out.tmp"
"$OBJCOPY" --keep-global-symbols="$out.symbols" "$out.tmp" "$out"
rm -f "$out.tmp"

"$NM" --defined-only -g "$out" | awk '{ print $3 }' | sort > "$out.defined"
if ! cmp -s "$out.symbols" "$out.defined"; then
    echo "build-ffi-object.sh: the object's global symbols are not the exported functions:" >&2
    diff "$out.symbols" "$out.defined" >&2 || true
    exit 1
fi

# cargo's depfile names the library; ninja wants the object.
sed "s|^[^:]*:|$out:|" "$target/release/libsd_oxide_ffi.d" > "$depfile"
