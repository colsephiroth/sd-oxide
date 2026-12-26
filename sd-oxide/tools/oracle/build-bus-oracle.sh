#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# Builds tools/oracle/bus-oracle.c against the libsystemd-shared of a
# systemd v263 build directory, with the compiler flags upstream uses for
# src/libsystemd/sd-bus/test-bus-signature.c (taken from
# compile_commands.json), which links the same library. The build must be
# one without -Dsd-oxide=true and with -Dtests=true.
#
#   tools/oracle/build-bus-oracle.sh BUILD_DIR OUTPUT
#
# Nothing in BUILD_DIR is built or changed. The binary finds the library
# in BUILD_DIR through its rpath.
set -eu
build=$(cd "${1:?usage: $0 BUILD_DIR OUTPUT}" && pwd)
out=${2:?usage: $0 BUILD_DIR OUTPUT}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$(dirname "$out")"
out=$(cd "$(dirname "$out")" && pwd)/$(basename "$out")

shared=$(cd "$build" && echo src/shared/libsystemd-shared-*.so)
[ -e "$build/$shared" ] || { echo "$0: no libsystemd-shared in $build" >&2; exit 1; }

flags=$(python3 - "$build" <<'PY'
import json, shlex, sys
build = sys.argv[1]
for e in json.load(open(build + "/compile_commands.json")):
    if e["file"].endswith("src/libsystemd/sd-bus/test-bus-signature.c"):
        args = e.get("arguments") or shlex.split(e["command"])
        keep, skip = [], False
        for a in args[1:]:
            if skip:
                skip = False
                continue
            if a in ("-o", "-MF", "-MQ", "-MT"):
                skip = True
                continue
            if a in ("-c", "-MD") or a.endswith("test-bus-signature.c"):
                continue
            keep.append(a)
        print(e["directory"])
        print(shlex.join(keep))
        break
else:
    sys.exit("test-bus-signature.c not found in compile_commands.json (a build with -Dtests=true is needed)")
PY
)
dir=$(printf '%s\n' "$flags" | sed -n 1p)
cflags=$(printf '%s\n' "$flags" | sed -n 2p)

ffi_cflags=$(pkg-config --cflags libffi)
ffi_libs=$(pkg-config --libs libffi)

cd "$dir"
# shellcheck disable=SC2086
eval cc $cflags $ffi_cflags -c "$here/bus-oracle.c" -o "$out.o"
# shellcheck disable=SC2086
cc "$out.o" "-Wl,-rpath,$build/src/shared" "$build/$shared" $ffi_libs -o "$out.new"
mv "$out.new" "$out"
rm -f "$out.o"
echo "$out"
