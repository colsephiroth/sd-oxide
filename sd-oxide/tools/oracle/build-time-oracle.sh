#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# Build tools/oracle/time-oracle.c against libbasic from a systemd
# v263 build directory, with the same compiler flags upstream uses for
# src/basic/time-util.c (taken from compile_commands.json).
#
#   tools/oracle/build-time-oracle.sh BUILD_DIR [OUTPUT]
#
# BUILD_DIR is a meson build directory of the v263 tree, for example the one
# made by `meson setup build -Dmode=release -Dtests=false` at the repository
# root. OUTPUT defaults to BUILD_DIR/sd-oxide-time-oracle.
set -eu
build=$(cd "${1:?usage: $0 BUILD_DIR [OUTPUT]}" && pwd)
out=${2:-$build/sd-oxide-time-oracle}
here=$(cd "$(dirname "$0")" && pwd)

[ -n "${SD_ORACLE_NO_NINJA:-}" ] || ninja -C "$build" src/basic/libbasic.a src/libc/libc-wrapper.a

# The compile command meson uses for time-util.c, minus -o, -c, the
# dependency file options and the source itself.
flags=$(python3 - "$build" <<'PY'
import json, shlex, sys
build = sys.argv[1]
for e in json.load(open(build + "/compile_commands.json")):
    if e["file"].endswith("src/basic/time-util.c"):
        args = e.get("arguments") or shlex.split(e["command"])
        keep, skip = [], False
        for a in args[1:]:
            if skip:
                skip = False
                continue
            if a in ("-o", "-MF", "-MQ", "-MT"):
                skip = True
                continue
            if a in ("-c", "-MD") or a.endswith("time-util.c"):
                continue
            keep.append(a)
        print(e["directory"])
        print(shlex.join(keep))
        break
else:
    sys.exit("time-util.c not found in compile_commands.json")
PY
)
dir=$(printf '%s\n' "$flags" | sed -n 1p)
cflags=$(printf '%s\n' "$flags" | sed -n 2p)

cd "$dir"
# shellcheck disable=SC2086
eval cc $cflags -c "$here/time-oracle.c" -o "$out.o"
# libbasic calls the syscall shims in libc-wrapper, as upstream's own
# static links do.
cc "$out.o" -Wl,--start-group "$build/src/basic/libbasic.a" \
        "$build/src/libc/libc-wrapper.a" -Wl,--end-group -lcap -lm -o "$out"
rm -f "$out.o"
echo "$out"
