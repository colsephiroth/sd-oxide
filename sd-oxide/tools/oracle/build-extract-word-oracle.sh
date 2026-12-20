#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# Build tools/oracle/extract-word-oracle.c against libbasic from a systemd
# v263 build directory, with the same compiler flags upstream uses for
# src/basic/extract-word.c (taken from compile_commands.json).
#
#   tools/oracle/build-extract-word-oracle.sh BUILD_DIR [OUTPUT]
#
# BUILD_DIR is a meson build directory of the v263 tree, for example the one
# made by `meson setup build -Dmode=release -Dtests=false` at the repository
# root. OUTPUT defaults to BUILD_DIR/sd-oxide-extract-word-oracle.
set -eu
build=$(cd "${1:?usage: $0 BUILD_DIR [OUTPUT]}" && pwd)
out=${2:-$build/sd-oxide-extract-word-oracle}
here=$(cd "$(dirname "$0")" && pwd)

ninja -C "$build" src/basic/libbasic.a src/libc/libc-wrapper.a

# The compile command meson uses for extract-word.c, minus -o, -c, the
# dependency file options and the source itself.
flags=$(python3 - "$build" <<'PY'
import json, shlex, sys
build = sys.argv[1]
for e in json.load(open(build + "/compile_commands.json")):
    if e["file"].endswith("src/basic/extract-word.c"):
        args = e.get("arguments") or shlex.split(e["command"])
        keep, skip = [], False
        for a in args[1:]:
            if skip:
                skip = False
                continue
            if a in ("-o", "-MF", "-MQ", "-MT"):
                skip = True
                continue
            if a in ("-c", "-MD") or a.endswith("extract-word.c"):
                continue
            keep.append(a)
        print(e["directory"])
        print(shlex.join(keep))
        break
else:
    sys.exit("extract-word.c not found in compile_commands.json")
PY
)
dir=$(printf '%s\n' "$flags" | sed -n 1p)
cflags=$(printf '%s\n' "$flags" | sed -n 2p)

cd "$dir"
# shellcheck disable=SC2086
eval cc $cflags -c "$here/extract-word-oracle.c" -o "$out.o"
# libbasic calls the syscall shims in libc-wrapper, as upstream's own
# static links do.
cc "$out.o" -Wl,--start-group "$build/src/basic/libbasic.a" \
        "$build/src/libc/libc-wrapper.a" -Wl,--end-group -lcap -lm -o "$out"
rm -f "$out.o"
echo "$out"
