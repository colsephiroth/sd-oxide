#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# Build tools/oracle/job-type-oracle.c against libsystemd-core and
# libsystemd-shared from a systemd v263 build directory, with the compiler
# flags upstream uses for src/analyze/analyze-verify.c (taken from
# compile_commands.json), which links the same two libraries.
#
#   tools/oracle/build-job-type-oracle.sh BUILD_DIR [OUTPUT]
#
# BUILD_DIR is a meson build directory of the v263 tree, for example the one
# made by `meson setup build -Dmode=release -Dtests=false` at the repository
# root. OUTPUT defaults to BUILD_DIR/sd-oxide-job-type-oracle. The binary finds
# the two libraries in BUILD_DIR through its rpath.
set -eu
build=$(cd "${1:?usage: $0 BUILD_DIR [OUTPUT]}" && pwd)
out=${2:-$build/sd-oxide-job-type-oracle}
here=$(cd "$(dirname "$0")" && pwd)

core=$(cd "$build" && echo src/core/libsystemd-core-*.so)
shared=$(cd "$build" && echo src/shared/libsystemd-shared-*.so)
# SD_ORACLE_NO_NINJA=1 links against the libraries as they are. Without it,
# ninja relinks them when the version stamp is stale, under the feet of
# whatever else is running binaries from BUILD_DIR.
[ -n "${SD_ORACLE_NO_NINJA:-}" ] || ninja -C "$build" "$core" "$shared"

# The compile command meson uses for analyze-verify.c, minus -o, -c, the
# dependency file options and the source itself.
flags=$(python3 - "$build" <<'PY'
import json, shlex, sys
build = sys.argv[1]
for e in json.load(open(build + "/compile_commands.json")):
    if e["file"].endswith("src/analyze/analyze-verify.c"):
        args = e.get("arguments") or shlex.split(e["command"])
        keep, skip = [], False
        for a in args[1:]:
            if skip:
                skip = False
                continue
            if a in ("-o", "-MF", "-MQ", "-MT"):
                skip = True
                continue
            if a in ("-c", "-MD") or a.endswith("analyze-verify.c"):
                continue
            keep.append(a)
        print(e["directory"])
        print(shlex.join(keep))
        break
else:
    sys.exit("analyze-verify.c not found in compile_commands.json")
PY
)
dir=$(printf '%s\n' "$flags" | sed -n 1p)
cflags=$(printf '%s\n' "$flags" | sed -n 2p)

cd "$dir"
# shellcheck disable=SC2086
eval cc $cflags -c "$here/job-type-oracle.c" -o "$out.o"
cc "$out.o" "-Wl,-rpath,$build/src/core:$build/src/shared" \
        "$build/$core" "$build/$shared" -o "$out.new"
mv "$out.new" "$out"
rm -f "$out.o"
echo "$out"
