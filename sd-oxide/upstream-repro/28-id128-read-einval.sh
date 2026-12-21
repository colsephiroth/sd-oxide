#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #28: id128_read_fd() answers an invalid ID file of 13
# or 14 bytes with -EINVAL; its own comment and sd_id128_get_machine(3)
# say -EUCLEAN for invalid contents, and every other length gets that.
#
#   28-id128-read-einval.sh BUILD_DIR
#
# Route: a harness (harness/id128-read.c) that calls id128_read_at() of the
# build's libsystemd-shared with the flags sd_id128_get_machine() uses.
# sd_id128_get_machine() reads /etc/machine-id only, which cannot be
# replaced without root.
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"

shared=$(ls "$build"/src/shared/libsystemd-shared-*.so 2>/dev/null | head -n1) || :
[ -n "$shared" ] || die "libsystemd-shared not built in $build"
say "building harness/id128-read.c against ${shared#"$build"/}"
"${CC:-cc}" "$repro_dir/harness/id128-read.c" "$shared" "-Wl,-rpath,$(dirname "$shared")" -o "$scratch/id128-read" ||
        die "the harness does not link against this build"

try() { # NAME CONTENTS (printf format)
        # shellcheck disable=SC2059
        printf "$2" > "$scratch/$1"
        show "$scratch/$1"
        run "$scratch/id128-read" "$scratch/$1"
}

say "controls: a valid ID, the word 'uninitialized', and invalid contents of 12 and 33 bytes"
try valid '0123456789abcdef0123456789abcdef\n'
[[ $out == "id128_read_at() = 0" ]] || die "the valid ID was not read"
try uninitialized 'uninitialized\n'
[[ $out == *"(-ENOPKG)"* ]] || die "'uninitialized' did not give -ENOPKG"
try invalid12 '0123456789ab'
[[ $out == *"(-EUCLEAN)"* ]] || die "invalid contents of 12 bytes did not give -EUCLEAN"
try invalid33 '0123456789abcdef0123456789abcdeg\n'
[[ $out == *"(-EUCLEAN)"* ]] || die "invalid contents of 33 bytes did not give -EUCLEAN"

say "the case: invalid contents of 13 and of 14 bytes"
try invalid13 '0123456789abc'
r13=$out
try invalid14 '0123456789abc\n'
r14=$out
if [[ $r13 == *"(-EINVAL)"* && $r14 == *"(-EINVAL)"* ]]; then
        verdict present
elif [[ $r13 == *"(-EUCLEAN)"* && $r14 == *"(-EUCLEAN)"* ]]; then
        verdict absent
fi
die "unexpected results, read the transcript"
