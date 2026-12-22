#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #37: in a calendar expression whose days count from the
# end of the month (`~`), chain_valid() takes 3 off the upper bound of the
# day again for every further value of a list. `*-*~28` and `*-*~27..28`
# are accepted, `*-*~27,28` is refused, and so is `*-*~1,26`, although each
# value alone is fine.
#
#   37-calendar-end-of-month-list.sh BUILD_DIR_OR_PREFIX
#
# Route: stock binaries only (`systemd-analyze calendar`).
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"
analyze=$(find_bin systemd-analyze)
export TZ=UTC
base='--base-time=2026-01-01 00:00:00 UTC'

say "control: each value alone, and the two as a range"
run "$analyze" calendar "$base" '*-*~28'
one_status=$status
run "$analyze" calendar "$base" '*-*~27'
other_status=$status
run "$analyze" calendar "$base" '*-*~27..28'
range_status=$status
say "control: the same list counted from the start of the month"
run "$analyze" calendar "$base" '*-*-27,28'
plain_status=$status
[ "$one_status" -eq 0 ] && [ "$other_status" -eq 0 ] && [ "$range_status" -eq 0 ] && [ "$plain_status" -eq 0 ] ||
        die "a control was refused"

say "the two values as a list:"
run "$analyze" calendar "$base" '*-*~27,28'
list_status=$status list_out=$out
say "the second value of a list may be 25 at most, the third 22:"
run "$analyze" calendar "$base" '*-*~1,25'
ok2_status=$status
run "$analyze" calendar "$base" '*-*~1,26'
bad2_status=$status
run "$analyze" calendar "$base" '*-*~1,2,22'
ok3_status=$status
run "$analyze" calendar "$base" '*-*~1,2,23'
bad3_status=$status

if [ "$list_status" -ne 0 ] && [[ $list_out == *"Invalid argument"* ]] &&
   [ "$ok2_status" -eq 0 ] && [ "$bad2_status" -ne 0 ] && [ "$ok3_status" -eq 0 ] && [ "$bad3_status" -ne 0 ]; then
        verdict present
elif [ "$list_status" -eq 0 ] && [ "$bad2_status" -eq 0 ] && [ "$bad3_status" -eq 0 ]; then
        verdict absent
fi
die "mixed outcome, read the transcript"
