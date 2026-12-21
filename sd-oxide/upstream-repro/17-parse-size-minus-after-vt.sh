#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #17: parse_size() refuses negative numbers by looking
# for '-' where it stopped skipping WHITESPACE (space, tab, LF, CR), but
# strtoull() also skips vertical tab and form feed, so "\v-N" and "\f-N" are
# taken, as 2^64 - N.
#
#   17-parse-size-minus-after-vt.sh BUILD_DIR_OR_PREFIX
#
# Route: stock binaries only. MemoryMax=, MemoryLow= and MemoryHigh= in a
# unit file go through parse_size(); `systemd --user --test` loads the unit
# without starting anything and dumps what it parsed.
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"

printf '[Service]\nExecStart=/bin/true\nMemoryHigh=-5\nMemoryMax=\v-18446744073709540000\nMemoryLow=\f-18446744073709551611K\n' \
        > "$units/size.service"
printf '[Unit]\nWants=size.service\n' > "$units/default.target"
show "$units/size.service"
say "^K is a vertical tab (0x0b), ^L a form feed (0x0c)."
say "2^64 - 18446744073709540000 = 11616; (2^64 - 18446744073709551611) * 1024 = 5120."

dump_lines size.service 'Unit Load State|\<Memory(Low|High|Max):'
[[ $out == *"Unit Load State: loaded"* ]] || die "size.service is not loaded"

high=$(printf '%s\n' "$out" | sed -n 's/^\t*MemoryHigh: //p')
max=$(printf '%s\n' "$out" | sed -n 's/^\t*MemoryMax: //p')
low=$(printf '%s\n' "$out" | sed -n 's/^\t*MemoryLow: //p')
say "control: MemoryHigh=-5 is refused (logged above) and keeps its default, $high"
[ "$high" = 18446744073709551615 ] || die "the control MemoryHigh=-5 was not refused"
if [ "$max" = 11616 ] && [ "$low" = 5120 ]; then
        verdict present
elif [ "$max" = 18446744073709551615 ] && [ "$low" = 0 ]; then
        verdict absent
fi
die "unexpected values, read the transcript"
