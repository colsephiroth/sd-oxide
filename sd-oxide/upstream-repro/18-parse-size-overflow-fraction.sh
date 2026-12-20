#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #18: parse_size()'s overflow check
# `l + (frac > 0) > ULLONG_MAX / factor` wraps to 0 when l is ULLONG_MAX and
# there is a fraction, so 18446744073709551615.5K is taken (as a wrapped
# product) where 18446744073709551615K is refused.
#
#   18-parse-size-overflow-fraction.sh BUILD_DIR_OR_PREFIX
#
# Route: stock binaries only, as in 17.
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"

cat > "$units/size.service" <<'UNIT'
[Service]
ExecStart=/bin/true
MemoryHigh=18446744073709551615K
MemorySwapMax=18446744073709551615.5K
UNIT
printf '[Unit]\nWants=size.service\n' > "$units/default.target"
show "$units/size.service"
say "18446744073709551615 * 1024 mod 2^64 = 18446744073709550592, plus 0.5 * 1024 = 18446744073709551104."

dump_lines size.service 'Unit Load State|\<Memory(High|SwapMax):'
[[ $out == *"Unit Load State: loaded"* ]] || die "size.service is not loaded"

high=$(printf '%s\n' "$out" | sed -n 's/^\t*MemoryHigh: //p')
swap=$(printf '%s\n' "$out" | sed -n 's/^\t*MemorySwapMax: //p')
say "control: MemoryHigh=18446744073709551615K is refused (logged above) and keeps its default, $high"
[ "$high" = 18446744073709551615 ] || die "the control without a fraction was not refused"
[[ $log == *"size.service:3:"* ]] || die "no log line for the control"
if [ "$swap" = 18446744073709551104 ]; then
        verdict present
elif [ "$swap" = 18446744073709551615 ] && [[ $log == *"size.service:4:"* ]]; then
        verdict absent
fi
die "unexpected values, read the transcript"
