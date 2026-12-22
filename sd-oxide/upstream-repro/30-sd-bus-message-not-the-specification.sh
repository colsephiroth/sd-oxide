#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# upstream-issues.md #30 to #35: messages that the D-Bus specification
# calls invalid and that sd-bus's parser and reader take.
#
#   30-sd-bus-message-not-the-specification.sh BUILD_DIR
#
# Route: the build's fuzz-bus-message (a build with -Dtests=true has it)
# run on one file per message with SYSTEMD_FUZZ_OUTPUT=1, which makes it
# print the message it parsed, as busctl would. Each message is a method
# call to path /a, member m, little endian, written out here in hex.
set -eu
. "$(dirname "$0")/lib.sh"
repro_init "$@"

fuzz=$(find_bin fuzz-bus-message)
export SYSTEMD_FUZZ_OUTPUT=1

# show NAME HEX: what fuzz-bus-message prints for the message, up to the
# JSON form of the same.
show() {
        local h=$2 i
        for ((i = 0; i < ${#h}; i += 2)); do
                printf "\\x${h:i:2}"
        done > "$scratch/$1.bin"
        echo "\$ fuzz-bus-message $1.bin   # $2"
        out=$("$fuzz" "$scratch/$1.bin" 2>&1 | sed -e '/^{$/,$d' -e 's/ *Timestamp=.*//' -e "s|$scratch/||" | head -12)
        printf '%s\n' "$out"
}

head_=6c010001
path=01016f00020000002f61000000000000
member=03017300010000006d00000000000000
sig_s=08016700017300

say "control: a valid message with the body \"x\", and the same with a wrong byte order mark"
show control "${head_}060000000100000027000000${path}${member}${sig_s}00010000007800"
[[ $out == *'STRING "x"'* ]] || die "the control was not parsed"
show control-bad "7a${head_:2}060000000100000027000000${path}${member}${sig_s}00010000007800"
[[ $out != *'Type='* ]] || die "an invalid message was parsed"

taken=0 refused=0
check() {
        if [[ $out == *$1* ]]; then
                taken=$((taken + 1))
        else
                refused=$((refused + 1))
        fi
}

say "#30: protocol version 2"
show version-2 "6c010002060000000100000027000000${path}${member}${sig_s}00010000007800"
check 'Version=2'

say "#30: the padding between the header fields and the body is 0xff"
show padding "${head_}060000000100000027000000${path}${member}${sig_s}ff010000007800"
check 'STRING "x"'

say "#31: a boolean with the value 2"
show boolean "${head_}04000000010000002700000001016f00020000002f6100000000000003017300010000006d00000000000000080167000162000002000000"
check 'BOOLEAN true'

say "#32: an unknown header field (code 0x20) whose variant holds no value, and one that holds two bytes"
show variant-0 "${head_}06000000010000002f00000001016f00020000002f6100000000000003017300010000006d0000000000000020017600000000000801670001730000010000007800"
check 'STRING "x"'
show variant-2 "${head_}06000000010000003700000001016f00020000002f6100000000000003017300010000006d00000000000000200176000279790001020000000000000801670001730000010000007800"
check 'STRING "x"'

say "#33: a body of 6 bytes and no signature field"
show no-signature "${head_}06000000010000001a00000001016f00020000002f6100000000000003017300010000006d00000000000000010000007800"
check 'MESSAGE ""'

say "#34: the signature {ss}, a dict entry that is not in an array; and the member name 1a"
show dict-entry "${head_}0f000000010000002a00000001016f00020000002f6100000000000003017300010000006d0000000000000008016700047b73737d00000000000000010000006100000001000000620000"
check 'MESSAGE "{ss}"'
show member-digit "${head_}06000000010000002700000001016f00020000002f61000000000000030173000200000031610000000000000801670001730000010000007800"
check 'Member=1a'

say "#35: an array that declares 2 bytes and holds a 32-bit integer"
show overrun "${head_}08000000010000002800000001016f00020000002f6100000000000003017300010000006d0000000000000008016700026175000200000007000000"
check 'UINT32 7'

echo "taken: $taken, refused: $refused"
if [ "$refused" -eq 0 ]; then
        verdict present
elif [ "$taken" -eq 0 ]; then
        verdict absent
fi
die "some are taken and some refused, read the transcript"
