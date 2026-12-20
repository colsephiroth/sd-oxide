#!/bin/bash
# SPDX-License-Identifier: LGPL-2.1-or-later
# Runs inside the VM as sdo-test.service: exercises unit names, specifiers,
# word splitting and drop-ins on the booted systemd, prints "SDO:" lines to
# the console, powers off.
exec > /dev/console 2>&1
out() { echo "SDO: $*"; }
run() { out "\$ $*"; "$@" 2>&1 | sed 's/^/SDO:   /'; out "rc=${PIPESTATUS[0]}"; }
out BEGIN
run systemctl is-system-running
long=/$(printf 'a%.0s' $(seq 1 300))
for s in 'foo/bar-baz' '/dev/sda1' 'Hallöchen, Meister' '.hidden' 'a@b.service' '' '/' '/foo//bar/./baz/' '/foo/../bar' "$long"; do
    run systemd-escape -- "$s"
    run systemd-escape -p -- "$s"
    run systemd-escape -p --suffix=mount -- "$s"
    run systemd-escape --template=sdo-spec@.service -- "$s"
    run systemd-escape -m -- "$s"
done
for s in 'foo-bar\x2dbaz' 'dev-sda1' '\x2ehidden' 'foo\x00bar' 'foo\x4' '-'; do
    run systemd-escape -u -- "$s"
    run systemd-escape -pu -- "$s"
done
run systemd-escape -u --instance 'sdo-spec@a\x20b-c.service'
run systemd-escape -u --instance 'plain.service'
mkdir -p /run/sdo
for i in 'foo-bar\x2dbaz' 'x' 'a\x20b-c' 'Hall\xc3\xb6chen'; do
    run systemctl start "sdo-spec@$i.service"
    run systemctl show -p Id,Names,Description,Documentation,Environment,DropInPaths,Wants,After,ActiveState,Result "sdo-spec@$i.service"
done
run cat /run/sdo/spec.log
for u in sdo-drop.service sdo-drop-x-y.service sdo-words.service; do
    run systemctl start $u
    run systemctl show -p Id,Description,Environment,DropInPaths,Requires,Wants,After,Before,ActiveState,Result,LoadState $u
done
run cat /run/sdo/words.log
run systemctl cat sdo-drop-x-y.service
for n in foo /dev/ttyS0 /tmp /sys/devices/platform/serial8250 'a b' 'foo@bar' 'foo@bar.service' 'sdo-spec@.service' 'x.waldo' 'bad/../name.service' "$long"; do
    run systemctl show -p Id,LoadState -- "$n"
done
run systemd-run --quiet --wait --collect --slice=sdo-a-b-c.slice --unit=sdo-run.service /usr/bin/true
for s in sdo.slice sdo-a.slice sdo-a-b.slice sdo-a-b-c.slice; do run systemctl show -p Id,Slice,LoadState,ActiveState $s; done
run systemd-run --quiet --wait --collect --slice=bad--slice.slice /usr/bin/true
run systemd-run --quiet --wait --collect -p 'Environment="A=b c" D=e\ f' /usr/bin/printenv A D
run systemctl enable sdo-inst@.service
run systemctl enable sdo-inst@other.service
run bash -c 'cd /etc/systemd/system && find . -name "sdo-*" -o -name "*.wants" | sort | while read f; do echo "$f -> $(readlink "$f")"; done; ls multi-user.target.wants | grep sdo'
run systemctl disable sdo-inst@other.service
run systemd-analyze verify /etc/systemd/system/sdo-words.service /etc/systemd/system/sdo-bad.service
run systemd-analyze unit-paths
run bash -c 'systemctl list-unit-files --no-legend --no-pager | sort'
run bash -c 'systemctl list-units --all --no-legend --plain --no-pager | awk "{print \$1, \$2}" | grep -v "^sdo-test\|\.scope\|^session\|^user" | sort'
run bash -c 'systemctl list-dependencies --plain --no-pager multi-user.target | sort'
run bash -c 'systemctl --failed --no-legend --plain --no-pager | awk "{print \$1, \$2, \$3, \$4}"'
run systemctl --version
out END
systemctl poweroff --no-block
