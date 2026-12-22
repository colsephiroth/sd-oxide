#!/bin/bash
# SPDX-License-Identifier: LGPL-2.1-or-later
# smoke.sh off|on: boots the image once under QEMU/KVM, runs a few commands
# as a systemd.run= service and powers off. The console goes to
# /work/smoke-VARIANT[-TAG].log, the journal next to it.
. "$(dirname "$0")/common.sh"
v=$1; tag=${2:+-$2}
cd $WORK/$v/systemd
cmd='set -x; uname -r; systemctl --version | head -1; systemd-detect-virt; systemctl is-system-running; systemd-escape -p /dev/sda1; systemd-id128 machine-id; systemd-notify --booted; echo SMOKE-rc=$?'
timeout 600 $LOW mkosi --ephemeral=yes --forward-journal=$WORK/smoke-$v$tag.journal --runtime-network=none --runtime-build-sources=no --register=no \
    --kernel-command-line-extra="systemd.run=\"/bin/bash -c '$cmd'\" systemd.run_success_action=poweroff systemd.run_failure_action=poweroff systemd.mask=serial-getty@.service" \
    vm > $WORK/smoke-$v$tag.log 2>&1 < /dev/null
echo "mkosi vm rc=$?" >> $WORK/smoke-$v$tag.log
