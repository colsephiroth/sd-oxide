#!/bin/bash
# SPDX-License-Identifier: LGPL-2.1-or-later
# smoke.sh TAG [COUNT]: boots each image COUNT times (default 1) under
# QEMU/KVM, off and on in turn. The guest runs a few commands as a
# systemd.run= service and powers off. A line per boot goes to
# /work/results/TAG/smoke.tsv: variant, number, pass or FAIL, uptime in
# seconds when the commands had run, and the jobs the boot had to wait for.
# The consoles are next to it in smoke/. JOURNAL=1 keeps the guest's
# journal too (150 MB each). VARIANTS="off" or "on" boots one image only.
. "$(dirname "$0")/common.sh"
[ $# -ge 1 ] || { sed -n '3,10s/^# \{0,1\}//p' "$0" >&2; exit 2; }
tag=$1; count=${2:-1}
out=$WORK/results/$tag
mkdir -p "$out/smoke"
cmd='set -x; uname -r; systemctl --version | head -1; systemd-detect-virt; systemctl is-system-running; systemd-escape -p /dev/sda1; systemd-id128 machine-id; systemd-notify --booted; echo SMOKE-rc=$?'
failed=0
for i in $(seq "$count"); do
    for v in ${VARIANTS:-off on}; do
        cd "$WORK/$v/systemd" || exit 1
        use_runtime_dir "$v"
        log=$out/smoke/$v-$i.log
        journal=()
        [ -n "${JOURNAL:-}" ] && journal=(--forward-journal="$out/smoke/$v-$i.journal")
        timeout 600 $LOW mkosi --ephemeral=yes "${journal[@]}" --runtime-network=none --runtime-build-sources=no --register=no \
            --kernel-command-line-extra="systemd.run=\"/bin/bash -c '$cmd'\" systemd.run_success_action=poweroff systemd.run_failure_action=poweroff systemd.mask=serial-getty@.service" \
            vm > "$log" 2>&1 < /dev/null
        rc=$?
        echo "mkosi vm rc=$rc" >> "$log"
        done_at=$(sed -nE 's/^.*\[ *([0-9]+)\.[0-9]+\].*bash\[[0-9]+\]: SMOKE-rc=0.*$/\1/p' "$log" | head -n 1)
        result=pass
        if [ $rc -ne 0 ] || [ -z "$done_at" ]; then result=FAIL; failed=1; fi
        waited=$(grep -aoE 'Job [^ ]+/(start|stop) running' "$log" | cut -d' ' -f2 | sort -u | paste -sd,)
        printf '%s\t%s\t%s\t%s\t%s\n' "$v" "$i" "$result" "${done_at:--}" "${waited:--}" | tee -a "$out/smoke.tsv"
    done
done
exit $failed
