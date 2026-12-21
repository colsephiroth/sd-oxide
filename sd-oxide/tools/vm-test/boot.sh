#!/bin/bash
# SPDX-License-Identifier: LGPL-2.1-or-later
cd /work
for v in "$@"; do
    timeout 1500 qemu-system-x86_64 -accel tcg,thread=multi -cpu max -smp 4 -m 6G -nographic -no-reboot \
        -kernel vmlinuz -initrd initrd-$v.img \
        -append "console=ttyS0 rdinit=/init systemd.show_status=1 systemd.log_level=info loglevel=4 panic=-1" \
        > console-$v.log 2>&1 < /dev/null
    echo "$v qemu rc=$?" >> boot.log
done
echo BOOT-DONE >> boot.log
