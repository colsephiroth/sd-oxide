#!/bin/bash
# SPDX-License-Identifier: LGPL-2.1-or-later
# Runs in the temporary pod: one initramfs root per build, then boots each in QEMU (TCG).
set -ex
cd /work
if [ ! -d root-base ]; then
    mkdir -p root-base/var/lib/pacman
    pacman -r root-base -Sy --noconfirm base > pacstrap.log 2>&1
    rm -rf root-base/var/cache/pacman/pkg/* root-base/usr/share/{man,doc,locale,i18n,info,gtk-doc} root-base/usr/include root-base/usr/lib/*.a
fi
cp /usr/lib/modules/*/vmlinuz vmlinuz
for v in on off; do
    rm -rf root-$v; cp -a root-base root-$v
    cp -a dest-$v/. root-$v/
    r=root-$v
    ln -sf usr/lib/systemd/systemd $r/init
    : > $r/etc/machine-id
    echo sdo > $r/etc/hostname
    ln -sf /usr/lib/systemd/system/multi-user.target $r/etc/systemd/system/default.target
    install -m755 sdo-test.sh $r/usr/local/bin/sdo-test.sh
    cp -a units/. $r/etc/systemd/system/
    mkdir -p $r/etc/systemd/system/multi-user.target.wants
    ln -sf ../sdo-test.service $r/etc/systemd/system/multi-user.target.wants/sdo-test.service
    (cd $r && find . -print0 | cpio --null -o -H newc --quiet | zstd -T8 -3 -q) > initrd-$v.img
    ls -la initrd-$v.img
done
echo IMAGE-DONE
