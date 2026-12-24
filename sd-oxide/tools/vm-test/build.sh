#!/bin/bash
# SPDX-License-Identifier: LGPL-2.1-or-later
# Runs in the temporary pod: builds systemd v263 + sd-oxide twice (option on and off).
set -ex
cd /work
pacman -Syu --noconfirm --needed base-devel git meson ninja gperf python-jinja rust qemu-system-x86 cpio linux libcap util-linux acl kmod libxcrypt openssl pam audit libseccomp python-pyelftools >/work/pacman.log 2>&1
[ -d systemd ] || git clone --depth 1 --branch claude/unit-file-syntax-layer https://github.com/colsephiroth/sd-oxide systemd
git -C systemd log --oneline -1
for v in on off; do
    opt=false; [ $v = on ] && opt=true
    meson setup b-$v systemd -Dmode=release -Dtests=false -Dsd-oxide=$opt -Dman=disabled -Dhtml=disabled -Dbootloader=disabled -Dukify=disabled -Dprefix=/usr > setup-$v.log 2>&1
    CARGO_BUILD_JOBS=8 ninja -C b-$v -j8 > ninja-$v.log 2>&1
    DESTDIR=/work/dest-$v meson install -C b-$v --no-rebuild > install-$v.log 2>&1
done
echo BUILD-DONE
