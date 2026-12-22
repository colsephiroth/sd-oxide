#!/bin/bash
# SPDX-License-Identifier: LGPL-2.1-or-later
# Runs once in the pod: mkosi from git at the commit v263 asks for, and a
# clone of the branch for the build without the option.
set -ex
. "$(dirname "$0")/common.sh"
pacman -Syu --noconfirm --needed git python jq zstd cpio procps-ng util-linux which less > $WORK/pacman.log 2>&1
[ -d $WORK/mkosi-src ] || git clone -q https://github.com/systemd/mkosi $WORK/mkosi-src
git -C $WORK/mkosi-src checkout -q $MKOSI_COMMIT
ln -sf $WORK/mkosi-src/bin/mkosi /usr/local/bin/mkosi
mkosi --version
mkdir -p $WORK/off
[ -d $WORK/off/systemd ] || git clone -q --branch "$BRANCH" "$REPO" $WORK/off/systemd
git -C $WORK/off/systemd log --oneline -1
echo SETUP-DONE
