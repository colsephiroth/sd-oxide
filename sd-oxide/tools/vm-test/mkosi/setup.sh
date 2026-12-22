#!/bin/bash
# SPDX-License-Identifier: LGPL-2.1-or-later
# setup.sh [REF]: run in the pod before anything else, again after the pod
# was re-created (its root file system is gone then, /work is not), and
# again to move to a newer commit. Installs what mkosi needs, checks mkosi
# out at the commit v263 asks for, and fetches REF (a branch or a full
# commit ID of $REPO, default sd-oxide). Both variants are built from the
# commit it writes to /work/commit.
set -ex
. "$(dirname "$0")/common.sh"
ref=${1:-sd-oxide}
pacman -Syu --noconfirm --needed git python jq zstd cpio procps-ng util-linux which less > "$WORK/pacman.log" 2>&1
git config --global --replace-all safe.directory '*'
[ -d "$WORK/mkosi-src" ] || git clone -q https://github.com/systemd/mkosi "$WORK/mkosi-src"
git -C "$WORK/mkosi-src" checkout -q $MKOSI_COMMIT
ln -sf "$WORK/mkosi-src/bin/mkosi" /usr/local/bin/mkosi
mkosi --version
mkdir -p "$WORK/off"
[ -d "$WORK/off/systemd" ] || git clone -q --no-checkout "$REPO" "$WORK/off/systemd"
git -C "$WORK/off/systemd" fetch -q "$REPO" "$ref"
git -C "$WORK/off/systemd" rev-parse FETCH_HEAD > "$WORK/commit"
git -C "$WORK/off/systemd" log --oneline -1 FETCH_HEAD
echo SETUP-DONE
