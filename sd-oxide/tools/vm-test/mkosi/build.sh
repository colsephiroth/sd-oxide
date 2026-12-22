#!/bin/bash
# SPDX-License-Identifier: LGPL-2.1-or-later
# build.sh off|on: builds the integration test image of one variant from
# /work/commit, the way test/integration-tests/README.md says (genkey,
# tools tree, meson setup, `meson compile mkosi`). Build "off" first: "on"
# starts from a copy of the finished "off" tree with its mkosi caches, so
# both images have the same distribution packages and differ in systemd's
# own packages only.
set -ex
. "$(dirname "$0")/common.sh"
need_variant "${1:-}" "off|on"
v=$1
src=$WORK/$v/systemd
commit=$(cat "$WORK/commit")
mkdir -p "$WORK/$v"
: > "$WORK/$v/built"    # names the commit once the build has finished
if [ "$v" = on ] && [ ! -d "$src" ]; then
    [ -s "$WORK/off/built" ] || { echo "build off first" >&2; exit 1; }
    cp -a "$WORK/off/systemd" "$src"
    # The keys, the tools tree, the package cache and the cached base images
    # stay; systemd's packages and the image are built again.
    # meson's build directory cannot be moved, so it is set up again.
    find "${src:?}/build" -mindepth 1 -maxdepth 1 ! -name mkosi.cache -exec rm -rf {} +
fi
cd "$src"
git fetch -q "$REPO" "$commit"
git checkout -q --detach "$commit"
opt=
[ "$v" = on ] && opt=' -Dsd-oxide=true'
cat > mkosi/mkosi.local.conf <<CONF
[Distribution]
Distribution=arch

[Output]
Format=disk

[Build]
ToolsTreeDistribution=arch
WorkspaceDirectory=$WORK/tmp
PackageCacheDirectory=$WORK/pkgcache
# cargo fetches the crates of sd-oxide/Cargo.lock (vstd and what it needs)
# while the package is built. The same in both variants.
WithNetwork=yes
Environment=
        CFLAGS="-O2 -D_FORTIFY_SOURCE=3"
        MESON_OPTIONS="-Drust=disabled$opt"
        CARGO_HOME=$WORK/cargo-home

[Runtime]
RAM=${VM_RAM:-3G}
CPUs=${VM_CPUS:-2}
CONF
[ -f mkosi/mkosi.key ] || mkosi genkey
$LOW mkosi -f box -- true
[ -d build/meson-private ] || $LOW mkosi box -- meson setup --buildtype=debugoptimized -Dbpf-framework=disabled build
$LOW mkosi box -- meson compile -C build mkosi
ls -la build/mkosi.output

# Is it the variant it claims to be? The Rust objects carry the paths of
# their sources; a build without the option has none.
pkg=$(ls -t build/mkosi.output/systemd-libs-*.pkg.tar | head -n 1)
n=$(tar -xOf "$pkg" --wildcards 'usr/lib/libsystemd.so.0.*' | grep -ac 'sd-oxide' || true)
if { [ "$v" = on ] && [ "$n" -eq 0 ]; } || { [ "$v" = off ] && [ "$n" -ne 0 ]; }; then
    echo "$pkg is not the $v variant" >&2
    exit 1
fi
echo "$commit" > "$WORK/$v/built"
echo "BUILD-$v-DONE"
