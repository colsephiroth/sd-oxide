# SPDX-License-Identifier: LGPL-2.1-or-later
# The development environment of sd-oxide: everything tools/gate.sh needs,
# at fixed versions. Build it from the repository root:
#
#   docker build -t sd-oxide-dev sd-oxide/tools/dev        (or: podman build)
#
# and see CONTRIBUTING.md ("The development container") for running the
# gate in it. The image holds tools only: no source, no secrets, no tokens.
#
# What is pinned, and how:
# - the base image, by digest;
# - every Arch package, by taking them from the Arch Linux Archive as it
#   was on ARCH_SNAPSHOT instead of from the rolling mirrors (this is also
#   where the Rust that cargo, clippy and the tests use comes from, and
#   meson, mkosi and QEMU);
# - Verus (with the Z3 it bundles), rustup-init and the TLA+ tools, by
#   version and SHA-256;
# - the toolchain Verus asks for and the nightly Miri runs on, by version
#   and date (rustup checks their hashes against the channel manifest).
# To move a pin, change the ARG and the checksum next to it together.
#
# linux/amd64 only: Verus is taken as its x86-linux release.

# archlinux:base-20261213.0.638843
FROM docker.io/library/archlinux@sha256:41533ff3bb032b592d715e3b9cb77853bb2135778af096eb618cec6e80eac08c

# The day of the Arch Linux Archive all packages come from (YYYY/MM/DD).
# rust is 1:1.100.1-2 there, systemd (not used as an oracle) 262.2.
ARG ARCH_SNAPSHOT=2026/12/19

# -Syyuu: bring the base image to the snapshot too, downgrading where the
# image is newer.
# base-devel git meson ninja gperf python-jinja python-pyelftools: what
#   meson setup of the systemd tree needs at the least.
# acl ... zstd: libraries systemd's build finds and builds features (and
#   their tests) for.
# rust: cargo, clippy and rustc for `cargo clippy` and `cargo test`.
# mkosi, qemu-base and the tools after them: the VM tests.
# shellcheck: for the shell scripts under tools/.
# jre-openjdk-headless: the Java that TLC runs on (tools/check-models.py).
RUN printf 'Server = https://archive.archlinux.org/repos/%s/$repo/os/$arch\n' "$ARCH_SNAPSHOT" \
      > /etc/pacman.d/mirrorlist \
 && pacman -Syyuu --noconfirm --needed \
      base-devel ca-certificates curl git unzip jq rsync less \
      python meson ninja gperf python-jinja python-pyelftools \
      acl audit cryptsetup kmod libcap libelf libgcrypt libseccomp \
      libxcrypt lz4 openssl pam pcre2 util-linux xz zstd \
      libffi \
      rust \
      mkosi qemu-base edk2-ovmf virtiofsd swtpm dosfstools mtools \
      e2fsprogs erofs-utils squashfs-tools cpio python-pefile systemd-ukify \
      shellcheck \
      jre-openjdk-headless \
 && rm -rf /var/cache/pacman/pkg/* /var/lib/pacman/sync/*

# The user everything runs as. Build with --build-arg UID=$(id -u) when a
# checkout is bind-mounted with docker and your uid is not 1000 (podman's
# --userns=keep-id needs the same).
ARG UID=1000
RUN useradd -u "$UID" -U -m -d /home/dev -s /bin/bash dev \
 && install -d -o dev -g dev /opt/verus /opt/rust /opt/tla /src

# Verus, the release the `vstd` pin of the crates matches (tools/verus.sh),
# with its Z3.
ARG VERUS_VERSION=0.2026.12.20.7c69201
ARG VERUS_SHA256=eadaef1792343e7bb8c220d63411d228d898085f5a66bca79e15754cf443b365
# rustup, only to install the two toolchains below. It stays off PATH: the
# system's cargo is Arch's.
ARG RUSTUP_VERSION=1.29.4
ARG RUSTUP_SHA256=dd881cd289f588cae10e098b675fe77e2dc66cba7246a2ef2381f33a0f363c13
# The toolchain this Verus release runs on.
ARG VERUS_RUST=1.100.1
# The nightly for tools/miri.sh.
ARG MIRI_NIGHTLY=nightly-2026-12-20
# The TLA+ tools, for TLC (tools/check-models.py). 1.7.4 has TLC 2.19.
ARG TLA_VERSION=1.7.4
ARG TLA_SHA256=936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88

USER dev
ENV RUSTUP_HOME=/opt/rust/rustup
RUN set -eu; cd /tmp \
 && curl -fsSLo verus.zip \
      "https://github.com/verus-lang/verus/releases/download/release/${VERUS_VERSION}/verus-${VERUS_VERSION}-x86-linux.zip" \
 && echo "${VERUS_SHA256}  verus.zip" | sha256sum -c - \
 && unzip -q verus.zip -d /opt/verus \
 && curl -fsSLo rustup-init \
      "https://static.rust-lang.org/rustup/archive/${RUSTUP_VERSION}/x86_64-unknown-linux-gnu/rustup-init" \
 && echo "${RUSTUP_SHA256}  rustup-init" | sha256sum -c - \
 && chmod +x rustup-init \
 && CARGO_HOME=/opt/rust/cargo ./rustup-init -y --no-modify-path --profile minimal --default-toolchain none \
 && CARGO_HOME=/opt/rust/cargo /opt/rust/cargo/bin/rustup toolchain install "${VERUS_RUST}" --profile minimal \
 && CARGO_HOME=/opt/rust/cargo /opt/rust/cargo/bin/rustup toolchain install "${MIRI_NIGHTLY}" --profile minimal \
      --component miri --component rust-src \
 && curl -fsSLo /opt/tla/tla2tools.jar \
      "https://github.com/tlaplus/tlaplus/releases/download/v${TLA_VERSION}/tla2tools.jar" \
 && echo "${TLA_SHA256}  /opt/tla/tla2tools.jar" | sha256sum -c - \
 && rm -f verus.zip rustup-init \
 && rm -rf /opt/rust/rustup/downloads /opt/rust/rustup/tmp

# `verus` on PATH: Verus finds its toolchain through rustup, which only it
# gets to see.
USER root
RUN printf '%s\n' '#!/bin/sh' \
      'RUSTUP_HOME=/opt/rust/rustup CARGO_HOME=/opt/rust/cargo PATH=/opt/rust/cargo/bin:$PATH \' \
      '    exec /opt/verus/verus-x86-linux/verus "$@"' > /usr/local/bin/verus \
 && chmod 755 /usr/local/bin/verus
USER dev

# C.UTF-8 is built into glibc. MIRI_TOOLCHAIN is what tools/miri.sh reads;
# RUSTUP_HOME stays set for it, and it puts its CARGO_HOME under $HOME.
ENV HOME=/home/dev \
    LANG=C.UTF-8 \
    VERUS=/usr/local/bin/verus \
    TLA2TOOLS=/opt/tla/tla2tools.jar \
    MIRI_TOOLCHAIN=/opt/rust/rustup/toolchains/${MIRI_NIGHTLY}-x86_64-unknown-linux-gnu/bin
WORKDIR /src

# Fail the build, not the first gate run, when a tool is missing: every
# entry point as the user that will run it. `cargo miri setup` builds
# Miri's standard library, to show that it can; the result is not kept.
# Miri builds it again in the first run of a container (half a minute):
# when it finds the copy of an image layer out of date, as it does in an
# image that went through `docker save` and `docker load`, it cannot
# replace it there.
RUN cargo --version && rustc --version && cargo clippy --version && cc --version \
 && meson --version && ninja --version && gperf --version && python -c 'import jinja2, elftools' \
 && verus --version \
 && PATH=$MIRI_TOOLCHAIN:$PATH cargo miri --version \
 && PATH=$MIRI_TOOLCHAIN:$PATH CARGO_HOME=$HOME/.local/share/miri/cargo cargo miri setup \
 && rm -rf "$HOME/.cache/miri" \
 && mkosi --version && qemu-system-x86_64 --version && shellcheck --version \
 && java -version && java -cp "$TLA2TOOLS" tlc2.TLC -h | grep -q 'TLC .* Version 2\.19'

CMD ["/bin/bash"]
