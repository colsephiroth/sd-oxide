# SPDX-License-Identifier: LGPL-2.1-or-later
# shellcheck shell=bash
#
# Shared by the reproducers in this directory; sourced, not run.
#
# Exit codes of every reproducer: 0 the bug is present, 1 it is absent,
# 2 the script could not run. The last line printed is
# "RESULT: present|absent|error". Anything that goes wrong before a verdict
# (a missing binary, a failed compile, a command the script did not expect to
# fail) ends in "error", never in "absent".

repro_result=
repro_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)

repro_exit() {
        local rc=$?
        trap - EXIT
        if [ -n "${harness_pid:-}" ]; then
                exec 9>&- || :
                wait "$harness_pid" 2>/dev/null || :
        fi
        [ -z "${scratch:-}" ] || rm -rf "$scratch"
        case $repro_result in
        present) echo "RESULT: present"; exit 0 ;;
        absent)  echo "RESULT: absent"; exit 1 ;;
        *)       echo "RESULT: error (exit status $rc before a verdict)"; exit 2 ;;
        esac
}

# die MESSAGE: the script cannot give a verdict.
die() {
        echo "ERROR: $*"
        repro_result=error
        exit 2
}

# verdict present|absent: set the result and leave.
verdict() {
        repro_result=$1
        exit 0
}

# find_bin NAME: print the path of a program of the build under test. Looks
# in a meson build directory first, then in an install prefix (DESTDIR or /usr).
find_bin() {
        local d
        for d in "$build" "$build/bin" "$build/usr/bin" "$build/lib/systemd" "$build/usr/lib/systemd"; do
                if [ -x "$d/$1" ] && [ ! -d "$d/$1" ]; then
                        echo "$d/$1"
                        return 0
                fi
        done
        die "$1 not found below $build"
}

# repro_init "$@": check the argument, make the scratch directory, and set a
# clean environment in which nothing points at the host's systemd.
#   $build    the build directory or prefix under test
#   $scratch  an empty temporary directory, removed on exit; also the cwd
#   $units    $scratch/units, the only directory on the unit path
repro_init() {
        [ $# -eq 1 ] || { echo "usage: $0 BUILD_DIR_OR_PREFIX"; echo "RESULT: error"; exit 2; }
        trap repro_exit EXIT
        build=$(cd "$1" 2>/dev/null && pwd) || die "no such directory: $1"
        scratch=$(mktemp -d "${TMPDIR:-/tmp}/sd-repro.XXXXXX")
        units=$scratch/units
        mkdir -p "$units" "$scratch/run" "$scratch/home"

        # Drop everything that could lead a tool to the host's manager or
        # configuration, then name the scratch directories.
        local v
        for v in $(compgen -e); do
                case $v in
                PATH|TMPDIR|SHELL|PWD|SHLVL|_|TERM) ;;
                *) unset "$v" 2>/dev/null || : ;;
                esac
        done
        export LC_ALL=C.UTF-8
        export HOME=$scratch/home
        export XDG_RUNTIME_DIR=$scratch/run
        export XDG_CONFIG_HOME=$scratch/home/.config
        export XDG_DATA_HOME=$scratch/home/.local/share
        export XDG_STATE_HOME=$scratch/home/.local/state
        export XDG_CACHE_HOME=$scratch/home/.cache
        export XDG_CONFIG_DIRS=$scratch/xdg XDG_DATA_DIRS=$scratch/xdg
        export SYSTEMD_UNIT_PATH=$units
        export SYSTEMD_PAGER=cat SYSTEMD_COLORS=0 SYSTEMD_LOG_COLOR=0
        export SYSTEMD_LOG_TARGET=console
        cd "$scratch"

        # The targets a user manager in test mode and `systemd-analyze
        # verify` look for, empty, so that their absence is not in the output.
        for v in basic.target shutdown.target default.target; do
                printf '[Unit]\nDescription=%s\n' "$v" > "$units/$v"
        done

        echo "# $(basename "$0")"
        echo "# build under test: $build"
        for v in systemd-analyze systemctl systemd-escape systemd; do
                for d in "$build" "$build/bin" "$build/usr/bin" "$build/lib/systemd" "$build/usr/lib/systemd"; do
                        if [ -x "$d/$v" ] && [ ! -d "$d/$v" ]; then
                                echo "# $v --version: $("$d/$v" --version 2>&1 | head -n1)"
                                break 2
                        fi
                done
        done
        echo "# scratch directory: $scratch (printed as \$S below)"
}

# say TEXT...: a line of commentary.
say() { echo "# $*"; }

# show FILE...: print files of the scratch tree, control characters made
# visible (cat -v).
show() {
        local f
        for f; do
                echo "--- ${f#"$scratch"/} (cat -v)"
                cat -v "$f"
                echo "---"
        done
}

# run COMMAND...: print the command and its output (stdout and stderr), and
# its exit status; the status is also left in $status and the output in $out.
# Never fails. The scratch path is replaced by $S in what is printed.
run() {
        local q
        q=$(printf ' %q' "$@")
        echo "\$${q//"$scratch"/\$S}" | sed "s|$build|\$BUILD|g"
        status=0
        out=$("$@" 2>&1) || status=$?
        [ -z "$out" ] || printf '%s\n' "$out" | sed "s|$scratch|\$S|g; s|$build|\$BUILD|g"
        echo "[exit status $status]"
}

# unit_dump UNIT: the section of `systemd --user --test` about one unit, in
# $out. Test mode loads default.target and what it pulls in, starts nothing,
# and dumps the manager's state; default.target must want the unit. The
# manager runs once per script; what it logged while loading is printed then
# and kept in $log.
dump_raw=
unit_dump() {
        local systemd
        if [ -z "$dump_raw" ]; then
                systemd=$(find_bin systemd)
                echo "\$ \$BUILD/${systemd#"$build"/} --user --test   # log, then the dump cut down to the sections and lines shown"
                status=0
                dump_raw=$("$systemd" --user --test 2>&1) || status=$?
                log=$(printf '%s\n' "$dump_raw" | sed -n '/^-> By units:/q;p' | sed "s|$scratch|\$S|g")
                [ -z "$log" ] || printf '%s\n' "$log"
                echo "[exit status $status]"
                [[ $dump_raw == *"-> By units:"* ]] || die "systemd --user --test printed no dump"
        fi
        out=$(printf '%s\n' "$dump_raw" | awk -v u="$1" '
                /^\t→ Unit / { p = ($3 == u ":") }
                /^-> By jobs:/ { p = 0 }
                p')
        [ -n "$out" ] || die "no section for $1 in the dump"
}

# dump_lines UNIT REGEX: print the header of the unit's section and its
# lines that match.
dump_lines() {
        unit_dump "$1"
        printf '%s\n' "$out" | grep -E "→ Unit|$2"
}

# build_harness: compile harness/user-manager.c against the libraries of the
# build directory under test, with the compiler flags meson uses for
# src/analyze/analyze-verify.c (which links the same two libraries). Needs a
# meson build directory; an install prefix has no private headers. Sets
# $harness.
build_harness() {
        local core shared dir cflags flags
        [ -f "$build/compile_commands.json" ] ||
                die "this reproducer compiles a small C harness and needs a meson build directory"
        core=$(cd "$build" && ls src/core/libsystemd-core-*.so 2>/dev/null | head -n1) || :
        shared=$(cd "$build" && ls src/shared/libsystemd-shared-*.so 2>/dev/null | head -n1) || :
        [ -n "$core" ] && [ -n "$shared" ] ||
                die "libsystemd-core/libsystemd-shared not built in $build (ninja -C $build systemd systemctl)"
        flags=$(python3 - "$build" <<'PY'
import json, shlex, sys
build = sys.argv[1]
for e in json.load(open(build + "/compile_commands.json")):
    if e["file"].endswith("src/analyze/analyze-verify.c"):
        args = e.get("arguments") or shlex.split(e["command"])
        keep, skip = [], False
        for a in args[1:]:
            if skip:
                skip = False
                continue
            if a in ("-o", "-MF", "-MQ", "-MT"):
                skip = True
                continue
            if a in ("-c", "-MD") or a.endswith("analyze-verify.c"):
                continue
            keep.append(a)
        print(e["directory"])
        print(shlex.join(keep))
        break
else:
    sys.exit("analyze-verify.c not found in compile_commands.json")
PY
        ) || die "could not read the compiler flags from compile_commands.json"
        dir=$(printf '%s\n' "$flags" | sed -n 1p)
        cflags=$(printf '%s\n' "$flags" | sed -n 2p)
        harness=$scratch/user-manager
        say "building harness/user-manager.c against $core and $shared"
        # shellcheck disable=SC2086
        (cd "$dir" && eval "${CC:-cc}" $cflags -w -c "$repro_dir/harness/user-manager.c" -o "$harness.o") ||
                die "the harness does not compile against this build"
        "${CC:-cc}" "$harness.o" "-Wl,-rpath,$build/src/core:$build/src/shared" \
                "$build/$core" "$build/$shared" -o "$harness" ||
                die "the harness does not link against this build"
}

# start_harness UNIT...: run the harness in the background with the units
# loaded; it serves until the script ends.
start_harness() {
        local fifo=$scratch/harness.stdin ready
        mkfifo "$fifo"
        mkdir -p "$XDG_RUNTIME_DIR/systemd"
        echo "\$ harness/user-manager $*   # a manager in test mode, serving \$XDG_RUNTIME_DIR/systemd/private"
        "$harness" "$@" < "$fifo" > "$scratch/harness.out" 2> "$scratch/harness.err" &
        harness_pid=$!
        exec 9> "$fifo"
        for _ in $(seq 100); do
                ready=$(cat "$scratch/harness.out")
                [ "$ready" != ready ] || break
                kill -0 "$harness_pid" 2>/dev/null || break
                sleep 0.1
        done
        sed "s|$scratch|\$S|g" "$scratch/harness.err"
        [ "$ready" = ready ] || die "the harness did not start"
}
