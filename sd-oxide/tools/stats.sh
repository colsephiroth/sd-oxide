#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# Run the differential tests, then the lexer and the unit name comparison over
# each corpus, and append one JSON line per measurement to
# stats/history.jsonl, so results can be compared from one iteration to the
# next.
#
#   tools/stats.sh            run and append
#   tools/stats.sh --show     print the history as a table
#
# Environment:
#   SD_ORACLE_ESCAPE  systemd-escape to compare against (default: from $PATH)
#   SD_ORACLE_CASES   cases per escape mode (default 5000)
#   SD_ORACLE_EXTRACT extract_first_word() oracle from
#                     tools/oracle/build-extract-word-oracle.sh; the word
#                     splitting row is skipped if unset
#   SD_ORACLE_TIME    time span, timestamp and local time oracle from
#                     tools/oracle/build-time-oracle.sh; built from
#                     SD_ORACLE_LIBSYSTEMD if unset, and its rows are
#                     skipped without either
#   SD_CORPUS         unit file corpus (the directory holding
#                     provenance.jsonl and blobs/); default: corpus/
#   SD_STATS_LOG      file to append the full output of every test run to
#   SD_ORACLE_ANALYZE, SD_ORACLE_SYSTEMCTL
#                     systemd-analyze and systemctl for the unit file
#                     resolution row, skipped if the first is unset
#   SD_ORACLE_UNIT    manager oracle from tools/oracle/build-unit-oracle.sh;
#                     the specifier rows are skipped if unset
#                     (the settings rows need it, SD_ORACLE_ANALYZE and
#                     SD_ORACLE_SYSTEMCTL)
#   VERUS             the verus binary; without it the "verified" row says
#                     that the proofs were not checked
#   SD_ORACLE_LIBSYSTEMD
#                     directory with v263's libsystemd.so.0, built without
#                     -Dsd-oxide=true; the rows of the Rust library
#                     (differential, ABI, programs) are skipped if unset
#   SD_SWAP_BUILD_ON, SD_SWAP_BUILD_OFF
#                     build directories of this tree configured with and
#                     without -Dsd-oxide=true, in which `meson test` has run
#                     (the swap-tests row is skipped unless both are set)
#   SD_REF            checkout of upstream systemd, for its unit corpora
#                     (default: the repository root, which is upstream at v263)
set -u
cd "$(dirname "$0")/.." || exit 1
history=stats/history.jsonl

if [ "${1:-}" = "--show" ]; then
    # Flatten each record to "key=value" columns; needs nothing but sed.
    sed -e 's/^{//' -e 's/}$//' -e 's/"\([a-z_]*\)":/\1=/g' -e 's/,\([a-z_]*=\)/  \1/g' "$history"
    exit 0
fi

export SD_ORACLE_ESCAPE="${SD_ORACLE_ESCAPE:-systemd-escape}"
export SD_ORACLE_CASES="${SD_ORACLE_CASES:-5000}"
ref="${SD_REF:-..}"
corpus="${SD_CORPUS:-corpus}"
# The differential tests find the same default themselves; the rows below
# need the name.
if [ -z "${SD_CORPUS:-}" ] && [ -f corpus/provenance.jsonl ]; then
    SD_CORPUS=$PWD/corpus
    export SD_CORPUS
fi
log="${SD_STATS_LOG:-/dev/null}"

commit=$(git rev-parse --short=12 HEAD 2>/dev/null || echo unknown)
[ -n "$(git status --porcelain 2>/dev/null)" ] && commit="$commit-dirty"
now=$(date -u +%Y-%m-%dT%H:%M:%SZ)
host_os=$(. /etc/os-release 2>/dev/null; echo "${ID:-unknown}-${VERSION_ID:-rolling}")

record() { # kind corpus oracle rest-of-json
    printf '{"time":"%s","commit":"%s","kind":"%s","corpus":"%s","oracle":"%s",%s}\n' \
        "$now" "$commit" "$1" "$2" "$3" "$4" | tee -a "$history"
}

cargo build --release --quiet || exit 1

# 1. Unit name escaping against systemd-escape.
out=$(cargo test --release --quiet --test escape_differential -- --nocapture 2>&1)
printf '%s\n' "$out" >>"$log"
oracle=$(printf '%s\n' "$out" | sed -n 's/^oracle: .*: \(systemd [0-9][^ ]*\).*/\1/p' | head -1)
counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
if [ -n "$counts" ]; then
    record escape-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown}" "$counts"
else
    echo "escape differential test produced no result:" >&2
    printf '%s\n' "$out" | tail -5 >&2
fi

# 2. Unit name parsing against systemd-escape, on generated names.
out=$(cargo test --release --quiet --test name_differential matches_systemd_escape_on_generated_names -- --nocapture 2>&1)
printf '%s\n' "$out" >>"$log"
counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
accepted=$(printf '%s\n' "$out" | sed -n 's/^upstream accepted \([0-9]*\) of .*/"accepted":\1/p' | head -1)
if [ -n "$counts" ]; then
    record name-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown}" "$counts${accepted:+,$accepted}"
else
    echo "name differential test produced no result:" >&2
    printf '%s\n' "$out" | tail -5 >&2
fi

# 3. Word splitting against upstream's extract_first_word(), through the
#    oracle built by tools/oracle/build-extract-word-oracle.sh.
if [ -n "${SD_ORACLE_EXTRACT:-}" ]; then
    out=$(cargo test --release --quiet --test words_differential -- --nocapture 2>&1)
    printf '%s\n' "$out" >>"$log"
    counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
    given=$(printf '%s\n' "$out" | sed -n 's/^upstream gave \([0-9]*\) words and \([0-9]*\) errors$/"words":\1,"errors":\2/p' | head -1)
    if [ -n "$counts" ]; then
        record words-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown} libbasic" "$counts${given:+,$given}"
    else
        echo "words differential test produced no result:" >&2
        printf '%s\n' "$out" | tail -5 >&2
    fi
fi

# 3b. Unit file resolution against systemd-analyze and systemctl.
if [ -n "${SD_ORACLE_ANALYZE:-}" ]; then
    out=$(cargo test --release --quiet --test resolve_differential -- --nocapture 2>&1)
    printf '%s\n' "$out" >>"$log"
    counts=$(printf '%s\n' "$out" | awk '/^compared [0-9]* cases, [0-9]* differences$/ { c += $2; d += $4; n++ } END { if (n) printf "\"cases\":%d,\"differences\":%d", c, d }')
    if [ -n "$counts" ]; then
        record resolve-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown} analyze${SD_ORACLE_SYSTEMCTL:+ systemctl}" "$counts"
    else
        echo "resolve differential test produced no result:" >&2
        printf '%s\n' "$out" | tail -5 >&2
    fi
fi

# 3b2. Calendar expressions against systemd-analyze calendar, under
#      several values of TZ: error, normalized form and the next five
#      elapses.
if [ -n "${SD_ORACLE_ANALYZE:-}" ]; then
    out=$(cargo test --release --quiet --test calendar_differential -- --nocapture 2>&1)
    printf '%s\n' "$out" >>"$log"
    counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
    given=$(printf '%s\n' "$out" | sed -n 's/^[0-9]* expressions: \([0-9]*\) rejected, \([0-9]*\) with elapses, \([0-9]*\) that never elapse, \([0-9]*\) in a state of the time zone code.*/"rejected":\1,"elapsing":\2,"never":\3,"unsupported":\4/p' | head -1)
    if [ -n "$counts" ]; then
        record calendar-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown} analyze" "$counts${given:+,$given}"
    else
        echo "calendar differential test produced no result:" >&2
        printf '%s\n' "$out" | tail -5 >&2
    fi
fi

# 3b3. Time spans and timestamps against upstream's functions, under
#      several values of TZ.
if [ -n "${SD_ORACLE_TIME:-}${SD_ORACLE_LIBSYSTEMD:-}" ]; then
    out=$(cargo test --release --quiet --test time_differential -- --nocapture 2>&1)
    printf '%s\n' "$out" >>"$log"
    counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
    given=$(printf '%s\n' "$out" | sed -n 's/^\([0-9]*\) time spans printed, \([0-9]*\) parsed, \([0-9]*\) timestamps printed, \([0-9]*\) relative, \([0-9]*\) parsed: \([0-9]*\) accepted, [0-9]* that depend on the clock; \([0-9]*\) cases in a state of the time zone code.*/"timestamps_parsed":\5,"accepted":\6,"unsupported":\7/p' | head -1)
    if [ -n "$counts" ]; then
        record time-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown} libbasic" "$counts${given:+,$given}"
    else
        echo "time differential test produced no result:" >&2
        printf '%s\n' "$out" | tail -5 >&2
    fi
fi

# 3b4. Local time against glibc: localtime_r(), gmtime_r(), mktime() and
#      timegm() in sequences of calls, one oracle process per sequence.
if [ -n "${SD_ORACLE_TIME:-}${SD_ORACLE_LIBSYSTEMD:-}" ]; then
    out=$(cargo test --release --quiet --test tz_differential -- --nocapture 2>&1)
    printf '%s\n' "$out" >>"$log"
    counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
    given=$(printf '%s\n' "$out" | sed -n 's/^local time: \([0-9]*\) sessions, \([0-9]*\) of them cut short.*/"sessions":\1,"cut_short":\2/p' | head -1)
    if [ -n "$counts" ]; then
        record tz-diff "generated seed=${SD_ORACLE_SEED:-default}" "glibc $(getconf GNU_LIBC_VERSION 2>/dev/null | cut -d' ' -f2)" "$counts${given:+,$given}"
    else
        echo "local time differential test produced no result:" >&2
        printf '%s\n' "$out" | tail -5 >&2
    fi
fi

# 3c. Specifier expansion against a v263 manager in test mode, on generated
#     strings and on every value with a % in the collected distro corpus.
if [ -n "${SD_ORACLE_UNIT:-}" ]; then
    for t in generated_strings corpus_values; do
        out=$(cargo test --release --quiet --test specifier_differential "matches_upstream_on_$t" -- --nocapture 2>&1)
        counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
        given=$(printf '%s\n' "$out" | sed -n 's/^upstream expanded \([0-9]*\) strings and refused \([0-9]*\)$/"expanded":\1,"refused":\2/p' | head -1)
        if [ "$t" = generated_strings ]; then
            what="generated seed=${SD_ORACLE_SEED:-default}"
        else
            [ -n "${SD_CORPUS:-}" ] || continue
            what=$(cat "$SD_CORPUS/ID" 2>/dev/null || basename "$SD_CORPUS")
        fi
        if [ -n "$counts" ]; then
            record specifier-diff "$what" "${oracle:-unknown} libsystemd-core" "$counts${given:+,$given}"
        else
            echo "specifier differential test produced no result for $t:" >&2
            printf '%s\n' "$out" | tail -5 >&2
        fi
    done
fi

# 3d. Typed settings against a v263 manager in test mode, read with 263's
#     systemctl show and systemd-analyze verify: generated units, and every
#     unit of the collected distro corpus under both managers.
if [ -n "${SD_ORACLE_UNIT:-}" ] && [ -n "${SD_ORACLE_ANALYZE:-}" ] && [ -n "${SD_ORACLE_SYSTEMCTL:-}" ]; then
    for t in generated_units corpus_units; do
        if [ "$t" = generated_units ]; then
            what="generated seed=${SD_ORACLE_SEED:-default}"
        else
            [ -n "${SD_CORPUS:-}" ] || continue
            what=$(cat "$SD_CORPUS/ID" 2>/dev/null || basename "$SD_CORPUS")
        fi
        out=$(cargo test --release --quiet --test settings_differential "matches_upstream_on_$t" -- --nocapture 2>&1)
        counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
        given=$(printf '%s\n' "$out" | sed -n 's/^[a-z]*: [0-9]* units, \([0-9]*\) properties, \([0-9]*\) dependencies, \([0-9]*\) conditions, \([0-9]*\) complaints.*$/"properties":\1,"dependencies":\2,"conditions":\3,"complaints":\4/p' | head -1)
        if [ -n "$counts" ]; then
            record settings-diff "$what" "${oracle:-unknown} libsystemd-core systemctl analyze" "$counts${given:+,$given}"
        else
            echo "settings differential test produced no result for $t:" >&2
            printf '%s\n' "$out" | tail -5 >&2
        fi
    done
fi

# 4. Lexer and unit names over each corpus. There is no automated upstream comparison for
#    the lexer yet, so the oracle is "none" and only our own counts are kept.
unit_files() { # dir...
    local types='service\|socket\|target\|mount\|automount\|swap\|timer\|path\|slice\|scope'
    # Unit files, plus drop-ins that sit in a unit's own .d directory.
    find "$@" \( -type f -o -type l \) \
        \( -regex ".*\.\($types\)" -o -regex ".*\.\($types\)\.d/[^/]*\.conf" \) -print0 2>/dev/null
}
lex_corpus() { # name, file list on stdin (NUL separated)
    local name=$1 summary
    summary=$(xargs -0 -r ./target/release/sd-unit lex 2>/dev/null | awk '
        { f+=$1; e+=$3; w+=$5; r+=$7; u+=$9 }
        END { if (NR) printf "\"files\":%d,\"entries\":%d,\"warnings\":%d,\"rejected\":%d,\"unreadable\":%d", f, e, w, r, u }')
    [ -n "$summary" ] && record lex "$name" none "$summary"
}
# Unit names in a corpus: each unit file's name, and the unit a drop-in
# directory belongs to. Mangled and split by systemd-escape and by us.
names_corpus() { # name, file list on stdin (NUL separated)
    local name=$1 list out counts kinds
    list=$(mktemp)
    xargs -0 -r -n1 printf '%s\n' | sed -e 's|\.d/[^/]*\.conf$||' -e 's|.*/||' | sort -u >"$list"
    if [ -s "$list" ]; then
        out=$(SD_ORACLE_NAMES="$list" cargo test --release --quiet --test name_differential matches_systemd_escape_on_names -- --nocapture 2>&1)
        printf '%s\n' "$out" >>"$log"
        counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
        kinds=$(printf '%s\n' "$out" | sed -n 's/^names: \([0-9]*\) plain, \([0-9]*\) template, \([0-9]*\) instance, \([0-9]*\) invalid$/"plain":\1,"template":\2,"instance":\3,"invalid":\4/p' | head -1)
        if [ -n "$counts" ]; then
            record name-corpus-diff "$name" "${oracle:-unknown}" "$counts${kinds:+,$kinds}"
        else
            echo "name corpus test produced no result for $name:" >&2
            printf '%s\n' "$out" | tail -5 >&2
        fi
    fi
    rm -f "$list"
}
each_corpus() { # name, file list on stdin: run every per-corpus measurement
    local files
    files=$(mktemp)
    cat >"$files"
    lex_corpus "$1" <"$files"
    names_corpus "$1" <"$files"
    rm -f "$files"
}

[ -d /usr/lib/systemd/system ] && unit_files /usr/lib/systemd/system | each_corpus "distro-units $host_os"
if [ -d "$ref" ]; then
    tag=$(cat "$ref/meson.version" 2>/dev/null || echo unknown); tag="v$tag"
    unit_files "$ref/units" "$ref/test" | each_corpus "upstream-units-and-tests $tag"
    find "$ref/test/fuzz/fuzz-unit-file" -type f -print0 | lex_corpus "upstream-fuzz-unit-file $tag"
fi

# 5. Lexer and unit names over the collected distro corpus, one row per source and release.
#    The corpus stores contents by hash, so lay each source out as a tree of
#    symlinks first: the lexer takes the unit type from the file name.
if [ -f "$corpus/provenance.jsonl" ]; then
    tree=$(mktemp -d)
    trap 'rm -rf "$tree"' EXIT
    corpus_id=$(basename "$(cd "$corpus" && pwd -P)")
    [ -f "$corpus/ID" ] && corpus_id=$(cat "$corpus/ID")
    python3 - "$corpus" "$tree" <<'PY'
import json, os, sys
corpus, tree = os.path.abspath(sys.argv[1]), sys.argv[2]
for line in open(os.path.join(corpus, "provenance.jsonl")):
    row = json.loads(line)
    if row.get("type") != "file":
        continue  # symlink rows are aliases and .wants links, not content
    rel = os.path.normpath("/" + row["path"]).lstrip("/")
    dest = os.path.join(tree, "%s-%s" % (row["source"], row["release"]), row["package"], rel)
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    if not os.path.lexists(dest):
        os.symlink(os.path.join(corpus, "blobs", row["sha256"]), dest)
PY
    for dir in "$tree"/*/; do
        unit_files "$dir" | each_corpus "$corpus_id $(basename "$dir")"
    done
fi

# 5b. The swap: upstream's own test suite on a build that takes the
#     functions of crates/sd-oxide-ffi from Rust (-Dsd-oxide=true), next to
#     the same suite on a build that does not. Measured elsewhere, read
#     here: both variables name build directories in which `meson test` has
#     run, and the row is what their meson-logs/testlog.json say.
if [ -n "${SD_SWAP_BUILD_ON:-}" ] && [ -n "${SD_SWAP_BUILD_OFF:-}" ]; then
    counts=$(python3 - "$SD_SWAP_BUILD_ON" "$SD_SWAP_BUILD_OFF" <<'PY'
import json, sys

def results(build):
    out = {}
    with open(build + "/meson-logs/testlog.json", encoding="utf-8") as f:
        for line in f:
            t = json.loads(line)
            out[t["name"]] = t["result"]
    return out

def option(build):
    with open(build + "/meson-info/intro-buildoptions.json", encoding="utf-8") as f:
        return [o["value"] for o in json.load(f) if o["name"] == "sd-oxide"][0]

on, off = results(sys.argv[1]), results(sys.argv[2])
if option(sys.argv[1]) is not True or option(sys.argv[2]) is not False:
    sys.exit("SD_SWAP_BUILD_ON must be configured with -Dsd-oxide=true and SD_SWAP_BUILD_OFF without")
def tally(r, prefix):
    passed = sum(1 for v in r.values() if v in ("OK", "EXPECTEDFAIL"))
    skipped = sum(1 for v in r.values() if v == "SKIP")
    return '"%s_tests":%d,"%s_passed":%d,"%s_failed":%d,"%s_skipped":%d' % (
        prefix, len(r), prefix, passed, prefix, len(r) - passed - skipped, prefix, skipped)
different = sum(1 for name in set(on) | set(off) if on.get(name) != off.get(name))
print("%s,%s,\"different\":%d" % (tally(on, "on"), tally(off, "off"), different))
PY
    ) && record swap-tests "upstream ${tag:-v263} meson test" "the same tests with -Dsd-oxide=false" "$counts"
fi

# 5c. The libsystemd track: the Rust libsystemd.so.0 (sd-daemon and
#     sd-id128 so far) against v263's, by the same generated calls into
#     both (tools/oracle/libsystemd-driver.c), by its ELF interface, and by
#     real programs run on both.
if [ -n "${SD_ORACLE_LIBSYSTEMD:-}" ]; then
    for api in id128 daemon bus_names bus_message; do
        out=$(cargo test --release --quiet -p libsystemd --test "${api}_differential" -- --nocapture 2>&1)
        counts=$(printf '%s\n' "$out" | awk '/compared [0-9]+ cases, [0-9]+ differences$/ { c += $(NF-3); d += $(NF-1); n++ } END { if (n) printf "\"cases\":%d,\"differences\":%d,\"tests\":%d", c, d, n }')
        if [ -n "$counts" ] && ! printf '%s\n' "$out" | grep -q 'test result: FAILED'; then
            record "libsystemd-$api-diff" "generated seed=${SD_ORACLE_SEED:-default}" "${tag:-v263} libsystemd.so.0" "$counts"
        else
            echo "libsystemd $api differential test produced no result or failed:" >&2
            printf '%s\n' "$out" | tail -5 >&2
        fi
    done
    if out=$(tools/build-libsystemd.sh >/dev/null && tools/check-libsystemd-abi.sh "$SD_ORACLE_LIBSYSTEMD/libsystemd.so.0"); then
        counts=$(printf '%s\n' "$out" | sed -n 's/^abi: soname \([^,]*\), \([0-9]*\) of upstream.s \([0-9]*\) functions exported, \([0-9]*\) version nodes, \([0-9]*\) differences$/"soname":"\1","exported":\2,"upstream_exported":\3,"version_nodes":\4,"differences":\5/p')
        [ -n "$counts" ] && record libsystemd-abi "target/libsystemd/libsystemd.so.0" "readelf of ${tag:-v263} libsystemd.so.0" "$counts"
    else
        echo "the ABI check of the Rust libsystemd.so.0 failed" >&2
    fi
    if [ -n "${SD_SWAP_BUILD_ON:-}" ] && [ -n "${SD_SWAP_BUILD_OFF:-}" ]; then
        out=$(tools/libsystemd-programs.py "$SD_SWAP_BUILD_OFF" "$SD_SWAP_BUILD_ON" 2>&1 | tail -1)
        counts=$(printf '%s\n' "$out" | sed -n 's/^programs: \([0-9]*\) runs compared, \([0-9]*\) differences$/"runs":\1,"differences":\2/p')
        if [ -n "$counts" ]; then
            record libsystemd-programs "man example, systemd-notify, systemd-socket-activate with a service" "the same runs on ${tag:-v263} C" "$counts"
        else
            echo "tools/libsystemd-programs.py produced no result: $out" >&2
        fi
    fi
fi

# 6. Progress: how much of upstream has a port, and how much of our Rust
#    Verus checks. tools/progress.py counts both; docs/progress.md says
#    how.
tools/progress.py --check ||
    echo "tools/progress.py --check failed: fix that, the converted row below is not to be trusted" >&2
tools/progress.py --json | while read -r kind rest; do
    case "$kind" in
        converted) record converted "upstream ${tag:-v263} basic core fundamental shared libsystemd-for-pid1" "port annotations" "$rest" ;;
        verified) record verified "sd-oxide crates" "verus" "$rest" ;;
        # The libsystemd track: the public library libsystemd.so.0, its
        # Rust, and its exported symbols API by API.
        converted-libsystemd) record converted "upstream ${tag:-v263} public libsystemd.so.0" "port annotations" "$rest" ;;
        verified-libsystemd) record verified "sd-oxide libsystemd crates" "verus" "$rest" ;;
        api-libsystemd) record exported-api "upstream ${tag:-v263} libsystemd.sym" "port annotations" "$rest" ;;
    esac
done

# 7. The "Status" figures of README.md, from the rows above.
tools/readme-status.py --write ||
    echo "tools/readme-status.py --write failed: the README's figures are not updated" >&2
