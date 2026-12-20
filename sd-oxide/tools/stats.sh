#!/usr/bin/env bash
# SPDX-License-Identifier: LGPL-2.1-or-later
#
# Run the differential tests and the lexer over each corpus, and append one
# JSON line per measurement to stats/history.jsonl, so results can be compared
# from one iteration to the next.
#
#   tools/stats.sh            run and append
#   tools/stats.sh --show     print the history as a table
#
# Environment:
#   SD_ORACLE_ESCAPE  systemd-escape to compare against (default: from $PATH)
#   SD_ORACLE_CASES   cases per escape mode (default 5000)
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
oracle=$(printf '%s\n' "$out" | sed -n 's/^oracle: .*: \(systemd [0-9][^ ]*\).*/\1/p' | head -1)
counts=$(printf '%s\n' "$out" | sed -n 's/^compared \([0-9]*\) cases, \([0-9]*\) differences$/"cases":\1,"differences":\2/p' | head -1)
if [ -n "$counts" ]; then
    record escape-diff "generated seed=${SD_ORACLE_SEED:-default}" "${oracle:-unknown}" "$counts"
else
    echo "escape differential test produced no result:" >&2
    printf '%s\n' "$out" | tail -5 >&2
fi

# 2. Lexer over each corpus. There is no automated upstream comparison for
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

[ -d /usr/lib/systemd/system ] && unit_files /usr/lib/systemd/system | lex_corpus "distro-units $host_os"
if [ -d "$ref" ]; then
    tag=$(cat "$ref/meson.version" 2>/dev/null || echo unknown); tag="v$tag"
    unit_files "$ref/units" "$ref/test" | lex_corpus "upstream-units-and-tests $tag"
    find "$ref/test/fuzz/fuzz-unit-file" -type f -print0 | lex_corpus "upstream-fuzz-unit-file $tag"
fi
