#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Merge collector output directories into one corpus.

Usage: merge.py DEST SRC...

Copies blobs/<sha256> (checking each hash), joins every provenance.jsonl,
drops exact duplicate rows, and writes DEST/provenance.jsonl sorted by
source, release, package and path, so later merges give small diffs. Run
directories hold other state (index/, done/, logs) that is not copied.
"""
import hashlib, json, os, shutil, sys


def main(dest, srcs):
    os.makedirs(os.path.join(dest, 'blobs'), exist_ok=True)
    rows = {}
    for src in [dest] + srcs:
        p = os.path.join(src, 'provenance.jsonl')
        if not os.path.exists(p):
            continue
        for line in open(p, encoding='utf-8'):
            row = json.loads(line)
            key = json.dumps(row, ensure_ascii=False, sort_keys=True)
            if 'sha256' in row:
                d = os.path.join(dest, 'blobs', row['sha256'])
                if not os.path.exists(d):
                    s = os.path.join(src, 'blobs', row['sha256'])
                    with open(s, 'rb') as f:
                        if hashlib.sha256(f.read()).hexdigest() != row['sha256']:
                            sys.exit('hash mismatch: %s' % s)
                    shutil.copyfile(s, d)
            rows[key] = row
    order = sorted(rows, key=lambda k: (rows[k]['source'], rows[k]['release'],
                                        rows[k]['package'], rows[k]['path'], k))
    with open(os.path.join(dest, 'provenance.jsonl.tmp'), 'w', encoding='utf-8') as f:
        for k in order:
            f.write(k + '\n')
    os.replace(os.path.join(dest, 'provenance.jsonl.tmp'), os.path.join(dest, 'provenance.jsonl'))
    used = {r['sha256'] for r in rows.values() if 'sha256' in r}
    print('%d rows, %d distinct files' % (len(rows), len(used)))


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2:])
