#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Collect unit files that live as plain files in a git repository.

Makes a blobless shallow clone, lists the tree, and reads only the matching
blobs, so the download stays small. Writes the same layout as collect.py
(blobs/<sha256> and provenance.jsonl).

Usage: collect_git.py OUT WORKDIR SOURCE
Sources: gentoo (ebuild tree), systemd (upstream units/, test/ and the
unit-file fuzz corpus at the tag in SOURCES).
"""
import hashlib, json, os, re, subprocess, sys

UNIT = r'\.(service|socket|timer|mount|automount|path|target|slice|swap|scope|device)'
SOURCES = {
    'gentoo': dict(
        url='https://github.com/gentoo/gentoo', ref='master',
        match=re.compile(r'^[^/]+/[^/]+/files/.*' + UNIT + r'([-._][^/]*)?$|'
                         r'^[^/]+/[^/]+/files/[^/]*(\.systemd(-r\d+)?|dropin\.conf)$'),
        package=lambda p: '/'.join(p.split('/')[:2])),
    'systemd': dict(
        url='https://github.com/systemd/systemd', ref='v263',
        match=re.compile(r'^(test/fuzz/fuzz-unit-file/.+|(units|test)/.*' + UNIT +
                         r'(\.in|\.m4)?|(units|test)/.*\.d/[^/]+\.conf)$'),
        package=lambda p: 'fuzz-unit-file' if p.startswith('test/fuzz/') else p.split('/')[0]),
}


def git(wd, *a, **kw):
    return subprocess.run(['git', '-C', wd] + list(a), check=True, capture_output=True, **kw).stdout


def main(out, work, source):
    s = SOURCES[source]
    wd = os.path.join(work, source)
    if not os.path.isdir(wd):
        subprocess.run(['git', 'clone', '--depth', '1', '--filter=blob:none', '--no-checkout',
                        '--branch', s['ref'], s['url'], wd], check=True)
    commit = git(wd, 'rev-parse', 'HEAD').decode().strip()
    want = []
    for rec in git(wd, 'ls-tree', '-r', '-z', 'HEAD').split(b'\0'):
        if not rec:
            continue
        meta, path = rec.split(b'\t', 1)
        mode, typ, oid = meta.decode().split()
        path = path.decode('utf-8', 'surrogateescape')
        if typ == 'blob' and s['match'].match(path):
            want.append((mode, oid, path))
    # one fetch for all missing blobs, then read them
    subprocess.run(['git', '-C', wd, 'fetch', '--quiet', '--no-tags', '--depth', '1', 'origin'] +
                   sorted({o for _, o, _ in want}), check=False, capture_output=True)
    os.makedirs(os.path.join(out, 'blobs'), exist_ok=True)
    n = 0
    with open(os.path.join(out, 'provenance.jsonl'), 'a') as prov:
        for mode, oid, path in want:
            data = git(wd, 'cat-file', 'blob', oid)
            row = dict(source=source, release=s['ref'], version=commit,
                       package=s['package'](path), path=path, mode=mode[-3:])
            if mode == '120000':
                row.update(type='symlink', target=data.decode('utf-8', 'surrogateescape'))
            else:
                h = hashlib.sha256(data).hexdigest()
                b = os.path.join(out, 'blobs', h)
                if not os.path.exists(b):
                    with open(b, 'wb') as f:
                        f.write(data)
                row.update(type='file', sha256=h, size=len(data))
            prov.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + '\n')
            n += 1
    print('%s@%s: %d entries' % (source, commit[:12], n))


if __name__ == '__main__':
    main(*sys.argv[1:4])
