#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Collect unit files from the AUR, through GitHub's mirror of it.

github.com/archlinux/aur holds every AUR package base as a branch. A bare,
blobless, depth-1 clone of all branches brings only commits and trees; the
matching unit file blobs are then fetched in batches. Nothing from the AUR is
built or run. Writes the same layout as collect.py (blobs/<sha256> and
provenance.jsonl), with source "aur", release the date of the run, package
the package base and version its branch tip commit.

Usage: collect_aur.py OUT WORKDIR [--batch N]
"""
import argparse, datetime, hashlib, json, os, re, subprocess, sys

URL = 'https://github.com/archlinux/aur'
UNIT = r'\.(service|socket|timer|mount|automount|path|target|slice|swap|scope)'
# Package files sit at the top of each branch; drop-ins may sit in a .d/ dir.
MATCH = re.compile(r'^(?:[^/]+/)*[^/]*' + UNIT + r'$|^(?:[^/]+/)*[^/]+' + UNIT + r'\.d/[^/]+\.conf$')


def git(wd, *a, check=True, inp=None):
    return subprocess.run(['git', '-C', wd] + list(a), check=check, capture_output=True, input=inp).stdout


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('out')
    ap.add_argument('work')
    ap.add_argument('--batch', type=int, default=2000)
    a = ap.parse_args()
    wd = os.path.join(a.work, 'aur.git')
    if not os.path.isdir(wd):
        subprocess.run(['git', 'clone', '--bare', '--filter=blob:none', '--depth', '1',
                        '--no-single-branch', URL, wd], check=True)
    release = datetime.date.today().strftime('%Y%m%d')
    refs = git(wd, 'for-each-ref', '--format=%(objectname) %(refname:strip=2)', 'refs/heads/').decode().split('\n')
    want = []  # (package, commit, mode, oid, path)
    for line in refs:
        if not line:
            continue
        commit, pkg = line.split(' ', 1)
        for rec in git(wd, 'ls-tree', '-r', '-z', commit).split(b'\0'):
            if not rec:
                continue
            meta, path = rec.split(b'\t', 1)
            mode, typ, oid = meta.decode().split()
            path = path.decode('utf-8', 'surrogateescape')
            if typ == 'blob' and MATCH.match(path):
                want.append((pkg, commit, mode, oid, path))
    print('aur: %d branches, %d matching files' % (len(refs), len(want)), flush=True)
    oids = sorted({w[3] for w in want})
    for i in range(0, len(oids), a.batch):
        git(wd, 'fetch', '--quiet', '--no-tags', '--depth', '1', 'origin', *oids[i:i + a.batch], check=False)
        print('aur: fetched blobs %d/%d' % (min(i + a.batch, len(oids)), len(oids)), flush=True)
    os.makedirs(os.path.join(a.out, 'blobs'), exist_ok=True)
    n = missing = 0
    with open(os.path.join(a.out, 'provenance.jsonl'), 'a') as prov:
        for pkg, commit, mode, oid, path in want:
            try:
                data = git(wd, 'cat-file', 'blob', oid)
            except subprocess.CalledProcessError:
                missing += 1
                continue
            row = dict(source='aur', release=release, version=commit, package=pkg,
                       path=path, mode=mode[-3:])
            if mode == '120000':
                row.update(type='symlink', target=data.decode('utf-8', 'surrogateescape'))
            else:
                h = hashlib.sha256(data).hexdigest()
                b = os.path.join(a.out, 'blobs', h)
                if not os.path.exists(b):
                    with open(b, 'wb') as f:
                        f.write(data)
                row.update(type='file', sha256=h, size=len(data))
            prov.write(json.dumps(row, ensure_ascii=False, sort_keys=True) + '\n')
            n += 1
    print('aur: %d entries, %d blobs missing' % (n, missing))


if __name__ == '__main__':
    main()
