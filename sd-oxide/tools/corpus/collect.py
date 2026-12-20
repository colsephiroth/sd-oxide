#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Collect systemd unit files and drop-ins from distro package archives.

Index first, then fetch only the packages that ship something under a
systemd unit directory. Each package is downloaded to a temp file, the unit
files are pulled out, and the package is deleted. Nothing is installed or run.

Output directory layout:
  blobs/<sha256>            file contents, stored once per distinct content
  provenance.jsonl          one row per (source, release, package, path)
  done/<source>-<release>   packages already processed, so a rerun resumes
  index/<source>-<release>.tsv   the package list that was fetched

Row fields: source, release, package, version, path, type (file|symlink),
sha256 and size for files, target for symlinks, mode.

Needs python3, curl and git, and before Python 3.14 the `zstandard` module
(pip install zstandard).
Usage: collect.py OUT SOURCE [--limit N] [--jobs N] [--dry-run]
Sources are listed in SOURCES below.
"""
import argparse, bz2, gzip, hashlib, io, json, lzma, os, re, stat, subprocess, sys
import tarfile, tempfile, threading
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor

UNIT_RE = re.compile(r'^/?(?:usr/)?(?:lib|etc|share)/systemd/(?:system|user)/.')
MAX_FILE = 4 << 20
LOCK = threading.Lock()


def norm(path):
    path = path.lstrip('.')
    return '/' + path.lstrip('/')


def curl(url, dest=None, timeout=1800):
    cmd = ['curl', '-sfL', '--retry', '4', '--retry-delay', '3', '-m', str(timeout), url]
    if dest:
        subprocess.run(cmd + ['-o', dest], check=True)
        return None
    return subprocess.run(cmd, capture_output=True, check=True).stdout


def unzstd(fileobj):
    try:
        from compression import zstd  # Python 3.14 and later
        return zstd.ZstdFile(fileobj)
    except ImportError:
        import zstandard
        return zstandard.ZstdDecompressor().stream_reader(fileobj)


def decompress(data, name):
    if name.endswith('.gz'):
        return gzip.decompress(data)
    if name.endswith('.xz'):
        return lzma.decompress(data)
    if name.endswith('.bz2'):
        return bz2.decompress(data)
    if name.endswith('.zst'):
        return unzstd(io.BytesIO(data)).read()
    return data


def open_stream(f):
    """Return a decompressed stream for f, sniffing the magic bytes."""
    magic = f.read(6)
    f.seek(-len(magic), 1)
    if magic.startswith(b'\x28\xb5\x2f\xfd'):
        return unzstd(f)
    if magic.startswith(b'\xfd7zXZ'):
        return lzma.open(f)
    if magic.startswith(b'\x1f\x8b'):
        return gzip.open(f)
    if magic.startswith(b'BZh'):
        return bz2.open(f)
    return f


# ---- archive readers: each yields (path, type, mode, data_or_target) ----

def read_tar(stream):
    with tarfile.open(fileobj=stream, mode='r|') as t:
        for m in t:
            p = norm(m.name)
            if not UNIT_RE.match(p):
                continue
            if m.issym():
                yield p, 'symlink', m.mode, m.linkname
            elif m.islnk():
                yield p, 'hardlink', m.mode, norm(m.linkname)
            elif m.isfile() and m.size <= MAX_FILE:
                yield p, 'file', m.mode, t.extractfile(m).read()


def read_deb(path):
    with open(path, 'rb') as f:
        if f.read(8) != b'!<arch>\n':
            raise ValueError('not an ar archive')
        while True:
            h = f.read(60)
            if len(h) < 60:
                return
            name = h[:16].decode().strip().rstrip('/')
            size = int(h[48:58])
            start = f.tell()
            if name.startswith('data.tar'):
                yield from read_tar(open_stream(f))
                return
            f.seek(start + size + (size & 1))


def read_pkgtar(path):
    with open(path, 'rb') as f:
        yield from read_tar(open_stream(f))


def read_rpm(path):
    with open(path, 'rb') as f:
        f.seek(96)
        for pad in (True, False):
            h = f.read(16)
            if h[:3] != b'\x8e\xad\xe8':
                raise ValueError('bad rpm header')
            nindex = int.from_bytes(h[8:12], 'big')
            hsize = int.from_bytes(h[12:16], 'big')
            f.seek(16 * nindex + hsize, 1)
            if pad and f.tell() % 8:
                f.seek(8 - f.tell() % 8, 1)
        s = open_stream(f)

        def rd(n):
            out = b''
            while len(out) < n:
                c = s.read(n - len(out))
                if not c:
                    break
                out += c
            return out
        while True:
            h = rd(110)
            if len(h) < 110:
                return
            if h[:6] not in (b'070701', b'070702'):
                raise ValueError('unsupported cpio format %r' % h[:6])
            fld = [int(h[6 + 8 * i:14 + 8 * i], 16) for i in range(13)]
            mode, fsize, nsize = fld[1], fld[6], fld[11]
            name = rd(nsize)[:-1].decode('utf-8', 'surrogateescape')
            rd(-(110 + nsize) % 4)
            if name == 'TRAILER!!!':
                return
            p = norm(name)
            want = UNIT_RE.match(p) and fsize <= MAX_FILE
            if want:
                data = rd(fsize)
            else:
                left = fsize
                while left:
                    left -= len(rd(min(left, 1 << 20))) or left
            rd(-fsize % 4)
            if not want:
                continue
            if stat.S_ISLNK(mode):
                yield p, 'symlink', mode & 0o7777, data.decode('utf-8', 'surrogateescape')
            elif stat.S_ISREG(mode):
                yield p, 'file', mode & 0o7777, data


READERS = {'deb': read_deb, 'pkgtar': read_pkgtar, 'rpm': read_rpm}


# ---- index builders: each returns [(package, version, url, size)] ----

def deb_index(mirror, release, components, contents):
    pkgs = set()
    for c in contents:
        try:
            raw = curl('%s/dists/%s/%s' % (mirror, release, c))
        except subprocess.CalledProcessError:
            print('no', c, file=sys.stderr)
            continue
        for line in gzip.decompress(raw).decode('utf-8', 'replace').splitlines():
            if UNIT_RE.match(line):
                for q in line.rsplit(None, 1)[-1].split(','):
                    pkgs.add(q.rsplit('/', 1)[-1])
    out = {}
    for comp in components:
        raw = None
        for ext in ('xz', 'bz2', 'gz'):
            name = '%s/dists/%s/%s/binary-amd64/Packages.%s' % (mirror, release, comp, ext)
            try:
                raw = decompress(curl(name), name)
                break
            except subprocess.CalledProcessError:
                continue
        if raw is None:
            continue
        for para in raw.decode('utf-8', 'replace').split('\n\n'):
            d = dict(l.split(': ', 1) for l in para.split('\n') if ': ' in l and not l.startswith(' '))
            if d.get('Package') in pkgs and d['Package'] not in out:
                out[d['Package']] = (d['Package'], d['Version'], mirror + '/' + d['Filename'], int(d['Size']))
    return sorted(out.values())


def arch_index(mirror, repos):
    out = []
    for repo in repos:
        raw = curl('%s/%s/os/x86_64/%s.files' % (mirror, repo, repo))
        files, descs = set(), {}
        with tarfile.open(fileobj=open_stream(io.BytesIO(raw)), mode='r|') as t:
            for m in t:
                if not m.isfile():
                    continue
                d, b = m.name.split('/')[-2:]
                s = t.extractfile(m).read().decode('utf-8', 'replace')
                if b == 'files':
                    if any(UNIT_RE.match(l) and not l.endswith('/') for l in s.split('\n')):
                        files.add(d)
                elif b == 'desc':
                    L = s.split('\n')
                    g = lambda k: L[L.index('%' + k + '%') + 1]
                    descs[d] = (g('NAME'), g('VERSION'),
                                '%s/%s/os/x86_64/%s' % (mirror, repo, g('FILENAME')), int(g('CSIZE')))
        out += [descs[d] for d in files if d in descs]
    return sorted(out)


def rpm_index(base):
    ns = {'r': 'http://linux.duke.edu/metadata/repo'}
    md = ET.fromstring(curl(base + 'repodata/repomd.xml'))
    loc = {d.get('type'): d.find('r:location', ns).get('href') for d in md.findall('r:data', ns)}
    ids, cur = set(), None
    data = decompress(curl(base + loc['filelists']), loc['filelists'])
    for ev, el in ET.iterparse(io.BytesIO(data), events=('start', 'end')):
        t = el.tag.rsplit('}', 1)[-1]
        if ev == 'start' and t == 'package':
            cur = el.get('pkgid')
        elif ev == 'end' and t == 'file':
            if el.get('type') != 'dir' and el.text and UNIT_RE.match(el.text):
                ids.add(cur)
            el.clear()
        elif ev == 'end' and t == 'package':
            el.clear()
    out = []
    data = decompress(curl(base + loc['primary']), loc['primary'])
    for ev, el in ET.iterparse(io.BytesIO(data)):
        if el.tag.rsplit('}', 1)[-1] != 'package':
            continue
        c = {x.tag.rsplit('}', 1)[-1]: x for x in el}
        if c['checksum'].text in ids and c['arch'].text != 'src':
            v = c['version']
            ver = '%s:%s-%s' % (v.get('epoch'), v.get('ver'), v.get('rel'))
            out.append((c['name'].text + '.' + c['arch'].text, ver,
                        base + c['location'].get('href'), int(c['size'].get('package'))))
        el.clear()
    return sorted(out)


DEB = 'https://deb.debian.org/debian'
DEB_OLD = 'https://archive.debian.org/debian'
UBU = 'https://archive.ubuntu.com/ubuntu'
UBU_OLD = 'https://old-releases.ubuntu.com/ubuntu'
DEBC = ['main', 'contrib', 'non-free', 'non-free-firmware']
UBUC = ['main', 'universe', 'multiverse', 'restricted']


def debian(rel, mirror=DEB):
    cont = ['%s/Contents-%s.gz' % (c, a) for c in DEBC for a in ('amd64', 'all')]
    return lambda: deb_index(mirror, rel, DEBC, cont)


def fedora_old(rel):
    return lambda: rpm_index('%s%d/Everything/x86_64/os/' % (FEDORA_OLD, rel))


def ubuntu(rel, mirror=UBU):
    return lambda: deb_index(mirror, rel, UBUC, ['Contents-amd64.gz'])


FEDORA = 'https://dl.fedoraproject.org/pub/fedora/linux/'
FEDORA_OLD = 'https://archives.fedoraproject.org/pub/archive/fedora/linux/releases/'
ARCH_OLD = 'https://archive.archlinux.org/repos/'
SOURCES = {
    'ubuntu-resolute': ('deb', ubuntu('resolute')),
    'ubuntu-noble': ('deb', ubuntu('noble')),
    # End-of-life Ubuntu releases, from old-releases.ubuntu.com, roughly one a
    # year back to 15.04, the first release with systemd as init.
    'ubuntu-oracular': ('deb', ubuntu('oracular', UBU_OLD)),  # 24.10
    'ubuntu-mantic': ('deb', ubuntu('mantic', UBU_OLD)),  # 23.10
    'ubuntu-kinetic': ('deb', ubuntu('kinetic', UBU_OLD)),  # 22.10
    'ubuntu-impish': ('deb', ubuntu('impish', UBU_OLD)),  # 21.10
    'ubuntu-groovy': ('deb', ubuntu('groovy', UBU_OLD)),  # 20.10
    'ubuntu-disco': ('deb', ubuntu('disco', UBU_OLD)),  # 19.04
    'ubuntu-cosmic': ('deb', ubuntu('cosmic', UBU_OLD)),  # 18.10
    'ubuntu-artful': ('deb', ubuntu('artful', UBU_OLD)),  # 17.10
    'ubuntu-yakkety': ('deb', ubuntu('yakkety', UBU_OLD)),  # 16.10
    'ubuntu-vivid': ('deb', ubuntu('vivid', UBU_OLD)),  # 15.04
    'debian-sid': ('deb', debian('sid')),
    'debian-trixie': ('deb', debian('trixie')),
    'debian-bookworm': ('deb', debian('bookworm')),
    'debian-bullseye': ('deb', debian('bullseye')),
    'debian-buster': ('deb', debian('buster', DEB_OLD)),
    'arch-rolling': ('pkgtar', lambda: arch_index('https://geo.mirror.pkgbuild.com', ['core', 'extra'])),
    # Dated snapshots from the Arch Linux Archive. Before May 2023 Arch also
    # had a separate community repository.
    'arch-20230101': ('pkgtar', lambda: arch_index(ARCH_OLD + '2023/01/01', ['core', 'extra', 'community'])),
    'arch-20200101': ('pkgtar', lambda: arch_index(ARCH_OLD + '2020/01/01', ['core', 'extra', 'community'])),
    'fedora-rawhide': ('rpm', lambda: rpm_index(FEDORA + 'development/rawhide/Everything/x86_64/os/')),
    'fedora-42': ('rpm', fedora_old(42)),
    'fedora-38': ('rpm', fedora_old(38)),
    'fedora-34': ('rpm', fedora_old(34)),
    'fedora-30': ('rpm', fedora_old(30)),
    'opensuse-tumbleweed': ('rpm', lambda: rpm_index('https://downloadcontentcdn.opensuse.org/tumbleweed/repo/oss/')),
    'opensuse-leap15.6': ('rpm', lambda: rpm_index('https://downloadcontentcdn.opensuse.org/distribution/leap/15.6/repo/oss/')),
}


class Store:
    def __init__(self, out):
        self.out = out
        for d in ('blobs', 'done', 'index'):
            os.makedirs(os.path.join(out, d), exist_ok=True)
        self.prov = open(os.path.join(out, 'provenance.jsonl'), 'a')

    def add(self, base, entries):
        rows = []
        for path, typ, mode, payload in entries:
            row = dict(base, path=path, type=typ, mode='%o' % mode)
            if typ == 'file':
                h = hashlib.sha256(payload).hexdigest()
                b = os.path.join(self.out, 'blobs', h)
                if not os.path.exists(b):
                    tmp = '%s.%d.tmp' % (b, threading.get_ident())
                    with open(tmp, 'wb') as f:
                        f.write(payload)
                    os.replace(tmp, b)
                row.update(sha256=h, size=len(payload))
            else:
                row['target'] = payload
            rows.append(json.dumps(row, ensure_ascii=False, sort_keys=True))
        with LOCK:
            for r in rows:
                self.prov.write(r + '\n')
            self.prov.flush()
        return len(rows)


def run(out, source, limit, jobs, dry):
    kind, index = SOURCES[source]
    name, release = source.split('-', 1)
    store = Store(out)
    ipath = os.path.join(out, 'index', source + '.tsv')
    if os.path.exists(ipath):
        pkgs = [l.rstrip('\n').split('\t') for l in open(ipath)]
        pkgs = [(a, b, c, int(d)) for a, b, c, d in pkgs]
    else:
        pkgs = index()
        with open(ipath, 'w') as f:
            for p in pkgs:
                f.write('\t'.join(map(str, p)) + '\n')
    print('%s: %d packages, %.2f GB' % (source, len(pkgs), sum(p[3] for p in pkgs) / 1e9))
    if dry:
        return
    dpath = os.path.join(out, 'done', source)
    done = set(open(dpath).read().split('\n')) if os.path.exists(dpath) else set()
    todo = [p for p in pkgs if p[0] + ' ' + p[1] not in done][:limit]
    dfile = open(dpath, 'a')
    count = [0, 0, 0]

    def one(p):
        pkg, ver, url, _ = p
        fd, tmp = tempfile.mkstemp(prefix='pkg-', dir=os.path.join(out, 'done'))
        os.close(fd)
        try:
            curl(url, tmp)
            n = store.add(dict(source=name, release=release, package=pkg, version=ver),
                          READERS[kind](tmp))
            with LOCK:
                dfile.write(pkg + ' ' + ver + '\n')
                dfile.flush()
                count[0] += 1
                count[1] += n
                if count[0] % 100 == 0:
                    print('%s: %d/%d packages, %d entries' % (source, count[0], len(todo), count[1]), flush=True)
        except Exception as e:
            with LOCK:
                count[2] += 1
                print('FAIL %s %s: %s' % (source, pkg, e), file=sys.stderr, flush=True)
        finally:
            os.unlink(tmp)

    with ThreadPoolExecutor(jobs) as ex:
        list(ex.map(one, todo))
    print('%s: finished, %d packages, %d entries, %d failures' % (source, count[0], count[1], count[2]))


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('out')
    ap.add_argument('source', choices=sorted(SOURCES))
    ap.add_argument('--limit', type=int)
    ap.add_argument('--jobs', type=int, default=8)
    ap.add_argument('--dry-run', action='store_true')
    a = ap.parse_args()
    run(a.out, a.source, a.limit, a.jobs, a.dry_run)
