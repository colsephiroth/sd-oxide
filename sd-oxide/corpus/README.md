# Unit file corpus

Real unit files and drop-ins, collected from distro packages and source trees,
for testing the parser against what ships in the wild. `tools/stats.sh` lexes
it by default, one row per source and release.

- `blobs/<sha256>`: 17,144 distinct file contents, each stored once.
- `provenance.jsonl`: 46,841 rows, one per (source, release, package, path),
  sorted. Fields: source, release, package, version, path, type (file or
  symlink), sha256 and size for files, target for symlinks, mode.
- `ID`: the name `tools/stats.sh` gives this corpus in `stats/history.jsonl`.

Nothing else is kept: no packages, indexes or logs.

## Sources

| Source | Releases | Rows |
|---|---|---|
| Ubuntu | 26.04, 24.04 (archive.ubuntu.com) | 6,511 |
| Ubuntu, end of life | 24.10, 23.10, 22.10, 21.10, 20.10, 19.04, 18.10, 17.10, 16.10, 15.04 (old-releases.ubuntu.com) | 20,837 |
| Debian | sid, trixie | 6,695 |
| Fedora | rawhide | 3,536 |
| openSUSE | Tumbleweed | 3,012 |
| Arch | core and extra | 2,483 |
| NixOS | 26.11 | 2,178 |
| systemd | v263 `units/`, `test/`, fuzz-unit-file corpus | 1,081 |
| Gentoo | ebuild tree `files/` | 508 |

Distro rows are everything under `{/usr/lib,/lib,/etc,/usr/share}/systemd/{system,user}/`
in amd64 and architecture-independent packages, including `.d/*.conf` drop-ins
and symlinks (aliases, `.wants/` links). Ubuntu rows come from the release
pocket only, without -updates or -security.

NixOS writes most units from module options when a system is built, so they
are not in any package. `tools/corpus/nixos/` evaluates one system per boolean
`enable` option in nixpkgs (2,554 options, 27 of which fail to evaluate on
their own) and keeps the text of every unit. Those rows have path
`/etc/systemd/{system,user}/NAME` and the option as package (`base` for the
system with nothing enabled). Units that differ only in `/nix/store` hashes
count as one. The packages those systems link units from (`systemd.packages`)
are fetched from cache.nixos.org and their `lib/systemd/` files kept, with the
store path's name as package and its hash as version.

## Caveats

- Gentoo and upstream `units/` entries are source files, so some contain build
  placeholders (`@bindir@`, `{{ROOTLIBEXECDIR}}`) and are not final units.
- The fuzz corpus entries are fuzzer inputs with a leading type line, not
  plain unit files.
- Not covered yet: the AUR, older Debian, Fedora, Arch and openSUSE releases,
  RHEL-family rebuilds, non-amd64-only packages. The collectors have sources
  for most of these (`tools/corpus/collect.py`, `collect_aur.py`).

## Rebuilding

The collectors are in `tools/corpus/` and need python3, curl, git and the
`zstandard` module; the NixOS part also needs nix. Each writes a directory with
`blobs/` and `provenance.jsonl` (plus resume state), and `merge.py` joins those
into this one:

    tools/corpus/collect.py OUT SOURCE           # distro packages, resumable
    tools/corpus/collect_git.py OUT WORK {gentoo,systemd}
    tools/corpus/collect_aur.py OUT WORK
    tools/corpus/nixos/run_units.py NIXPKGS enables.json units.json
    tools/corpus/nixos/collect_nixos.py OUT RELEASE REVISION units.json
    tools/corpus/merge.py corpus OUT...

`enables.json` comes from `nix-instantiate --eval --strict --json
tools/corpus/nixos/list-enables.nix --arg nixpkgs NIXPKGS`. Rolling releases
move, so a rerun gives newer versions.
