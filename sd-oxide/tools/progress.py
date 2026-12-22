#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Progress numbers for sd-oxide: how much of upstream is converted, and how
much of our Rust is verified.

  tools/progress.py             print both summaries
  tools/progress.py --write     regenerate port-map.tsv
  tools/progress.py --check     fail if port-map.tsv is out of date, an
                                annotation is wrong, or docs/properties/
                                names something that is not there or not
                                proved
  tools/progress.py --json      one JSON object per metric, for stats.sh
  tools/progress.py --unannotated
                                list pub fns in modules that have port
                                annotations but carry none themselves
  tools/progress.py --functions list the Rust functions and how each counts
  tools/progress.py --inspections [MODULE [ROW...]]
                                who last inspected each property and when,
                                and which inspections are out of date; with
                                row numbers, what there is to read for them
  tools/progress.py --inspected MODULE ROW...
                                record that you inspected these rows now
  tools/progress.py --nm BUILD  compare the C scanner with the symbols of a
                                v263 build (validation of the scanner)
  tools/progress.py --libsystemd-scope BUILD [OBJDIR...]
                                recompute tools/libsystemd-scope.txt from a
                                v263 build
  tools/progress.py --public-libsystemd-scope BUILD
                                recompute tools/libsystemd-public-scope.txt
                                (the scope of the libsystemd track: the
                                public library libsystemd.so.0) from a v263
                                build
  tools/progress.py --api       the exported symbols of libsystemd.so.0, one
                                per line with its API and status

docs/progress.md says what is counted and how.

Converted. Every function defined in the in-scope upstream C files (see
scope_files()) is a row of port-map.tsv, and every function of the second
scope, the public library libsystemd.so.0 (see public_scope_files()), a row
of port-map-libsystemd.tsv; a function in both scopes is in both. A function counts as ported when a
Rust item carries an annotation naming it:

    // port: src/basic/unit-name.c unit_name_is_valid tested=name_differential
    // port: src/basic/path-util.c path_simplify partial

The annotation sits in the comment and attribute lines directly above the
item. `partial` marks a port that deliberately does not cover all of the
upstream function; it does not count. `tested=T` claims that the
differential test crates/*/tests/T.rs compares the item's behaviour with
263; the script checks that T exists, runs against an oracle and reaches the
item (by name, through the functions the test file mentions).

Verified. Rust functions are found with a small tokenizer; see RustFile.
"""

import bisect
import datetime
import glob
import hashlib
import json
import os
import re
import subprocess
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
OXIDE = os.path.dirname(TOOLS)
ROOT = os.path.dirname(OXIDE)
PORT_MAP = os.path.join(OXIDE, "port-map.tsv")
PROPERTIES = os.path.join(OXIDE, "docs", "properties")
INDEX_BEGIN = "<!-- index: written by tools/progress.py --write -->"
INDEX_END = "<!-- end of index -->"
LIBSYSTEMD_SCOPE = os.path.join(TOOLS, "libsystemd-scope.txt")
# The second scope, the libsystemd track: the public library libsystemd.so.0.
PUBLIC_PORT_MAP = os.path.join(OXIDE, "port-map-libsystemd.tsv")
PUBLIC_SCOPE = os.path.join(TOOLS, "libsystemd-public-scope.txt")
PUBLIC_SYM = os.path.join(ROOT, "src", "libsystemd", "libsystemd.sym")
# The Rust that makes up our libsystemd.so.0, for the "verified" numbers of
# the track: every module of these crates, and the modules of the other
# crates that they name (`sd_verified::hex`), followed through those crates
# (`crate::bytes`). See track_files().
LIBSYSTEMD_TRACK_CRATES = ("libsystemd",)
# Symbols of libsystemd.sym that are not rows of the port map, with the API
# they belong to (the directory of the file that defines them): one is data,
# two come from a macro the scanner does not expand
# (_DEFINE_STRING_TABLE_LOOKUP in sd-json.c). They count as exported and can
# never count as ported; the summary names them.
EXPORTED_NOT_ROWS = {
    "sd_bus_object_vtable_format": "sd-bus",
    "sd_json_variant_type_from_string": "sd-json",
    "sd_json_variant_type_to_string": "sd-json",
}

# ---------------------------------------------------------------------------
# Upstream side: the functions of the in-scope C files.

WHOLE_DIRS = ("src/basic", "src/core", "src/fundamental", "src/shared")


def excluded(rel):
    """Files in the in-scope directories that are not counted."""
    base = os.path.basename(rel)
    if base.startswith(("test-", "fuzz-")):
        return True  # tests and fuzzers
    if base.endswith(".bpf.c") or "/bpf/" in rel:
        return True  # programs for the kernel's BPF machine
    if rel.startswith("src/basic/include/"):
        return True  # copies of kernel and libc headers
    return False


def libsystemd_scope():
    with open(LIBSYSTEMD_SCOPE) as f:
        return [line.strip() for line in f if line.strip() and not line.startswith("#")]


def scope_files():
    """Sorted list of the in-scope .c and .h files, relative to the tree."""
    files = []
    for d in WHOLE_DIRS:
        for dirpath, _, names in os.walk(os.path.join(ROOT, d)):
            for n in names:
                if n.endswith((".c", ".h")):
                    rel = os.path.relpath(os.path.join(dirpath, n), ROOT)
                    if not excluded(rel):
                        files.append(rel)
    for rel in libsystemd_scope():
        files.append(rel)
        header = rel[:-2] + ".h"
        if os.path.exists(os.path.join(ROOT, header)):
            files.append(header)
    return sorted(set(files))


def scope_dir(rel):
    return rel.split("/")[1]


def public_scope_sources():
    """The .c files of tools/libsystemd-public-scope.txt."""
    with open(PUBLIC_SCOPE) as f:
        return [line.strip() for line in f if line.strip() and not line.startswith("#")]


def public_scope_files():
    """Sorted list of the .c and .h files of the libsystemd track: every
    source of src/libsystemd, as the PID 1 scope counts a whole directory,
    and the sources of the other directories whose objects the exported
    symbols reach, each with the header of its name."""
    files = []
    for dirpath, _, names in os.walk(os.path.join(ROOT, "src/libsystemd")):
        for n in names:
            if n.endswith((".c", ".h")):
                rel = os.path.relpath(os.path.join(dirpath, n), ROOT)
                if not excluded(rel):
                    files.append(rel)
    for rel in public_scope_sources():
        files.append(rel)
        header = rel[:-2] + ".h"
        if os.path.exists(os.path.join(ROOT, header)):
            files.append(header)
    return sorted(set(files))


def all_scope_files():
    return sorted(set(scope_files()) | set(public_scope_files()))


def exported_symbols():
    """[(symbol, version node)] of src/libsystemd/libsystemd.sym, in the
    file's order."""
    with open(PUBLIC_SYM, encoding="utf-8") as f:
        text = c_clean(f.read())
    out = []
    for node, body in re.findall(r"(LIBSYSTEMD_\w+)\s*\{(.*?)\}", text, re.S):
        for name in re.findall(r"\b([A-Za-z_]\w*)\s*;", body):
            out.append((name, node))
    return out


def c_clean(text):
    """Blank out comments and the contents of string and character literals,
    keeping every newline, so that braces and parentheses can be counted."""
    out = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c == "/" and text.startswith("/*", i):
            j = text.find("*/", i + 2)
            j = n if j < 0 else j + 2
            out.append("".join(ch if ch == "\n" else " " for ch in text[i:j]))
            i = j
        elif c == "/" and text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c in "\"'":
            j = i + 1
            while j < n and text[j] != c and text[j] != "\n":
                j += 2 if text[j] == "\\" else 1
            j = min(j, n - 1)
            out.append(c + "_" * (j - i - 1) + (c if text[j] == c else text[j]))
            i = j + 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


# Macros whose invocation at file level defines functions with names that
# follow from the arguments. Each generated function is a row with the
# invocation's line count. {0} is the first argument, and so on.
STRING_TABLE = {
    "": ("{0}_to_string", "{0}_from_string"),
    "_TO_STRING": ("{0}_to_string",),
    "_FROM_STRING": ("{0}_from_string",),
    "_WITH_BOOLEAN": ("{0}_to_string", "{0}_from_string"),
    "_FROM_STRING_WITH_BOOLEAN": ("{0}_from_string",),
    "_WITH_FALLBACK": ("{0}_to_string_alloc", "{0}_from_string"),
    "_TO_STRING_FALLBACK": ("{0}_to_string_alloc",),
    "_FROM_STRING_FALLBACK": ("{0}_from_string",),
    "_FROM_STRING_WITH_FALLBACK": ("{0}_from_string",),
}
FUNCTION_MACROS = {
    "DEFINE_TRIVIAL_CLEANUP_FUNC": ("{1}p",),
    "DEFINE_TRIVIAL_CLEANUP_FUNC_FULL": ("{1}p",),
    "DEFINE_TRIVIAL_CLEANUP_FUNC_FULL_RENAME": ("{2}p",),
    "DEFINE_TRIVIAL_CLEANUP_FUNC_FULL_MACRO": ("{1}p",),
    "DEFINE_TRIVIAL_CLEANUP_FUNC_FULL_MACRO_RENAME": ("{2}p",),
    "DEFINE_POINTER_ARRAY_FREE_FUNC": ("{1}",),
    "DEFINE_ARRAY_FREE_FUNC": ("{0}",),
    "DEFINE_TRIVIAL_DESTRUCTOR": ("{0}",),
    "DEFINE_TRIVIAL_REF_FUNC": ("{1}_ref",),
    "DEFINE_TRIVIAL_UNREF_FUNC": ("{1}_unref",),
    "DEFINE_TRIVIAL_REF_UNREF_FUNC": ("{1}_ref", "{1}_unref"),
    "DEFINE_PRIVATE_TRIVIAL_REF_FUNC": ("{1}_ref",),
    "DEFINE_PRIVATE_TRIVIAL_UNREF_FUNC": ("{1}_unref",),
    "DEFINE_PRIVATE_TRIVIAL_REF_UNREF_FUNC": ("{1}_ref", "{1}_unref"),
    "DEFINE_PUBLIC_TRIVIAL_REF_FUNC": ("{1}_ref",),
    "DEFINE_PUBLIC_TRIVIAL_UNREF_FUNC": ("{1}_unref",),
    "DEFINE_PUBLIC_TRIVIAL_REF_UNREF_FUNC": ("{1}_ref", "{1}_unref"),
    "DEFINE_ATOMIC_REF_FUNC": ("{1}_ref",),
    "DEFINE_ATOMIC_UNREF_FUNC": ("{1}_unref",),
    "DEFINE_ATOMIC_REF_UNREF_FUNC": ("{1}_ref", "{1}_unref"),
    "DEFINE_PUBLIC_ATOMIC_REF_UNREF_FUNC": ("{1}_ref", "{1}_unref"),
    "DEFINE_CONFIG_PARSE": ("{0}",),
    "DEFINE_CONFIG_PARSE_PTR": ("{0}",),
    "DEFINE_CONFIG_PARSE_ENUM": ("{0}",),
    "DEFINE_CONFIG_PARSE_ENUM_FULL": ("{0}",),
    "DEFINE_CONFIG_PARSE_ENUM_WITH_DEFAULT": ("{0}",),
    "DEFINE_CONFIG_PARSE_ENUMV": ("{0}",),
    "BUS_DEFINE_PROPERTY_GET": ("{0}",),
    "BUS_DEFINE_PROPERTY_GET2": ("{0}",),
    "BUS_DEFINE_PROPERTY_GET_GLOBAL": ("{0}",),
    "BUS_DEFINE_PROPERTY_GET_REF": ("{0}",),
    "BUS_DEFINE_PROPERTY_GET_ENUM": ("{0}",),
    "BUS_DEFINE_SET_TRANSIENT": ("bus_set_transient_{0}",),
    "BUS_DEFINE_SET_TRANSIENT_IS_VALID": ("bus_set_transient_{0}",),
    "BUS_DEFINE_SET_TRANSIENT_PARSE": ("bus_set_transient_{0}",),
    "BUS_DEFINE_SET_TRANSIENT_PARSE_PTR": ("bus_set_transient_{0}",),
    "BUS_DEFINE_SET_TRANSIENT_TO_STRING": ("bus_set_transient_{0}",),
    "BUS_DEFINE_SET_TRANSIENT_TO_STRING_ALLOC": ("bus_set_transient_{0}",),
    "BUS_DEFINE_SET_TRANSIENT_STRING_WITH_CHECK": ("bus_set_transient_{0}",),
    "BUS_DEFINE_SET_CGROUP_WEIGHT": ("bus_cgroup_set_{0}",),
    "BUS_DEFINE_SET_CGROUP_LIMIT": ("bus_cgroup_set_{0}",),
    "JSON_DISPATCH_ENUM_DEFINE": ("{0}",),
    "DEFINE_PARSER": ("config_parse_{0}",),
    "DEFINE_CAST": ("{0}",),
    "_DEFINE_ABS_WRAPPER": ("ERRNO_IS_{0}",),
    "DEFINE_ANSI_FUNC": ("ansi_{0}",),
    "DEFINE_ANSI_FUNC_256": ("ansi_{0}",),
    "DEFINE_ANSI_FUNC_UNDERLINE": ("ansi_{0}_underline",),
    "DEFINE_ANSI_FUNC_UNDERLINE_256": ("ansi_{0}_underline",),
}
for _scope in ("DEFINE_STRING_TABLE_LOOKUP", "DEFINE_PRIVATE_STRING_TABLE_LOOKUP"):
    for _suffix, _names in STRING_TABLE.items():
        FUNCTION_MACROS[_scope + _suffix] = _names

IDENT = re.compile(r"[A-Za-z_]\w*")
MACRO_CALL = re.compile(r"\s*(?:static\s+|extern\s+)?([A-Z_][A-Z0-9_]*|_Pragma)\s*\((.*)\)\s*;?\s*\Z", re.S)
ATTRIBUTE = re.compile(r"_\w+_\Z|__attribute__\Z|__\w+__\Z")
NOT_FUNCTIONS = {"if", "for", "while", "switch", "sizeof", "typeof", "return", "defined"}


def split_args(s):
    args, depth, cur = [], 0, []
    for ch in s:
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if ch == "," and depth == 0:
            args.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    args.append("".join(cur).strip())
    return args


def header_function(header):
    """The name of the function a file-level `header {` defines, or None for
    a type or an initialized object."""
    depth = 0
    last_ident = None
    pos = 0
    n = len(header)
    while pos < n:
        ch = header[pos]
        if ch == "(":
            if depth == 0 and last_ident and not ATTRIBUTE.match(last_ident):
                if last_ident in NOT_FUNCTIONS:
                    return None
                return last_ident
            depth += 1
            last_ident = None
        elif ch == ")":
            depth -= 1
        elif ch == "=" and depth == 0:
            return None
        elif depth == 0:
            m = IDENT.match(header, pos)
            if m:
                last_ident = m.group()
                pos = m.end()
                continue
            if not ch.isspace():
                if ch != "*":
                    last_ident = None
        pos += 1
    return None


class CFile:
    """Function definitions of one C file: (name, first line, last line,
    lines of code, kind) with kind "fn" or "macro"."""

    def __init__(self, rel):
        self.rel = rel
        with open(os.path.join(ROOT, rel), encoding="utf-8", errors="replace") as f:
            raw = f.read()
        self.lines = c_clean(raw).split("\n")
        self.functions = []
        self.other_macros = []  # file-level FOO_DEFINE_BAR(...) we do not expand
        self.scan()

    def loc(self, first, last):
        return sum(1 for i in range(first, last + 1) if self.lines[i].strip())

    def scan(self):
        lines = self.lines
        n = len(lines)
        directive = [False] * n
        i = 0
        while i < n:
            if lines[i].lstrip().startswith("#"):
                directive[i] = True
                while lines[i].rstrip().endswith("\\") and i + 1 < n:
                    i += 1
                    directive[i] = True
            i += 1
        i = 0
        start = None  # first line of the header being collected
        header = []
        depth = 0  # parentheses
        while i < n:
            line = lines[i]
            if directive[i]:
                i += 1
                continue
            if start is None:
                if not line or line[0].isspace() or line[0] == "}":
                    i += 1
                    continue
                start, header, depth = i, [], 0
            brace = None
            ended = False
            for k, ch in enumerate(line):
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                elif ch == ";" and depth <= 0:
                    ended = True
                    break
                elif ch == "{" and depth <= 0:
                    brace = k
                    break
            if brace is not None:
                header.append(line[:brace])
                name = header_function("\n".join(header))
                # A body that closes on the line it opens on, or else runs
                # to the next line that starts with a closing brace.
                rest = line[brace:]
                last = i
                if rest.count("{") != rest.count("}"):
                    last = i + 1
                    while last < n and not (lines[last].startswith("}") and not directive[last]):
                        last += 1
                    if last >= n:
                        last = n - 1
                if name:
                    self.functions.append((name, start, last, self.loc(start, last), "fn"))
                start = None
                i = last + 1
                continue
            header.append(line)
            text = "\n".join(header)
            if ended or (depth <= 0 and MACRO_CALL.match(text) and ")" in line):
                m = MACRO_CALL.match(text)
                if m:
                    self.macro(m.group(1), m.group(2), start, i)
                start = None
            i += 1

    def macro(self, name, args, first, last):
        names = FUNCTION_MACROS.get(name)
        if names is None:
            if "DEFINE" in name:
                self.other_macros.append((name, first))
            return
        args = split_args(args)
        for pattern in names:
            try:
                fn = pattern.format(*args)
            except IndexError:
                continue
            if IDENT.fullmatch(fn):
                self.functions.append((fn, first, last, self.loc(first, last), "macro"))


def upstream_functions(files=None):
    """{(file, function): lines}; a name defined twice in a file (under
    different #if branches) is one row with the lines added up."""
    table = {}
    others = {}
    for rel in (scope_files() if files is None else files):
        cf = CFile(rel)
        for name, _, _, loc, _ in cf.functions:
            table[(rel, name)] = table.get((rel, name), 0) + loc
        for name, _ in cf.other_macros:
            others[name] = others.get(name, 0) + 1
    return table, others


def nm_check(build):
    """Compare with the function symbols of the objects of a v263 build."""
    by_source = {}
    for obj in glob.glob(os.path.join(build, "**", "*.c.o"), recursive=True):
        if not re.search(r"/(libbasic\.a|libsystemd-core-263\.a|libsystemd-shared-263\.a|libsystemd_static\.a|systemd\.p|systemd-executor)\.p/|/systemd(-executor)?\.p/", obj):
            continue
        out = subprocess.run(["nm", "-l", "--defined-only", obj], capture_output=True, text=True).stdout
        for line in out.splitlines():
            parts = line.split()
            if len(parts) < 3 or parts[1] not in "Tt":
                continue
            sym = parts[2].split(".")[0]
            by_source.setdefault(obj, set()).add(sym)
    scope = scope_files()
    names_by_file = {rel: {f[0] for f in CFile(rel).functions} for rel in scope}
    all_names = set().union(*names_by_file.values())
    outside = set()
    for h in glob.glob(os.path.join(ROOT, "src", "**", "*.h"), recursive=True):
        rel = os.path.relpath(h, ROOT)
        if rel not in names_by_file:
            outside.update(f[0] for f in CFile(rel).functions)
            for name in re.findall(r"_SD_DEFINE_POINTER_CLEANUP_FUNC\(\w+, (\w+)\)", open(h).read()):
                outside.add(name + "p")
    total = found_same = found_any = found_outside = 0
    missing = {}
    for obj, syms in sorted(by_source.items()):
        base = os.path.basename(obj)[: -len(".o")]
        cands = [rel for rel in scope if rel.replace("/", "_").endswith(base) or rel.split("src/", 1)[1].replace("/", "_") == base]
        if not cands:
            continue
        own = names_by_file[cands[0]]
        for s in syms:
            total += 1
            if s in own:
                found_same += 1
            elif s in all_names:
                found_any += 1
            elif s in outside:
                found_outside += 1
            else:
                missing.setdefault(cands[0], []).append(s)
    print("function symbols in objects of in-scope sources: %d" % total)
    print("  found in the same source file: %d" % found_same)
    print("  found in another in-scope file (inline functions of headers): %d" % found_any)
    print("  inline functions of headers outside the scope (src/systemd, ...): %d" % found_outside)
    print("  not found: %d" % sum(len(v) for v in missing.values()))
    for rel, syms in sorted(missing.items()):
        print("    %s: %s" % (rel, " ".join(sorted(syms))))


def derive_libsystemd_scope(build, extra):
    """The src/libsystemd sources PID 1 needs: start from every object of
    src/core (libsystemd-core, the systemd and systemd-executor
    executables), follow undefined symbols to the objects of libbasic,
    libsystemd-shared and libsystemd that define them, and repeat. The
    libsystemd objects reached are the scope."""
    groups = {
        "core": glob.glob(build + "/src/core/libsystemd-core-*.a.p/*.o")
        + glob.glob(build + "/systemd.p/*.o")
        + glob.glob(build + "/systemd-executor.p/*.o")
        + [o for d in extra for o in glob.glob(d + "/*.o")],
        "basic": glob.glob(build + "/src/basic/libbasic.a.p/*.o"),
        "shared": glob.glob(build + "/src/shared/libsystemd-shared-*.a.p/*.o"),
        "libsystemd": glob.glob(build + "/src/libsystemd/libsystemd_static.a.p/*.o"),
    }
    info, defs = {}, {}
    for group, objs in groups.items():
        for obj in objs:
            defined, undefined = set(), set()
            out = subprocess.run(["nm", "-g", obj], capture_output=True, text=True).stdout
            for line in out.splitlines():
                parts = line.split()
                if len(parts) == 2 and parts[0] == "U":
                    undefined.add(parts[1])
                elif len(parts) == 3:
                    defined.add(parts[2])
            info[obj] = (group, undefined)
            for s in defined:
                defs.setdefault(s, obj)
    if not any("main.c" in o for o in groups["core"]):
        sys.exit("no object for src/core/main.c: build the systemd executable first")
    seen = set(groups["core"])
    work = list(seen)
    while work:
        for s in info[work.pop()][1]:
            target = defs.get(s)
            if target and target not in seen:
                seen.add(target)
                work.append(target)
    sources = []
    for obj in seen:
        if info[obj][0] == "libsystemd":
            directory, _, name = os.path.basename(obj)[: -len(".o")].partition("_")
            sources.append("src/libsystemd/%s/%s" % (directory, name))
    for rel in sources:
        if not os.path.exists(os.path.join(ROOT, rel)):
            sys.exit("no such source: " + rel)
    with open(LIBSYSTEMD_SCOPE, "w") as f:
        f.write("# The src/libsystemd sources PID 1 needs at v263. Written by\n")
        f.write("# tools/progress.py --libsystemd-scope BUILD; see docs/progress.md.\n")
        for rel in sorted(sources):
            f.write(rel + "\n")
    print("%d of %d libsystemd objects, %d of %d libsystemd-shared objects reached" % (
        len(sources), len(groups["libsystemd"]),
        sum(1 for o in seen if info[o][0] == "shared"), len(groups["shared"])))


def objects_of(directory):
    """Every object of a meson target directory. The names of objects built
    from another directory start with `..`, which glob's `*` skips."""
    return sorted(os.path.join(directory, n) for n in os.listdir(directory) if n.endswith(".o")) \
        if os.path.isdir(directory) else []


def derive_public_scope(build):
    """The sources of the public library, libsystemd.so.0: it is linked
    from all of libsystemd_static.a (--whole-archive) and what that needs of
    libbasic.a and libc-wrapper.a, with libsystemd.sym as the version
    script and --gc-sections. Start from the libsystemd objects that define
    a symbol of libsystemd.sym, follow undefined symbols to the objects of
    the three archives that define them, and repeat. The sources of the
    objects reached are the scope."""
    groups = {
        "libsystemd": objects_of(build + "/src/libsystemd/libsystemd_static.a.p"),
        "basic": objects_of(build + "/src/basic/libbasic.a.p"),
        "libc": objects_of(build + "/src/libc/libc-wrapper.a.p"),
    }
    if not groups["libsystemd"] or not groups["basic"]:
        sys.exit("no objects of libsystemd_static.a or libbasic.a in " + build)
    info, defs = {}, {}
    for group, objs in groups.items():
        for obj in objs:
            defined, undefined = set(), set()
            out = subprocess.run(["nm", "-g", obj], capture_output=True, text=True).stdout
            for line in out.splitlines():
                parts = line.split()
                if len(parts) == 2 and parts[0] == "U":
                    undefined.add(parts[1])
                elif len(parts) == 3:
                    defined.add(parts[2])
            info[obj] = (group, undefined)
            for s in defined:
                defs.setdefault(s, obj)
    exported = [name for name, _ in exported_symbols()]
    missing = [name for name in exported if name not in defs or info[defs[name]][0] != "libsystemd"]
    if missing:
        sys.exit("symbols of libsystemd.sym that no libsystemd object defines: " + " ".join(missing))
    seen = {defs[name] for name in exported}
    starts = len(seen)
    work = list(seen)
    while work:
        for s in info[work.pop()][1]:
            target = defs.get(s)
            if target and target not in seen:
                seen.add(target)
                work.append(target)

    def source(obj):
        group = info[obj][0]
        base = os.path.basename(obj)[: -len(".o")]
        if group == "libsystemd":
            directory, _, name = base.partition("_")
            return "src/libsystemd/%s/%s" % (directory, name)
        if base.startswith(".._"):  # ../fundamental/sha256.c
            directory, _, name = base[3:].partition("_")
            return "src/%s/%s" % (directory, name)
        if base.startswith("meson-generated_"):
            return None  # written by the build, not a source of the tree
        return "src/%s/%s" % (group, base)

    sources, generated = [], []
    for obj in seen:
        rel = source(obj)
        if rel is None:
            generated.append(os.path.basename(obj))
        elif not os.path.exists(os.path.join(ROOT, rel)):
            sys.exit("no such source: %s (for %s)" % (rel, obj))
        else:
            sources.append(rel)
    count = lambda g, which: sum(1 for o in which if info[o][0] == g)  # noqa: E731
    with open(PUBLIC_SCOPE, "w") as f:
        f.write("# The sources of the public library libsystemd.so.0 at v263: the scope of\n")
        f.write("# the libsystemd track. Written by tools/progress.py\n")
        f.write("# --public-libsystemd-scope BUILD; see docs/progress.md.\n")
        f.write("#\n")
        f.write("# Method: the library is linked from all of libsystemd_static.a and what\n")
        f.write("# that needs of libbasic.a (which holds the objects of src/basic and\n")
        f.write("# src/fundamental) and libc-wrapper.a (src/libc). Starting from the\n")
        f.write("# libsystemd objects that define one of the %d symbols of\n" % len(exported))
        f.write("# src/libsystemd/libsystemd.sym (%d objects), undefined symbols are\n" % starts)
        f.write("# followed to the objects of the three archives that define them, one\n")
        f.write("# object at a time. Reached: %d of %d objects of libsystemd, %d of %d of\n" % (
            count("libsystemd", seen), len(groups["libsystemd"]), count("basic", seen), len(groups["basic"])))
        f.write("# libbasic, %d of %d of libc-wrapper. Each line is the source of one\n" % (
            count("libc", seen), len(groups["libc"])))
        f.write("# object; an object the build generates has none (%s).\n" % (", ".join(sorted(generated)) or "there is none"))
        f.write("# The scope counts all of src/libsystemd in any case, and with each\n")
        f.write("# source the header of its name.\n")
        for rel in sorted(sources):
            f.write(rel + "\n")
    for g in groups:
        print("%s: %d of %d objects reached" % (g, count(g, seen), len(groups[g])))
    print("start: %d objects define the %d exported symbols; %d sources written" % (starts, len(exported), len(sources)))
    not_reached = sorted(source(o) for o in groups["libsystemd"] if o not in seen)
    if not_reached:
        print("libsystemd objects not reached (in the scope all the same): " + " ".join(not_reached))


# ---------------------------------------------------------------------------
# Rust side: functions, what Verus checks of them, and port annotations.

ITEM_START = {
    "#", "pub", "fn", "spec", "proof", "open", "closed", "uninterp", "exec", "broadcast", "impl", "mod",
    "const", "struct", "enum", "use", "type", "static", "trait", "unsafe", "macro_rules", "}", "extern",
    "verus", "async", "union", "default", "shim",
}
MODIFIERS = {"pub", "unsafe", "async", "open", "closed", "uninterp", "spec", "proof", "exec", "broadcast", "default", "extern"}
SIGNATURE_CLAUSES = {"requires", "ensures", "recommends", "decreases", "returns", "opens_invariants", "no_unwind"}
LOOP_CLAUSES = {"invariant", "invariant_except_break", "ensures", "decreases"}
AFTER_GROUP_CONTINUES = {
    ",", "else", "{", "==", "==>", "<==>", "&&", "||", "&&&", "|||", "!=", "<", ">", "<=", ">=", "+", ".", ")",
    "=~=", "===", "<==", "implies",
} | SIGNATURE_CLAUSES | LOOP_CLAUSES
ESCAPE_ATTRIBUTES = ("external_body", "external", "exec_allows_no_decreases_clause", "assume_specification", "external_fn_specification")
PORT = re.compile(r"//\s*port:\s*(.*)")
OPEN = {"(": ")", "[": "]", "{": "}"}
PUNCT3 = ("&&&", "|||", "==>", "<==", "=~=", "===", "..=", "<<=", ">>=", "...")
PUNCT4 = ("<==>", "=~~=")
PUNCT2 = ("==", "!=", "<=", ">=", "&&", "||", "->", "=>", "::", "..", "+=", "-=", "*=", "/=", "%=", "^=", "&=", "|=", "<<", ">>")


def rust_tokens(src):
    """(text, line) for every token; comments are dropped but // port:
    annotations are returned separately as (line, text). The third list is
    each token as the source has it, since `text` hides what literals say."""
    toks, ports, raw = [], [], []
    i, n, line = 0, len(src), 1
    while i < n:
        c, start = src[i], i
        if c == "\n":
            line += 1
            i += 1
        elif c.isspace():
            i += 1
        elif src.startswith("//", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            m = PORT.match(src[i:j])
            if m:
                ports.append((line, m.group(1).strip()))
            i = j
        elif src.startswith("/*", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/*", j):
                    depth, j = depth + 1, j + 2
                elif src.startswith("*/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            line += src.count("\n", i, j)
            i = j
        elif c == '"' or (c in "br" and re.match(r'b?r#*"|b"', src[i:i + 12])):
            m = re.match(r'(b?)(r?)(#*)"', src[i:i + 12])
            j = i + m.end()
            if m.group(2):
                end = '"' + m.group(3)
                k = src.find(end, j)
                k = n if k < 0 else k + len(end)
            else:
                k = j
                while k < n and src[k] != '"':
                    k += 2 if src[k] == "\\" else 1
                k += 1
            toks.append(('""', line))
            line += src.count("\n", i, k)
            i = k
        elif c == "'" or (c == "b" and src.startswith("b'", i)):
            j = i + (2 if c == "b" else 1)
            if j < n and src[j] == "\\":
                k = src.find("'", j + 2) + 1
                toks.append(("''", line))
                i = k
            elif j + 1 < n and src[j + 1] == "'":
                toks.append(("''", line))
                i = j + 2
            else:
                m = IDENT.match(src, j)
                toks.append(("'" + (m.group() if m else ""), line))
                i = m.end() if m else j
        elif c.isalpha() or c == "_":
            m = IDENT.match(src, i)
            toks.append((m.group(), line))
            i = m.end()
        elif c.isdigit():
            m = re.compile(r"[0-9][0-9a-zA-Z_]*(\.[0-9][0-9a-zA-Z_]*)?").match(src, i)
            toks.append(("0", line))
            i = m.end()
        else:
            for width, table in ((4, PUNCT4), (3, PUNCT3), (2, PUNCT2)):
                if src[i:i + width] in table:
                    toks.append((src[i:i + width], line))
                    i += width
                    break
            else:
                toks.append((c, line))
                i += 1
        if len(toks) > len(raw):
            raw.append(src[start:i])
    return toks, ports, raw


class RustFn:
    def __init__(self):
        self.name = self.mode = self.file = self.module = None
        self.owner = None  # type of the impl block
        self.first = self.end = 0  # token range, attributes included
        self.body = None  # token range of the body, braces included
        self.attrs = ""
        self.in_verus = self.test = self.public = False
        self.ensures = []  # names called in the ensures and returns clauses
        self.solver_asserts = 0  # assert ... by (bit_vector) and the like
        self.signature = set()  # identifiers before the body
        self.has_ensures = False
        self.has_contract = False
        self.assumes = False
        self.ghost = set()  # token indices that are specification or proof
        self.calls = set()

    @property
    def item(self):
        parts = [self.module] + ([self.owner] if self.owner else []) + [self.name]
        return "::".join(parts)

    def checked(self):
        """Whether Verus checks the body: inside verus!, no attribute that
        makes Verus trust or skip it, no assume() or admit()."""
        if not self.in_verus or self.test or self.assumes or self.body is None:
            return False
        return not any(re.search(r"verifier\s*::\s*%s\b" % a, self.attrs) for a in ESCAPE_ATTRIBUTES)

    def level(self, covered, spec_names):
        """0: not checked by Verus. 1: checked, so proved not to panic.
        2: and an independent property of docs/properties/ covers it.
        The second value says whether the postcondition calls a spec fn
        of the crate, the "mirror spec" count."""
        if self.mode != "exec" or self.test:
            return None, False
        if not self.checked():
            return 0, False
        return (2 if self.item in covered else 1), bool(spec_names & set(self.ensures))


class RustFile:
    """The functions and other items of one Rust source file.

    A small recursive scanner over the token list: it knows attributes,
    `verus! { }`, `mod`, `impl`, `trait`, `fn` and the items that end in a
    semicolon or a brace group, and fails on anything else, so that a
    construct it does not know cannot be miscounted silently."""

    def __init__(self, rel, crate, module):
        self.rel, self.crate, self.module = rel, crate, module
        with open(os.path.join(OXIDE, rel), encoding="utf-8") as f:
            self.src = f.read()
        self.toks, self.ports, self.raw = rust_tokens(self.src)
        self.match = self.match_brackets()
        self.fns = []
        self.named = []  # (name, first token, end, impl owner, is a type) of constants and types
        self.items = {}  # first token index -> (kind, path, RustFn or None, is test code)
        self.category = ["decl"] * len(self.toks)
        self.parse(0, len(self.toks), False, False, [], None)

    def fail(self, i, what):
        line = self.toks[i][1] if i < len(self.toks) else "end"
        sys.exit("%s:%s: %s" % (self.rel, line, what))

    def match_brackets(self):
        match, stack = {}, []
        for i, (t, _) in enumerate(self.toks):
            if t in OPEN:
                stack.append(i)
            elif t in (")", "]", "}"):
                if not stack or OPEN[self.toks[stack[-1]][0]] != t:
                    self.fail(i, "unbalanced " + t)
                match[stack.pop()] = i
        if stack:
            self.fail(stack[-1], "unclosed bracket")
        return match

    def t(self, i):
        return self.toks[i][0] if i < len(self.toks) else ""

    def skip_group(self, i):
        return self.match[i] + 1

    def parse(self, i, end, in_verus, test, mods, owner):
        while i < end:
            first = i
            attrs = []
            while self.t(i) == "#":
                j = i + 2 if self.t(i + 1) == "!" else i + 1
                if self.t(j) != "[":
                    self.fail(i, "attribute expected")
                attrs.append(" ".join(x for x, _ in self.toks[j:self.match[j] + 1]))
                i = self.skip_group(j)
            if i >= end:
                break
            attrs = " ".join(attrs)
            item_test = test or bool(re.search(r"cfg \( test \)|\[ test \]", attrs))
            mode, public = "exec", False
            while self.t(i) in MODIFIERS or (self.t(i) == "const" and self.t(i + 1) in ("fn", "unsafe")):
                tok = self.t(i)
                if tok in ("spec", "proof"):
                    mode = tok
                public = public or tok == "pub"
                i += 1
                if tok in ("pub", "spec") and self.t(i) == "(":
                    i = self.skip_group(i)
                if tok == "extern" and self.t(i) == '""':
                    i += 1
            kw = self.t(i)
            name = self.t(i + 1)
            if kw == "fn":
                i = self.function(first, i, attrs, mode, public, in_verus, item_test, mods, owner)
            elif kw == "verus" and self.t(i + 1) == "!" and self.t(i + 2) == "{":
                self.parse(i + 3, self.match[i + 2], True, item_test, mods, owner)
                i = self.skip_group(i + 2)
            elif kw == "{" and self.t(i - 1) == '""':
                # extern "C" { ... }: declarations of C functions.
                self.mark(first, self.skip_group(i), "decl")
                i = self.skip_group(i)
            elif kw == "shim" and self.t(i + 1) == "!" and self.t(i + 2) == "{":
                # One exported C function: `shim! { fn name<'a>(...) -> T { ... } }`.
                self.parse(i + 3, self.match[i + 2], in_verus, item_test, mods, owner)
                i = self.skip_group(i + 2)
            elif kw in ("mod", "impl", "trait"):
                j = i + 1
                while self.t(j) not in ("{", ";"):
                    j = self.skip_group(j) if self.t(j) in OPEN else j + 1
                self.items[first] = (kw, "::".join([self.crate] + self.module + mods + [name]), None, item_test)
                if self.t(j) == ";":
                    i = j + 1
                    continue
                if kw == "mod":
                    self.parse(j + 1, self.match[j], in_verus, item_test, mods + [name], owner)
                else:
                    head = [x for x, _ in self.toks[i + 1:j]]
                    if kw == "impl":
                        if "for" in head:
                            head = head[head.index("for") + 1:]
                        elif head and head[0] == "<":
                            depth = 0
                            for k, x in enumerate(head):
                                depth += (x == "<") - (x == ">")
                                if depth == 0:
                                    head = head[k + 1:]
                                    break
                    names = [x for x in head if IDENT.fullmatch(x) and x not in ("where", "dyn")]
                    self.parse(j + 1, self.match[j], in_verus, item_test, mods, names[0] if names else None)
                if item_test:
                    self.mark(first, self.skip_group(j), "test")
                i = self.skip_group(j)
            elif kw in ("struct", "enum", "union", "macro_rules", "const", "static", "type", "use", "group", "extern"):
                j = i
                braces_end = kw in ("struct", "enum", "union", "macro_rules")
                while True:
                    tok = self.t(j)
                    if tok == ";":
                        j += 1
                        break
                    if tok in OPEN:
                        close = self.skip_group(j)
                        if tok == "{" and braces_end:
                            j = close
                            break
                        j = close
                    elif j >= end:
                        self.fail(i, "item does not end")
                    else:
                        j += 1
                if kw == "macro_rules":
                    name = self.t(i + 2)
                if kw in ("const", "static") and name == "mut":
                    name = self.t(i + 2)
                self.items[first] = (kw, "::".join([self.crate] + self.module + mods + [name]), None, item_test)
                if kw in ("struct", "enum", "union", "const", "static", "type") and not item_test and name != "_":
                    self.named.append((name, first, j, owner, kw not in ("const", "static")))
                ghost = (mode != "exec" or kw == "group" or (kw == "use" and "broadcast" in [x for x, _ in self.toks[first:i]]))
                self.mark(first, j, "test" if item_test else "spec" if ghost else "decl")
                i = j
            else:
                self.fail(i, "unknown item starting with `%s`" % kw)

    def mark(self, a, b, category):
        for k in range(a, b):
            self.category[k] = category

    def function(self, first, i, attrs, mode, public, in_verus, test, mods, owner):
        f = RustFn()
        f.name, f.mode, f.attrs, f.public = self.t(i + 1), mode, attrs, public
        f.file, f.in_verus, f.test, f.owner = self.rel, in_verus, test, owner
        f.module = "::".join([self.crate] + self.module + mods)
        f.first = first
        j = i + 2
        clause = None  # index of the first specification clause
        ensures_from = None
        ensures = []
        while True:
            tok = self.t(j)
            if tok == ";":
                f.end = j + 1
                break
            if tok in SIGNATURE_CLAUSES and self.t(j - 1) != ".":
                clause = j if clause is None else clause
                f.has_contract = f.has_contract or tok in ("requires", "ensures", "returns")
                if ensures_from is not None:
                    ensures.append((ensures_from, j))
                    ensures_from = None
                if tok in ("ensures", "returns"):
                    ensures_from = j + 1
                    f.has_ensures = True
                j += 1
            elif tok == "{":
                close = self.skip_group(j)
                if self.t(close) in ITEM_START or close >= len(self.toks):
                    f.body = (j, close)
                    f.end = close
                    if ensures_from is not None:
                        ensures.append((ensures_from, j))
                    break
                j = close
            elif tok in OPEN:
                j = self.skip_group(j)
            elif j >= len(self.toks):
                self.fail(i, "function does not end")
            else:
                j += 1
        for a, b in ensures:
            f.ensures += [self.t(k) for k in range(a, b) if IDENT.fullmatch(self.t(k)) and self.t(k + 1) == "("]
        if clause is not None and f.body:
            f.ghost.update(range(clause, f.body[0]))
        f.signature = {self.t(k) for k in range(i, f.body[0] if f.body else f.end) if IDENT.fullmatch(self.t(k))}
        if f.body:
            a, b = f.body
            f.assumes = any(self.t(k) in ("assume", "admit") and self.t(k + 1) == "(" and self.t(k - 1) != "."
                            for k in range(a, b))
            f.calls = {x for x, _ in self.toks[a:b] if IDENT.fullmatch(x)}
            if mode == "exec" and in_verus:
                self.ghost_code(f)
            if in_verus:
                f.solver_asserts = sum(1 for k in range(a, b) if self.t(k) == "by" and self.t(k + 1) == "("
                                       and self.t(k + 2) in ("bit_vector", "nonlinear_arith", "compute", "compute_only"))
        if test:
            category = "test"
        elif mode != "exec":
            category = "spec"
        else:
            category = "exec"
        for k in range(f.first, f.end):
            self.category[k] = "spec" if (k in f.ghost and category == "exec") else category
        self.items[first] = ("fn", f.item, f, test)
        self.fns.append(f)
        return f.end

    def statement_end(self, j):
        """End of the assert, assume or let statement that starts at j."""
        by = False
        while True:
            tok = self.t(j)
            if tok == ";":
                return j + 1
            if tok == "by":
                by = True
            if tok in OPEN:
                close = self.skip_group(j)
                if tok == "{" and by:
                    return close + 1 if self.t(close) == ";" else close
                j = close
            elif tok in (")", "]", "}", ""):
                self.fail(j, "statement does not end")
            else:
                j += 1

    def ghost_code(self, f):
        """Mark the tokens of an exec function's body that are proof or
        specification: proof blocks, assertions, ghost variables, loop
        invariants."""
        a, b = f.body
        j = a + 1
        while j < b - 1:
            tok, prev = self.t(j), self.t(j - 1)
            stop = None
            if tok == "proof" and self.t(j + 1) == "{":
                stop = self.skip_group(j + 1)
            elif tok in ("assert", "assume") and prev != "." and self.t(j + 1) in ("(", "forall"):
                stop = self.statement_end(j)
                f.assumes = f.assumes or tok == "assume"
            elif tok == "admit" and self.t(j + 1) == "(":
                f.assumes = True
            elif tok == "let" and self.t(j + 1) in ("ghost", "tracked"):
                stop = self.statement_end(j)
            elif tok == "broadcast" and self.t(j + 1) == "use":
                stop = self.statement_end(j)
            elif tok in LOOP_CLAUSES and prev not in (".", "::", "fn", "let") and self.t(j + 1) not in ("(", ":", "=", ".", ",", ")", ";"):
                k = j + 1
                while True:
                    x = self.t(k)
                    if x == "{":
                        close = self.skip_group(k)
                        if self.t(k - 1) == "," or self.t(close) not in AFTER_GROUP_CONTINUES:
                            stop = k
                            break
                        k = close
                    elif x in OPEN:
                        k = self.skip_group(k)
                    elif x in (")", "]", "}", ";", ""):
                        self.fail(j, "loop clause without a loop body")
                    else:
                        k += 1
            if stop is None:
                j += 1
            else:
                f.ghost.update(range(j, stop))
                j = stop

    def line_categories(self):
        """{line: category} with category one of test, spec, decl, or the
        RustFn of an executable function."""
        owner = {}
        for f in self.fns:
            if f.mode == "exec" and not f.test:
                for k in range(f.first, f.end):
                    if k not in f.ghost:
                        owner[k] = f
        lines = {}
        rank = {"decl": 0, "spec": 1, "test": 2}
        for k, (_, line) in enumerate(self.toks):
            new = owner.get(k) or self.category[k]
            if new == "exec":
                new = "spec"  # cannot happen: exec tokens have an owner
            old = lines.get(line)
            if old is None or isinstance(new, RustFn) or (not isinstance(old, RustFn) and rank[new] > rank[old]):
                lines[line] = new
        return lines


def rust_files():
    files = []
    for crate_dir in sorted(glob.glob(os.path.join(OXIDE, "crates", "*"))):
        crate = os.path.basename(crate_dir).replace("-", "_")
        src = os.path.join(crate_dir, "src")
        for path in sorted(glob.glob(os.path.join(src, "**", "*.rs"), recursive=True)):
            parts = os.path.relpath(path, src)[:-3].split(os.sep)
            if parts[-1] in ("lib", "main", "mod"):
                parts = parts[:-1]
            files.append(RustFile(os.path.relpath(path, OXIDE), crate, parts))
    return files


STATUSES = ("proved", "stated", "wanted", "contradicted", "trusted")
NOT_RECORDED = "not recorded"
HISTORY_FROM = "2026-12-19"  # before the first property; the gate workflow fetches from here
NOTHING = "-"  # a wanted row has nothing to inspect
INSPECTED = re.compile(r"(\d{4}-\d\d-\d\d \d\d:\d\dZ) ([0-9a-f]{12})\Z")


def row_cells(line):
    """The cells of a line of a Markdown table."""
    return [c.strip() for c in re.split(r"(?<!\\)\|", line)[1:-1]] if line.startswith("|") else []


def is_row(cells):
    """Whether the cells are a row, not the head of a table."""
    return bool(cells) and cells[4:5] != ["Status"] and not all(set(c) <= set("-: ") for c in cells)


def properties(files):
    """The rows of docs/properties/<module>.md, the functions their proved
    rows cover, and what is wrong with them.

    A row is `| property | source | proved by | covers | status | inspected |`
    (the last cell may be missing, see fill_inspections()) with item paths in backticks, relative to the crate that has the module the
    file is named after (module names are unique across the crates, which
    this checks); a path can also start with a crate's name. "Proved
    by" names proof functions and executable functions (for a property that
    is in the function's own ensures clause). A proved row is accepted when
    each of them is checked by Verus, and each covered function either is
    one of them or has a postcondition built on a spec fn that one of the
    proof functions talks about. A trusted row is the opposite of a proof:
    it names a function with a contract that Verus takes on trust
    (`external_body`), so that what the proofs lean on is listed."""
    by_item = {}
    for rf in files:
        for f in rf.fns:
            if not f.test:
                by_item.setdefault(f.item, f)
    spec_calls = {}
    for f in by_item.values():
        if f.mode == "spec":
            spec_calls.setdefault(f.name, set()).update(f.calls)

    def closure(names):
        seen, work = set(), [n for n in names if n in spec_calls]
        while work:
            n = work.pop()
            if n not in seen:
                seen.add(n)
                work.extend(m for m in spec_calls[n] if m in spec_calls)
        return seen

    rows, errors, covered = [], [], set()
    count = {}
    modules = {}
    for rf in files:
        if rf.module:
            modules.setdefault("::".join(rf.module), set()).add(rf.crate)
    crates = {rf.crate for rf in files}
    try:
        names = sorted(n for n in os.listdir(PROPERTIES) if n.endswith(".md") and n != "README.md")
    except FileNotFoundError:
        return rows, covered, ["docs/properties/ is missing"]
    text = []
    for n in names:
        if n[:-3] not in modules:
            errors.append("docs/properties/%s: no module `%s` in any crate" % (n, n[:-3]))
        elif len(modules[n[:-3]]) > 1:
            errors.append("docs/properties/%s: more than one crate has a module `%s`: %s"
                          % (n, n[:-3], ", ".join(sorted(modules[n[:-3]]))))
        with open(os.path.join(PROPERTIES, n), encoding="utf-8") as f:
            text += [(n, k, line) for k, line in enumerate(f.read().split("\n"), 1)]
    for name, number, line in text:
        section = name[:-3]
        cells = row_cells(line)
        if not is_row(cells):
            continue
        count[section] = count.get(section, 0) + 1
        where = "docs/properties/%s:%d" % (name, number)
        if len(cells) not in (5, 6):
            errors.append("%s: a row has six cells: property, source, proved by, covers, status, inspected" % where)
            continue
        status = cells[4]
        if status not in STATUSES:
            errors.append("%s: status `%s` is not one of %s" % (where, status, ", ".join(STATUSES)))
            continue
        if not cells[1]:
            errors.append("%s: no source: a man page and section, or `code only`" % where)
        provers, covers = [], []
        for cell, out in ((cells[2], provers), (cells[3], covers)):
            for name in re.findall(r"`([^`]+)`", cell):
                if name.split("::")[0] in crates:
                    f = by_item.get(name)
                else:
                    f = None
                    for crate in sorted(modules.get(section, ())):
                        f = f or by_item.get(crate + "::" + name)
                if f is None or not f.in_verus:
                    errors.append("%s: no `%s` inside verus!" % (where, name))
                else:
                    out.append(f)
        inspected = cells[5] if len(cells) == 6 else NOTHING if status == "wanted" else NOT_RECORDED
        if status == "wanted":
            if inspected != NOTHING:
                errors.append("%s: there is nothing to inspect in a wanted property: run tools/progress.py --write" % where)
        elif inspected != NOT_RECORDED and not valid_inspection(inspected):
            errors.append("%s: `%s` is not an inspection: put `not recorded` there, and record one with --inspected"
                          % (where, inspected))
        rows.append({"section": section, "text": cells[0], "documented": not cells[1].startswith("code only"),
                     "status": status, "cells": cells[:5], "inspected": inspected, "number": count[section],
                     "line": number, "fns": provers + [f for f in covers if f not in provers]})
        for f in provers:
            if f.mode == "spec":
                errors.append("%s: `%s` is a spec fn, it proves nothing" % (where, f.name))
        for f in covers:
            if f.mode != "exec":
                errors.append("%s: `%s` is not an executable function" % (where, f.name))
        if status in ("wanted", "contradicted"):
            if provers:
                errors.append("%s: a %s property has no proof" % (where, status))
            continue
        if status == "trusted":
            if provers:
                errors.append("%s: a trusted property has no proof" % where)
            if not covers:
                errors.append("%s: a trusted property names the function that is trusted" % where)
            for f in covers:
                if f.checked() or not f.has_contract:
                    errors.append("%s: `%s` is not a function with a contract that Verus takes on trust" % (where, f.name))
            continue
        if not provers or not covers:
            errors.append("%s: a %s property names what proves it and what it covers" % (where, status))
            continue
        if status == "stated":
            continue
        ok = True
        for f in provers:
            if not f.checked():
                errors.append("%s: `%s` is not checked by Verus (assume, admit or external)" % (where, f.name))
                ok = False
            elif not f.has_ensures:
                errors.append("%s: `%s` has no ensures clause" % (where, f.name))
                ok = False
        talked_about = set()
        for f in provers:
            if f.mode == "proof":
                talked_about |= f.signature & set(spec_calls)
        for f in covers:
            if f in provers:
                continue
            if not f.checked():
                errors.append("%s: `%s` is not checked by Verus" % (where, f.name))
                ok = False
            elif not closure(f.ensures) & talked_about:
                errors.append("%s: nothing under \"proved by\" talks about a spec fn in the ensures of `%s`" % (where, f.name))
                ok = False
        if ok:
            covered.update(f.item for f in covers)
    return rows, covered, errors


# ---------------------------------------------------------------------------
# Inspections: who read a property against the C and its source, and when.
# docs/properties/README.md says what counts as one.


def valid_inspection(cell):
    m = INSPECTED.match(cell)
    if not m:
        return False
    try:
        datetime.datetime.strptime(m.group(1), "%Y-%m-%d %H:%MZ")
    except ValueError:
        return False
    return True


def reading_list(files, rows):
    """For each row, what its inspection is about: the functions it names,
    and every spec fn, constant and type of our crates that these use,
    followed through each other. A list of (path, "file:line", source text
    without comments and layout) in a fixed order.

    There is no name resolution here. A name means the items of the module
    it stands in, or else those of the crate, or else those of the crates
    that this one names. A type brings the spec fns and associated types of
    its impls along, since `x@`, `==` and a type invariant do not name them."""
    by_file = {rf.rel: rf for rf in files}
    defs, members, uses = {}, {}, {}
    for rf in files:
        uses.setdefault(rf.crate, set()).update(t for t, _ in rf.toks)

    def entry(rf, path, first, end, owner):
        names = {t for t, _ in rf.toks[first:end] if IDENT.fullmatch(t)} | ({owner} if owner else set())
        return rf, (path, "%s:%d" % (rf.rel, rf.toks[first][1]), " ".join(rf.raw[first:end])), names

    for rf in files:
        for f in rf.fns:
            if f.mode == "spec" and not f.test:
                e = entry(rf, f.item, f.first, f.end, f.owner)
                defs.setdefault(f.name, []).append(e)
                if f.owner:
                    members.setdefault(f.owner, []).append(e)
        for name, first, end, owner, is_type in rf.named:
            path = "::".join([rf.crate] + rf.module + ([owner] if owner else []) + [name])
            e = entry(rf, path, first, end, owner)
            if owner:
                members.setdefault(owner, []).append(e)
            if not (owner and is_type):
                defs.setdefault(name, []).append(e)

    def meant(table, name, rf):
        found = table.get(name, [])
        for near in ([e for e in found if e[0] is rf], [e for e in found if e[0].crate == rf.crate]):
            if near:
                return near
        return [e for e in found if e[0].crate in uses[rf.crate]]

    out = []
    for r in rows:
        found, work, seen = set(), [], set()
        for f in r["fns"]:
            rf, item, names = entry(by_file[f.file], f.item, f.first, f.end, f.owner)
            found.add(item)
            work += [(rf, name) for name in names]
        while work:
            rf, name = work.pop()
            if (rf.rel, name) in seen:
                continue
            seen.add((rf.rel, name))
            entries = meant(defs, name, rf)
            for e in list(entries):
                entries = entries + meant(members, name, e[0])
            # The impls of a type that is not ours (`impl Safe for bool`).
            for where, item, names in entries or [e for e in members.get(name, []) if e[0] is rf]:
                if item not in found:
                    found.add(item)
                    work += [(where, n) for n in names]
        out.append(sorted(found))
    return out


def fingerprint(row, items):
    """What was inspected, in 12 digits: the row's five cells and the source
    text of its reading list. Where the code sits does not matter."""
    parts = [" ".join(c.split()) for c in row["cells"]]
    parts += sorted("%s\t%s" % (path, text) for path, _, text in items)
    return hashlib.sha256("\n".join(parts).encode()).hexdigest()[:12]


def git(*args):
    """The output, or None where git fails or is not there. In a container
    the tree can belong to another user, which git refuses by itself."""
    try:
        p = subprocess.run(["git", "-c", "safe.directory=" + ROOT, "-C", OXIDE, *args],
                           capture_output=True, text=True, errors="replace")
    except OSError:
        return None
    return p.stdout if p.returncode == 0 else None


class Commit:
    def __init__(self, head):
        self.full, self.date, self.author, self.email, credit = head.split("\t")
        self.id = self.full[:10]
        self.credit = [re.sub(r"\s*<[^>]*>", "", c).strip() for c in credit.split("|") if c.strip()]

    def who(self):
        if self.credit:
            return ", ".join(self.credit)
        return self.author + (" (no credit line)" if self.anonymous() else "")

    def anonymous(self):
        """An agent's commit that does not say which model made it."""
        return not self.credit and self.email == "noreply@anthropic.com"


def table_history():
    """({inspection: the commit that recorded it}, {the five cells of a row:
    the last commit that wrote them}), from the history of the tables, or
    None where git cannot read it."""
    recorded, written = {}, {}
    out = git("log", "--reverse", "--topo-order", "-c", "-p", "-U0", "--no-color", "--no-ext-diff", "--since=" + HISTORY_FROM,
              "--format=commit\t%H\t%aI\t%an\t%ae\t%(trailers:key=Co-Authored-By,valueonly,separator=|)",
              "--", "docs/properties", "docs/properties.md")
    if out is None:
        return None
    # The oldest commits of a shallow clone look as if they wrote everything.
    try:
        with open((git("rev-parse", "--path-format=absolute", "--git-path", "shallow") or "").strip()) as f:
            cut_off = set(f.read().split())
    except OSError:
        cut_off = set()
    for block in re.split(r"^commit\t", out, flags=re.M)[1:]:
        head, _, diff = block.partition("\n")
        commit = Commit(head)
        if commit.full in cut_off:
            continue
        parents, added, removed = 1, [], set()
        for line in diff.split("\n"):
            if line.startswith("@@"):
                parents = len(line) - len(line.lstrip("@")) - 1
                continue
            marks, cells = line[:parents], row_cells(line[parents:])
            if len(cells) not in (5, 6) or not is_row(cells):
                continue
            if set(marks) == {"+"}:  # a merge has a mark for each parent
                added.append(cells)
            elif "-" in marks:
                removed.add(tuple(cells[:5]))
        for cells in added:
            if tuple(cells[:5]) not in removed:  # else it moved, or only its inspection changed
                written[tuple(cells[:5])] = commit
            if len(cells) == 6 and INSPECTED.match(cells[5]):
                recorded.setdefault(cells[5], commit)
    return recorded, written


def inspection_problems(files, rows):
    """(errors, notes) about the recorded inspections: a commit that records
    one has to say who made it, and one of an older text is out of date."""
    rows = [r for r in rows if INSPECTED.match(r["inspected"])]
    if not rows:
        return [], []
    errors, notes, unknown, stale = [], [], 0, []
    history = table_history()
    recorded = history[0] if history else {}
    for r, items in zip(rows, reading_list(files, rows)):
        commit = recorded.get(r["inspected"])
        if commit is None:
            unknown += 1
        elif commit.anonymous():
            errors.append("docs/properties/%s.md:%d: the commit that recorded this inspection, %s, has no Co-Authored-By "
                          "line naming the model: record it again in a commit that has one" % (r["section"], r["line"], commit.id))
        if INSPECTED.match(r["inspected"]).group(2) != fingerprint(r, items):
            stale.append("%s %d" % (r["section"], r["number"]))
    if history is None:
        notes.append("git cannot read the history here, so who recorded the %d inspections was not checked" % len(rows))
    elif unknown:
        notes.append("%d inspections are not committed yet, or are older than this clone's history" % unknown)
    if stale:
        notes.append("%d inspections are out of date, the row or its code changed since: %s" % (len(stale), ", ".join(stale)))
    return errors, notes


def inspections(argv):
    """tools/progress.py --inspections [MODULE [ROW...]]"""
    files = rust_files()
    rows = [r for r in properties(files)[0] if not argv or r["section"] == argv[0]]
    if len(argv) > 1:
        rows = [r for r in rows if str(r["number"]) in argv[1:]]
    if not rows or (len(argv) > 1 and len(rows) != len(set(argv[1:]))):
        print("error: no such module or row in docs/properties/", file=sys.stderr)
        return 1
    recorded, written = table_history() or ({}, {})
    tally = {}
    for r, items in zip(rows, reading_list(files, rows)):
        m = INSPECTED.match(r["inspected"])
        if m:
            state = "current" if m.group(2) == fingerprint(r, items) else "out of date"
            commit = recorded.get(r["inspected"])
            said = "%s, %s by %s" % (state, m.group(1), "%s in %s" % (commit.who(), commit.id) if commit else "a commit not found")
        else:
            state = said = NOT_RECORDED if r["inspected"] == NOT_RECORDED else "nothing to inspect"
        tally[state] = tally.get(state, 0) + 1
        commit = written.get(tuple(r["cells"]))
        print("%s %d (%s): %s" % (r["section"], r["number"], r["status"], r["text"]))
        print("    inspected: %s" % said)
        print("    row last written: %s" % ("%s by %s in %s" % (commit.date[:10], commit.who(), commit.id) if commit else "not found"))
        if len(argv) > 1:
            print("    source: %s" % r["cells"][1])
            for path, where, _ in items:
                print("    read: %s (%s)" % (path, where))
    print("%d rows: %s" % (len(rows), ", ".join("%d %s" % (n, state) for state, n in sorted(tally.items()))))
    if git("rev-parse", "--is-shallow-repository") != "false\n":
        print("note: this clone does not have the whole history, so some commits may be missing above")
    return 0


def fill_inspections():
    """Give every table the column `Inspected`, and every row without a
    usable cell in it `not recorded`, or `-` where there is nothing to
    inspect."""
    for n in sorted(os.listdir(PROPERTIES)):
        if not n.endswith(".md") or n == "README.md":
            continue
        path = os.path.join(PROPERTIES, n)
        with open(path, encoding="utf-8") as f:
            old = f.read()
        lines = old.split("\n")
        for i, line in enumerate(lines):
            cells = row_cells(line)
            if len(cells) not in (5, 6):
                continue
            if cells[4] == "Status":
                new = "Inspected"
            elif not is_row(cells):
                lines[i] = line if len(cells) == 6 else line.rstrip() + "---|"
                continue
            elif cells[4] == "wanted":
                new = NOTHING
            elif len(cells) == 6 and cells[5] not in ("", NOTHING):
                continue
            else:
                new = NOT_RECORDED
            lines[i] = set_inspected(line, new)
        if lines != old.split("\n"):
            with open(path, "w", encoding="utf-8") as f:
                f.write("\n".join(lines))


def set_inspected(line, cell):
    """The line of a table with this sixth cell; the others stay as they are."""
    bars = [m.start() for m in re.finditer(r"(?<!\\)\|", line)]
    return "%s| %s |" % (line[:bars[5]], cell)


def record(argv):
    """tools/progress.py --inspected MODULE ROW..."""
    section, numbers = argv[0], set(argv[1:])
    files = rust_files()
    all_rows, _, errors = properties(files)
    for e in errors:
        print("error: " + e, file=sys.stderr)
    if errors:
        return 1
    rows = [r for r in all_rows if r["section"] == section and str(r["number"]) in numbers]
    if len(rows) != len(numbers):
        print("error: docs/properties/%s.md does not have all of these rows" % section, file=sys.stderr)
        return 1
    if any(r["status"] == "wanted" for r in rows):
        print("error: a wanted property has nothing to inspect", file=sys.stderr)
        return 1
    fill_inspections()
    path = os.path.join(PROPERTIES, section + ".md")
    with open(path, encoding="utf-8") as f:
        lines = f.read().split("\n")
    now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%MZ")
    for r, items in zip(rows, reading_list(files, rows)):
        if r["inspected"] == "%s %s" % (now, fingerprint(r, items)):
            print("error: %s %d was recorded in this same minute: run this again in the next one" % (section, r["number"]),
                  file=sys.stderr)
            return 1
        lines[r["line"] - 1] = set_inspected(lines[r["line"] - 1], "%s %s" % (now, fingerprint(r, items)))
        print("%s %d: inspected %s" % (section, r["number"], now))
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))
    print("Commit this yourself, in a commit whose Co-Authored-By line names the model that did the reading.")
    return 0


def property_index(rows):
    """The index table of docs/properties/README.md."""
    out = ["| Module | proved | stated | wanted | contradicted | trusted |", "|---|---|---|---|---|---|"]
    total = dict.fromkeys(STATUSES, 0)
    for section in sorted({r["section"] for r in rows}):
        n = {st: sum(1 for r in rows if r["section"] == section and r["status"] == st) for st in STATUSES}
        for st in STATUSES:
            total[st] += n[st]
        out.append("| [%s](%s.md) | %s |" % (section, section, " | ".join(str(n[st]) for st in STATUSES)))
    out.append("| all | %s |" % " | ".join(str(total[st]) for st in STATUSES))
    return out


def index_parts():
    """docs/properties/README.md as (before, index lines, after), or None."""
    try:
        with open(os.path.join(PROPERTIES, "README.md"), encoding="utf-8") as f:
            lines = f.read().split("\n")
        a, b = lines.index(INDEX_BEGIN), lines.index(INDEX_END)
    except (FileNotFoundError, ValueError):
        return None
    return lines[:a + 1], lines[a + 1:b], lines[b:]


def verified(files, covered, only=None):
    """Line counts for the "verified" metric, of all the files or of the
    files `only` among them."""
    spec_names = {f.name for rf in files for f in rf.fns if f.mode == "spec" and not f.test}
    if only is not None:
        files = only
    count = {"exec": 0, "panic_free": 0, "property": 0, "mirror": 0, "in_verus_unchecked": 0, "outside_verus": 0,
             "spec_proof": 0, "declarations": 0, "test": 0}
    per_fn = {}
    for rf in files:
        for line, cat in rf.line_categories().items():
            if isinstance(cat, RustFn):
                level, mirror = cat.level(covered, spec_names)
                per_fn[cat] = per_fn.get(cat, 0) + 1
                count["exec"] += 1
                if level >= 1:
                    count["panic_free"] += 1
                if level == 2:
                    count["property"] += 1
                if mirror:
                    count["mirror"] += 1
                if level == 0:
                    count["in_verus_unchecked" if cat.in_verus else "outside_verus"] += 1
            else:
                count[{"spec": "spec_proof", "decl": "declarations", "test": "test"}[cat]] += 1
    fns = [f for rf in files for f in rf.fns if not f.test]
    execs = [f.level(covered, spec_names) for f in fns if f.mode == "exec"]
    count["functions"] = {
        "exec": len(execs),
        "panic_free": sum(1 for level, _ in execs if level >= 1),
        "property": sum(1 for level, _ in execs if level == 2),
        "mirror": sum(1 for _, mirror in execs if mirror),
        "spec": sum(1 for f in fns if f.mode == "spec"),
        "proof": sum(1 for f in fns if f.mode == "proof"),
    }
    return count, per_fn, spec_names


# ---------------------------------------------------------------------------
# Port annotations and the port map.

DIFFERENTIAL = re.compile(r"(_differential|_upstream)\Z")


class Annotation:
    def __init__(self, rf, line, text):
        self.where = "%s:%d" % (rf.rel, line)
        self.crate = rf.crate
        self.error = None
        self.item = self.name = None
        self.partial = False
        self.test = None
        words = text.split()
        if len(words) < 2:
            self.error = "expected `// port: FILE FUNCTION [partial] [tested=TEST]`"
            self.file = self.function = ""
            return
        self.file, self.function = words[0], words[1]
        for w in words[2:]:
            if w == "partial":
                self.partial = True
            elif w.startswith("tested=") and len(w) > 7:
                self.test = w[7:]
            else:
                self.error = "unknown word `%s`" % w
        if self.partial and self.test:
            self.error = "`partial` and `tested=` exclude each other"


def annotations(files):
    out = []
    for rf in files:
        starts = sorted(rf.items)
        first_line = [rf.toks[k][1] for k in starts]
        token_lines = [line for _, line in rf.toks]
        source_lines = rf.src.split("\n")
        for line, text in rf.ports:
            a = Annotation(rf, line, text)
            out.append(a)
            # The next token after the comment has to start an item.
            k = bisect.bisect_right(token_lines, line)
            pos = bisect.bisect_left(starts, k)
            if k >= len(rf.toks) or pos >= len(starts) or starts[pos] != k or line in token_lines \
                    or any(not text.strip() for text in source_lines[line:token_lines[k] - 1]):
                a.error = a.error or "not directly above an item"
                continue
            kind, path, fn, test = rf.items[k]
            if test:
                a.error = a.error or "on test code"
            a.item, a.name = path, path.rsplit("::", 1)[1]
    return out


def reached_names(files, crate, test):
    """Identifiers reachable from a test file: those it mentions, and those
    in the bodies of the crate's functions with a reached name. By name
    only, so it is a floor under the `tested=` claim, not a proof of it."""
    crate_dir = os.path.join(OXIDE, "crates", crate.replace("_", "-"), "tests")
    path = os.path.join(crate_dir, test + ".rs")
    if not os.path.exists(path):
        # A crate of primitives is compared through the tests of the crates
        # built on it: the test of that name in any crate.
        found = sorted(glob.glob(os.path.join(OXIDE, "crates", "*", "tests", test + ".rs")))
        if len(found) == 1:
            path, crate_dir = found[0], os.path.dirname(found[0])
    if not DIFFERENTIAL.search(test) or not os.path.exists(path):
        return None
    with open(path, encoding="utf-8") as f:
        src = f.read()
    if "SD_ORACLE_" not in src and not test.endswith("_upstream"):
        return None
    common = os.path.join(crate_dir, "common", "mod.rs")
    if re.search(r"^mod common;", src, re.M) and os.path.exists(common):
        with open(common, encoding="utf-8") as f:
            src += f.read()
    names = {t for t, _ in rust_tokens(src)[0] if IDENT.fullmatch(t)}
    by_name = {}
    for rf in files:
        for f in rf.fns:
            if not f.test:
                by_name.setdefault(f.name, []).append(f)
    work = [n for n in names if n in by_name]
    while work:
        for f in by_name[work.pop()]:
            for n in f.calls - names:
                names.add(n)
                if n in by_name:
                    work.append(n)
    return names


def port_map(files, table):
    """Rows of the port map and the list of problems with the annotations."""
    errors = []
    by_function = {}
    reach = {}
    swapped, guarded = swapped_functions()
    seen = set()
    for a in annotations(files):
        if not a.error and (a.file, a.function) not in table:
            a.error = "no function `%s` in %s" % (a.function, a.file) if any(f == a.file for f, _ in table) \
                else "%s is not an in-scope upstream file" % a.file
        if not a.error and a.test:
            key = (a.crate, a.test)
            if key not in reach:
                reach[key] = reached_names(files, *key)
            if reach[key] is None:
                a.error = "tests/%s.rs is not a differential test of this crate" % a.test
            elif a.name not in reach[key]:
                a.error = "tests/%s.rs does not reach `%s`" % (a.test, a.name)
        if a.error:
            errors.append("%s: %s" % (a.where, a.error))
        else:
            by_function.setdefault((a.file, a.function), []).append(a)
    rows = []
    for (file, function), lines in sorted(table.items()):
        notes = by_function.get((file, function), [])
        full = [a for a in notes if not a.partial]
        tests = sorted({a.test for a in full if a.test})
        status = "tested" if tests else "ported" if full else "partial" if notes else "not-started"
        if function in swapped and file in guarded and function in guarded[file]:
            seen.add(function)
            if status in ("tested", "ported"):
                status = "swapped"
            else:
                errors.append("%s is exported by sd-oxide-ffi but %s has no full port annotation" % (function, file))
        items = sorted({a.item for a in (full or notes)})
        rows.append((file, function, lines, status, ",".join(items), ",".join(tests)))
    for name in sorted(swapped - seen):
        errors.append("sd-oxide-ffi exports `%s`, but no in-scope C function of that name is inside #ifndef SD_OXIDE" % name)
    for file, names in sorted(guarded.items()):
        for name in sorted(names - swapped):
            if (file, name) in table:
                errors.append("%s: `%s` is compiled out with SD_OXIDE but sd-oxide-ffi does not export it" % (file, name))
    return rows, errors


def swapped_functions():
    """The one place that says which functions are swapped, for both scopes.
    What the build with -Dsd-oxide=true takes from Rust, read from both
    sides: the functions that crates/sd-oxide-ffi and crates/libsystemd
    export (one per `shim!`, as tools/ffi-symbols.sh and
    tools/libsystemd-symbols.sh --public list them for the linker, the
    latter with those of variadic.c), and per upstream
    file the functions defined between `#ifndef SD_OXIDE` and its `#endif`.
    A function is swapped when it is in both; port_map() reports the rest."""
    exported = set()
    for crate in ("sd-oxide-ffi", "libsystemd"):
        for path in sorted(glob.glob(os.path.join(OXIDE, "crates", crate, "src", "*.rs"))):
            with open(path, encoding="utf-8") as f:
                inside = False
                for line in f:
                    if line.startswith("shim! {"):
                        inside = True
                    elif inside:
                        m = re.match(r"    fn ([a-z0-9_]+)<", line)
                        if m:
                            # sd_oxide_*: between the crate and its variadic.c.
                            if not m.group(1).startswith("sd_oxide_"):
                                exported.add(m.group(1))
                            inside = False
    # The printf-style functions of the library are C in front of Rust.
    with open(os.path.join(OXIDE, "crates", "libsystemd", "src", "variadic.c"), encoding="utf-8") as f:
        exported.update(re.findall(r"^_public_ [^\n(]*?\b([a-z0-9_]+)\(", f.read(), re.M))
    guarded = {}
    for file in all_scope_files():
        with open(os.path.join(ROOT, file), encoding="utf-8", errors="replace") as f:
            text = f.read()
        if "#ifndef SD_OXIDE" not in text:
            continue
        for block in re.findall(r"^#ifndef SD_OXIDE\b.*?^#endif /\* SD_OXIDE \*/", text, re.S | re.M):
            for m in re.finditer(r"^(?!(?:_printf_\([^)]*\) )?static\b)[A-Za-z_][^\n;{}#]*?\b([a-z_0-9]+)\(", block, re.M):
                guarded.setdefault(file, set()).add(m.group(1))
    return exported, guarded


def port_maps(files):
    """The rows of port-map.tsv (the PID 1 scope) and of
    port-map-libsystemd.tsv (the public library), the problems with the
    annotations, and the macro invocations of each scope that are not rows.
    The annotations are judged once, against the functions of both scopes;
    a function in both is a row of both, with the same status."""
    pid1, public = set(scope_files()), set(public_scope_files())
    table, others = {}, [{}, {}]
    for rel in sorted(pid1 | public):
        cf = CFile(rel)
        for name, _, _, loc, _ in cf.functions:
            table[(rel, name)] = table.get((rel, name), 0) + loc
        for name, _ in cf.other_macros:
            for k, scope in enumerate((pid1, public)):
                if rel in scope:
                    others[k][name] = others[k].get(name, 0) + 1
    rows, errors = port_map(files, table)
    return [r for r in rows if r[0] in pid1], [r for r in rows if r[0] in public], errors, others


def api_of(rel):
    """The API a file of src/libsystemd belongs to: its directory."""
    parts = rel.split("/")
    return parts[2] if len(parts) > 3 and parts[1] == "libsystemd" else None


def exported_api(public_rows):
    """One entry per symbol of libsystemd.sym: (symbol, version node, API,
    file, status). The API is the directory of the file of src/libsystemd
    that defines the function; a symbol the scanner finds no definition of
    (data, or a function a macro defines under a name it does not derive)
    has API, file and status None."""
    where = {}
    for file, function, _, status, _, _ in public_rows:
        if api_of(file) and file.endswith(".c"):
            where.setdefault(function, (file, status))
    out = []
    for name, node in exported_symbols():
        file, status = where.get(name, (None, None))
        out.append((name, node, api_of(file) if file else EXPORTED_NOT_ROWS.get(name), file, status))
    return out


def api_table(public_rows):
    """{API: [exported, ported, tested, swapped]}, and the symbols that are
    not rows of the port map: (those of EXPORTED_NOT_ROWS, which the table
    counts as exported; any other, which it leaves out). Swapped functions count as ported, and as tested when they
    have a test, as in converted()."""
    tested_swapped = {(r[0], r[1]) for r in public_rows if r[3] == "swapped" and r[5]}
    apis, known, unknown = {}, [], []
    for name, _, api, file, status in exported_api(public_rows):
        if api is None:
            unknown.append(name)
            continue
        if file is None:
            known.append(name)
        row = apis.setdefault(api, [0, 0, 0, 0])
        row[0] += 1
        if status in ("ported", "tested", "swapped"):
            row[1] += 1
        if status == "tested" or (file, name) in tested_swapped:
            row[2] += 1
        if status == "swapped":
            row[3] += 1
    return apis, (known, unknown)


def track_files(files):
    """The Rust files of the libsystemd track: the crates of
    LIBSYSTEMD_TRACK_CRATES, and the modules of the other crates of the
    workspace that those name as `CRATE::MODULE` (or `use CRATE::{A, B}`),
    with the modules of the same crate these in turn name as
    `crate::MODULE` or `super::MODULE`. Empty while the crates do not
    exist."""
    crates = {c.replace("-", "_") for c in LIBSYSTEMD_TRACK_CRATES}
    by_module = {(rf.crate, rf.module[0] if rf.module else ""): rf for rf in files}
    all_crates = {rf.crate for rf in files}
    seen = [rf for rf in files if rf.crate in crates]
    work = list(seen)

    def named(rf):
        out = set()
        for prefix, crate in [(c, c) for c in all_crates - {rf.crate}] + [("crate", rf.crate), ("super", rf.crate)]:
            for m in re.finditer(r"\b%s\s*::\s*(\{[^}]*\}|\w+)" % prefix, rf.src):
                group = m.group(1)
                parts = group[1:-1].split(",") if group.startswith("{") else [group]
                out.update((crate, part.split("::")[0].strip()) for part in parts)
        return out

    while work:
        for key in named(work.pop()):
            rf = by_module.get(key)
            if rf is not None and rf not in seen:
                seen.append(rf)
                work.append(rf)
    return sorted(seen, key=lambda rf: rf.rel)


def render_map(rows):
    out = ["# Written by tools/progress.py --write from the `// port:` annotations in the Rust code. Do not edit.\n",
           "# file\tfunction\tlines\tstatus\trust\ttest\n"]
    for row in rows:
        out.append("\t".join(str(x) for x in row).rstrip("\t") + "\n")
    return "".join(out)


def converted(rows, key_of=scope_dir):
    dirs = {}
    for file, _, lines, status, _, tests in rows:
        swapped = status == "swapped"
        if swapped:
            status = "tested" if tests else "ported"
        for key in (key_of(file), "total"):
            d = dirs.setdefault(key, {"files": set(), "functions": 0, "lines": 0, "ported_functions": 0,
                                      "ported_lines": 0, "tested_functions": 0, "tested_lines": 0, "partial_functions": 0,
                                      "swapped_functions": 0, "swapped_lines": 0})
            d["files"].add(file)
            d["functions"] += 1
            d["lines"] += lines
            if status in ("ported", "tested"):
                d["ported_functions"] += 1
                d["ported_lines"] += lines
            if status == "tested":
                d["tested_functions"] += 1
                d["tested_lines"] += lines
            if status == "partial":
                d["partial_functions"] += 1
            if swapped:
                d["swapped_functions"] += 1
                d["swapped_lines"] += lines
    return dirs


def unannotated(files):
    out = []
    for rf in files:
        if not rf.ports:
            continue
        noted = {a.item for a in annotations([rf])}
        for f in rf.fns:
            if f.public and f.mode == "exec" and not f.test and f.item not in noted:
                out.append("%s:%d: %s" % (rf.rel, rf.toks[f.first][1], f.item))
    return out


def run_verus(files):
    """"unchecked" without $VERUS, else what tools/verus.sh said: "ok N
    verified" or "failed". N is Verus's own count of what it checked
    (functions with something to prove, constants, derived impls, separate
    solver assertions); the script does not predict it."""
    if not os.environ.get("VERUS"):
        return "unchecked"
    run = subprocess.run([os.path.join(TOOLS, "verus.sh")], capture_output=True, text=True)
    # One line per crate, then the script's sum of them.
    all_lines = re.findall(r"verification results:: (\d+) verified, (\d+) errors( \(\d+ crates\))?", run.stdout + run.stderr)
    m = re.match(r"(\d+) (\d+)", "%s %s" % all_lines[-1][:2]) if all_lines and all_lines[-1][2] else None
    if not m or run.returncode != 0 or m.group(2) != "0":
        return "failed" + (" %s errors" % m.group(2) if m else "")
    return "ok %s verified" % m.group(1)


def percent(part, whole):
    return round(100.0 * part / whole, 2) if whole else 0.0


def converted_json(total):
    return ",".join('"%s":%s' % kv for kv in (
        ("in_scope_files", len(total["files"])),
        ("in_scope_functions", total["functions"]),
        ("in_scope_lines", total["lines"]),
        ("ported_functions", total["ported_functions"]),
        ("ported_lines", total["ported_lines"]),
        ("tested_functions", total["tested_functions"]),
        ("tested_lines", total["tested_lines"]),
        ("partial_functions", total["partial_functions"]),
        ("swapped_functions", total["swapped_functions"]),
        ("swapped_lines", total["swapped_lines"]),
        ("ported_percent", percent(total["ported_lines"], total["lines"])),
        ("tested_percent", percent(total["tested_lines"], total["lines"])),
        ("swapped_percent", percent(total["swapped_lines"], total["lines"])),
    ))


def verified_json(count):
    return ",".join('"%s":%s' % kv for kv in (
        ("exec_lines", count["exec"]),
        ("panic_free_lines", count["panic_free"]),
        ("property_lines", count["property"]),
        ("mirror_spec_lines", count["mirror"]),
        ("unchecked_in_verus_lines", count["in_verus_unchecked"]),
        ("spec_proof_lines", count["spec_proof"]),
        ("exec_functions", count["functions"]["exec"]),
        ("panic_free_functions", count["functions"]["panic_free"]),
        ("property_functions", count["functions"]["property"]),
        ("mirror_spec_functions", count["functions"]["mirror"]),
    ))


def public_summary(dirs, other_macros, apis, unknown_api, track, count):
    """The second half of the summary: the libsystemd track."""
    total = dirs["total"]
    print()
    print("libsystemd track: the public library libsystemd.so.0 (src/libsystemd and what its exported symbols reach)")
    print("Converted: upstream functions at v263 with a Rust port (lines of code per function)")
    print("  %-11s %6s %9s %8s   %-16s %-16s %s" % ("", "files", "functions", "lines", "ported", "of them tested", "partial"))
    for key in ("libsystemd", "basic", "fundamental", "libc", "total"):
        d = dirs.get(key)
        if d:
            print("  %-11s %6d %9d %8d   %4d fn %6d l  %4d fn %6d l  %4d fn" % (
                key, len(d["files"]), d["functions"], d["lines"], d["ported_functions"], d["ported_lines"],
                d["tested_functions"], d["tested_lines"], d["partial_functions"]))
    print("  ported: %.2f%% of the lines, tested against 263: %.2f%%" % (
        percent(total["ported_lines"], total["lines"]), percent(total["tested_lines"], total["lines"])))
    print("  swapped: %d functions, %d lines, %.2f%% of the lines" % (
        total["swapped_functions"], total["swapped_lines"], percent(total["swapped_lines"], total["lines"])))
    print("  not rows: %d invocations of macros that define functions under names the scanner does not derive" % sum(other_macros.values()))
    print("Exported symbols of src/libsystemd/libsystemd.sym, by API (the directory that defines the function)")
    print("  %-12s %8s %7s %7s %8s" % ("", "exported", "ported", "tested", "swapped"))
    sums = [0, 0, 0, 0]
    for api, row in sorted(apis.items()):
        print("  %-12s %8d %7d %7d %8d" % ((api,) + tuple(row)))
        sums = [a + b for a, b in zip(sums, row)]
    print("  %-12s %8d %7d %7d %8d" % (("all",) + tuple(sums)))
    known, unknown = unknown_api
    if known:
        print("  exported, but not functions the scanner has rows for (data, or defined by a macro): %s" % " ".join(known))
    if unknown:
        print("  not in the table: %d symbols the scanner finds no definition of: %s" % (len(unknown), " ".join(unknown)))
    print("Verified: lines of executable Rust functions that Verus checks, in the Rust of the library")
    if not track:
        print("  no crate of the track exists yet (%s)" % ", ".join("crates/" + c for c in LIBSYSTEMD_TRACK_CRATES))
        return
    fn = count["functions"]
    print("  files: " + " ".join(rf.rel for rf in track))
    print("  executable:                %6d lines in %d functions" % (count["exec"], fn["exec"]))
    print("  proved not to panic:       %6d lines in %d functions, %.2f%%" % (
        count["panic_free"], fn["panic_free"], percent(count["panic_free"], count["exec"])))
    print("  and an independent property: %4d lines in %d functions, %.2f%%" % (
        count["property"], fn["property"], percent(count["property"], count["exec"])))
    print("  (matches a mirror spec:    %6d lines in %d functions, %.2f%%: the ensures calls a spec fn)" % (
        count["mirror"], fn["mirror"], percent(count["mirror"], count["exec"])))
    print("  in verus!, not checked:    %6d lines" % count["in_verus_unchecked"])
    print("  outside verus!:            %6d lines" % count["outside_verus"])


def summary(as_json):
    files = rust_files()
    rows, public_rows, errors, (other_macros, public_other_macros) = port_maps(files)
    dirs = converted(rows)
    public_dirs = converted(public_rows)
    props, covered, property_errors = properties(files)
    errors += property_errors
    count, _, _ = verified(files, covered)
    track = track_files(files)
    track_count, _, _ = verified(files, covered, track)
    apis, unknown_api = api_table(public_rows)
    tally = lambda status, documented=None: sum(  # noqa: E731
        1 for r in props if r["status"] == status and documented in (None, r["documented"]))
    verus = run_verus(files)
    total = dirs["total"]
    if as_json:
        print("converted " + converted_json(total))
        print("verified " + verified_json(count) + "," + ",".join('"%s":%s' % kv for kv in (
            ("properties_proved", tally("proved")),
            ("properties_proved_documented", tally("proved", True)),
            ("properties_wanted", tally("wanted") + tally("stated")),
            ("properties_contradicted", tally("contradicted")),
            ("properties_trusted", tally("trusted")),
            ("panic_free_percent", percent(count["panic_free"], count["exec"])),
            ("property_percent", percent(count["property"], count["exec"])),
            ("mirror_spec_percent", percent(count["mirror"], count["exec"])),
            ("verus", '"%s"' % verus),
        )))
        # The libsystemd track: the public library.
        print("converted-libsystemd " + converted_json(public_dirs["total"]))
        print("verified-libsystemd " + verified_json(track_count) + "," + ",".join('"%s":%s' % kv for kv in (
            ("files", len(track)),
            ("panic_free_percent", percent(track_count["panic_free"], track_count["exec"])),
            ("property_percent", percent(track_count["property"], track_count["exec"])),
            ("mirror_spec_percent", percent(track_count["mirror"], track_count["exec"])),
            ("verus", '"%s"' % verus),
        )))
        for api, (exported, ported, tested, swapped) in sorted(apis.items()):
            print('api-libsystemd "api":"%s","exported":%d,"ported":%d,"tested":%d,"swapped":%d' % (
                api, exported, ported, tested, swapped))
        return
    print("Converted: upstream functions at v263 with a Rust port (lines of code per function)")
    print("  %-11s %6s %9s %8s   %-16s %-16s %s" % ("", "files", "functions", "lines", "ported", "of them tested", "partial"))
    for key in ("basic", "core", "fundamental", "shared", "libsystemd", "total"):
        d = dirs.get(key)
        if d:
            print("  %-11s %6d %9d %8d   %4d fn %6d l  %4d fn %6d l  %4d fn" % (
                key, len(d["files"]), d["functions"], d["lines"], d["ported_functions"], d["ported_lines"],
                d["tested_functions"], d["tested_lines"], d["partial_functions"]))
    print("  ported: %.2f%% of the lines, tested against 263: %.2f%%" % (
        percent(total["ported_lines"], total["lines"]), percent(total["tested_lines"], total["lines"])))
    print("  swapped: %d functions, %d lines, %.2f%% of the lines: linked into systemd's own build in place of the C with -Dsd-oxide=true" % (
        total["swapped_functions"], total["swapped_lines"], percent(total["swapped_lines"], total["lines"])))
    print("  not rows: %d invocations of macros that define functions under names the scanner does not derive" % sum(other_macros.values()))
    print("Verified: lines of executable Rust functions that Verus checks")
    fn = count["functions"]
    print("  executable:                %6d lines in %d functions" % (count["exec"], fn["exec"]))
    print("  proved not to panic:       %6d lines in %d functions, %.2f%%" % (
        count["panic_free"], fn["panic_free"], percent(count["panic_free"], count["exec"])))
    print("  and an independent property: %4d lines in %d functions, %.2f%%" % (
        count["property"], fn["property"], percent(count["property"], count["exec"])))
    print("  (matches a mirror spec:    %6d lines in %d functions, %.2f%%: the ensures calls a spec fn)" % (
        count["mirror"], fn["mirror"], percent(count["mirror"], count["exec"])))
    print("  properties: %d proved (%d from upstream's documentation), %d stated or wanted, %d documented but contradicted by the code, %d trusted" % (
        tally("proved"), tally("proved", True), tally("wanted") + tally("stated"), tally("contradicted"), tally("trusted")))
    print("  in verus!, not checked:    %6d lines" % count["in_verus_unchecked"])
    print("  outside verus!:            %6d lines" % count["outside_verus"])
    print("  not counted: %d lines of specification and proof (%d spec fns, %d proof fns), %d of declarations, %d of tests" % (
        count["spec_proof"], fn["spec"], fn["proof"], count["declarations"], count["test"]))
    print("  verus: " + verus)
    todo = unannotated(files)
    if todo:
        print("%d pub fns without a port annotation in files that have some (--unannotated lists them)" % len(todo))
    public_summary(public_dirs, public_other_macros, apis, unknown_api, track, track_count)
    for e in errors:
        print("error: " + e, file=sys.stderr)


def check():
    files = rust_files()
    rows, public_rows, errors, _ = port_maps(files)
    prop_rows, _, prop_errors = properties(files)
    errors += prop_errors
    inspection_errors, notes = inspection_problems(files, prop_rows)
    errors += inspection_errors
    for note in notes:
        print("note: " + note)
    for name in api_table(public_rows)[1][1]:
        errors.append("libsystemd.sym exports `%s`, which no file of src/libsystemd defines as far as the scanner sees" % name)
    parts = index_parts()
    if parts is None:
        errors.append("docs/properties/README.md is missing, or has no index between its two marker lines")
    elif parts[1] != property_index(prop_rows):
        errors.append("the index of docs/properties/README.md is out of date: run tools/progress.py --write")
    for path, its_rows in ((PORT_MAP, rows), (PUBLIC_PORT_MAP, public_rows)):
        try:
            with open(path) as f:
                current = f.read()
        except FileNotFoundError:
            current = None
        if current != render_map(its_rows):
            errors.append("%s is out of date: run tools/progress.py --write" % os.path.basename(path))
    for e in errors:
        print("error: " + e, file=sys.stderr)
    return 1 if errors else 0


def write():
    files = rust_files()
    rows, public_rows, errors, _ = port_maps(files)
    for e in errors:
        print("error: " + e, file=sys.stderr)
    if errors:
        return 1
    fill_inspections()
    with open(PORT_MAP, "w") as f:
        f.write(render_map(rows))
    with open(PUBLIC_PORT_MAP, "w") as f:
        f.write(render_map(public_rows))
    parts = index_parts()
    if parts is None:
        print("error: docs/properties/README.md is missing, or has no index between its two marker lines",
              file=sys.stderr)
        return 1
    with open(os.path.join(PROPERTIES, "README.md"), "w", encoding="utf-8") as f:
        f.write("\n".join(parts[0] + property_index(properties(files)[0]) + parts[2]))
    return 0


def main(argv):
    if argv[:1] == ["--nm"] and len(argv) == 2:
        nm_check(argv[1])
    elif argv[:1] == ["--libsystemd-scope"] and len(argv) >= 2:
        derive_libsystemd_scope(argv[1], argv[2:])
    elif argv[:1] == ["--public-libsystemd-scope"] and len(argv) == 2:
        derive_public_scope(argv[1])
    elif argv == ["--functions"]:
        files = rust_files()
        covered = properties(files)[1]
        _, per_fn, spec_names = verified(files, covered)
        for rf in files:
            for f in rf.fns:
                if f.mode == "exec" and not f.test:
                    level, mirror = f.level(covered, spec_names)
                    print("%s\t%d\t%s%s%s" % (f.item, per_fn.get(f, 0), ("not checked", "panic-free", "property")[level],
                                              ", mirror spec" if mirror else "", "" if f.in_verus else ", outside verus!"))
    elif argv == ["--api"]:
        for name, node, api, file, status in exported_api(port_maps(rust_files())[1]):
            print("%s\t%s\t%s\t%s\t%s" % (name, node, api or "-", file or "-", status or "-"))
    elif argv == ["--unannotated"]:
        print("\n".join(unannotated(rust_files())))
    elif argv[:1] == ["--inspections"]:
        return inspections(argv[1:])
    elif argv[:1] == ["--inspected"] and len(argv) >= 3:
        return record(argv[1:])
    elif argv == ["--write"]:
        return write()
    elif argv == ["--check"]:
        return check()
    elif argv == ["--json"]:
        summary(True)
    elif not argv:
        summary(False)
    else:
        sys.stderr.write(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
