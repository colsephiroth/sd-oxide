// SPDX-License-Identifier: LGPL-2.1-or-later
//! The decisions of sd-path (`src/libsystemd/sd-path/sd-path.c`) as
//! functions of values: which directory or search list a type names, how
//! a suffix is put behind a directory, what a line of `user-dirs.dirs`
//! says, and how a search list is made of the environment. Nothing here
//! reads the environment or a file; [`crate::sd_path`] does that and
//! holds the exported functions.
//!
//! Two values depend on the layout of the distribution, as options of
//! upstream's build, and are taken from the environment of the compiler:
//! [`LIBDIR`] and [`SPLIT_BIN`]. systemd's build passes its own
//! (`src/libsystemd/meson.build`), and the differential tests those of the
//! build they compare with. Without them they are Debian's. The prefix is
//! `/usr` and `EXTRA_EXEC_SEARCH_PATH_SUFFIX`, which upstream can put
//! behind the default `$PATH`, is empty.
//!
//! The functions in the `verus!` block are proved; `tools/verus.sh` checks
//! them. The two tables in front of it are data.
// Verus proves the indexing in bounds.
#![forbid(unsafe_code)]
#![allow(
    clippy::indexing_slicing,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::needless_return,
    clippy::len_zero,
    clippy::collapsible_match,
    clippy::single_match,
    clippy::byte_char_slices,
    clippy::manual_map,
    clippy::ptr_arg,
    clippy::vec_init_then_push
)]

use core::ffi::CStr;
use sd_unit_file::path::{join, simplify};
#[cfg(verus_keep_ghost)]
use sd_unit_file::path::{is_absolute_spec, join_spec};
#[cfg(verus_keep_ghost)]
use sd_verified::bytes::{lemma_views_push, views};
use sd_unit_file::resolve::split_colon;
use sd_verified::ascii::{is_ws, starts_with};
use sd_verified::bytes::{append, bytes_eq, to_vec};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

pub const ENXIO: i32 = 6;
pub const EINVAL: i32 = 22;
pub const EOPNOTSUPP: i32 = 95;
pub const ENOBUFS: i32 = 105;

// The values of `enum` in `src/systemd/sd-path.h`, without `SD_PATH_`.
pub const TEMPORARY: u64 = 0;
pub const TEMPORARY_LARGE: u64 = 1;
pub const SYSTEM_BINARIES: u64 = 2;
pub const SYSTEM_INCLUDE: u64 = 3;
pub const SYSTEM_LIBRARY_PRIVATE: u64 = 4;
pub const SYSTEM_LIBRARY_ARCH: u64 = 5;
pub const SYSTEM_SHARED: u64 = 6;
pub const SYSTEM_CONFIGURATION_FACTORY: u64 = 7;
pub const SYSTEM_STATE_FACTORY: u64 = 8;
pub const SYSTEM_CONFIGURATION: u64 = 9;
pub const SYSTEM_RUNTIME: u64 = 10;
pub const SYSTEM_RUNTIME_LOGS: u64 = 11;
pub const SYSTEM_STATE_PRIVATE: u64 = 12;
pub const SYSTEM_STATE_LOGS: u64 = 13;
pub const SYSTEM_STATE_CACHE: u64 = 14;
pub const SYSTEM_STATE_SPOOL: u64 = 15;
pub const SYSTEM_SEARCH_CONFIGURATION: u64 = 16;
pub const USER_BINARIES: u64 = 17;
pub const USER_LIBRARY_PRIVATE: u64 = 18;
pub const USER_LIBRARY_ARCH: u64 = 19;
pub const USER_SHARED: u64 = 20;
pub const USER_CONFIGURATION: u64 = 21;
pub const USER_RUNTIME: u64 = 22;
pub const USER_STATE_CACHE: u64 = 23;
pub const USER_STATE_PRIVATE: u64 = 68;
pub const USER: u64 = 24;
pub const USER_DOCUMENTS: u64 = 25;
pub const USER_MUSIC: u64 = 26;
pub const USER_PICTURES: u64 = 27;
pub const USER_VIDEOS: u64 = 28;
pub const USER_DOWNLOAD: u64 = 29;
pub const USER_PUBLIC: u64 = 30;
pub const USER_TEMPLATES: u64 = 31;
pub const USER_DESKTOP: u64 = 32;
pub const SEARCH_BINARIES: u64 = 33;
pub const SEARCH_BINARIES_DEFAULT: u64 = 34;
pub const SEARCH_LIBRARY_PRIVATE: u64 = 35;
pub const SEARCH_LIBRARY_ARCH: u64 = 36;
pub const SEARCH_SHARED: u64 = 37;
pub const SEARCH_CONFIGURATION_FACTORY: u64 = 38;
pub const SEARCH_STATE_FACTORY: u64 = 39;
pub const SEARCH_CONFIGURATION: u64 = 40;
pub const SYSTEMD_UTIL: u64 = 41;
pub const SYSTEMD_SYSTEM_UNIT: u64 = 42;
pub const SYSTEMD_SYSTEM_PRESET: u64 = 43;
pub const SYSTEMD_SYSTEM_CONF: u64 = 44;
pub const SYSTEMD_USER_UNIT: u64 = 45;
pub const SYSTEMD_USER_PRESET: u64 = 46;
pub const SYSTEMD_USER_CONF: u64 = 47;
pub const SYSTEMD_INITRD_PRESET: u64 = 48;
pub const SYSTEMD_SEARCH_SYSTEM_UNIT: u64 = 49;
pub const SYSTEMD_SEARCH_USER_UNIT: u64 = 50;
pub const SYSTEMD_SYSTEM_GENERATOR: u64 = 51;
pub const SYSTEMD_USER_GENERATOR: u64 = 52;
pub const SYSTEMD_SEARCH_SYSTEM_GENERATOR: u64 = 53;
pub const SYSTEMD_SEARCH_USER_GENERATOR: u64 = 54;
pub const SYSTEMD_SLEEP: u64 = 55;
pub const SYSTEMD_SHUTDOWN: u64 = 56;
pub const TMPFILES: u64 = 57;
pub const SYSUSERS: u64 = 58;
pub const SYSCTL: u64 = 59;
pub const BINFMT: u64 = 60;
pub const MODULES_LOAD: u64 = 61;
pub const CATALOG: u64 = 62;
pub const SYSTEMD_SEARCH_NETWORK: u64 = 63;
pub const SYSTEMD_SYSTEM_ENVIRONMENT_GENERATOR: u64 = 64;
pub const SYSTEMD_USER_ENVIRONMENT_GENERATOR: u64 = 65;
pub const SYSTEMD_SEARCH_SYSTEM_ENVIRONMENT_GENERATOR: u64 = 66;
pub const SYSTEMD_SEARCH_USER_ENVIRONMENT_GENERATOR: u64 = 67;
pub const SYSTEM_CREDENTIAL_STORE: u64 = 69;
pub const SYSTEM_SEARCH_CREDENTIAL_STORE: u64 = 70;
pub const SYSTEM_CREDENTIAL_STORE_ENCRYPTED: u64 = 71;
pub const SYSTEM_SEARCH_CREDENTIAL_STORE_ENCRYPTED: u64 = 72;
pub const USER_CREDENTIAL_STORE: u64 = 73;
pub const USER_SEARCH_CREDENTIAL_STORE: u64 = 74;
pub const USER_CREDENTIAL_STORE_ENCRYPTED: u64 = 75;
pub const USER_SEARCH_CREDENTIAL_STORE_ENCRYPTED: u64 = 76;
pub const USER_PROJECTS: u64 = 77;
pub const MAX: u64 = 78;

/// `LIB_ARCH_TUPLE` of `src/basic/architecture.h`.
#[cfg(target_arch = "x86_64")]
macro_rules! lib_arch_tuple {
    () => {
        "x86_64-linux-gnu"
    };
}
#[cfg(target_arch = "aarch64")]
macro_rules! lib_arch_tuple {
    () => {
        "aarch64-linux-gnu"
    };
}

/// `LIBDIR`: where the libraries of this architecture are, meson's
/// `libdir` below the prefix. `$SD_OXIDE_LIBDIR` at build time.
pub const LIBDIR: &[u8] = match option_env!("SD_OXIDE_LIBDIR") {
    Some(dir) => dir.as_bytes(),
    None => concat!("/usr/lib/", lib_arch_tuple!()).as_bytes(),
};

/// `HAVE_SPLIT_BIN`: whether `sbin` is a directory of its own, not a link
/// to `bin`. `$SD_OXIDE_SPLIT_BIN` at build time, `0` for no.
pub const SPLIT_BIN: bool = match option_env!("SD_OXIDE_SPLIT_BIN") {
    Some(v) => !matches!(v.as_bytes(), b"0"),
    None => true,
};

const USER_LIBRARY_ARCH_SUFFIX: &[u8] = concat!(".local/lib/", lib_arch_tuple!()).as_bytes();

/// Where the directory of a type comes from: the cases of `get_path()`.
#[derive(Clone, Copy, Debug)]
pub enum Source {
    /// A directory that is compiled in.
    Fixed(&'static [u8]),
    /// `tmp_dir()` and `var_tmp_dir()`: `$TMPDIR` and its like, else this
    /// directory.
    Tmp(&'static [u8]),
    /// `from_home_dir()`: the variable if it is an absolute path, else the
    /// suffix below the home directory.
    HomeBelow { env: Option<&'static CStr>, suffix: &'static [u8] },
    /// `$XDG_RUNTIME_DIR` if it is an absolute path, else `ENXIO`.
    Runtime,
    /// The home directory.
    Home,
    /// `from_xdg_user_dir()`: this field of `user-dirs.dirs`.
    UserDir(&'static [u8]),
    /// `xdg_user_config_dir()`: this name below the user's configuration.
    ConfigBelow(&'static [u8]),
    /// `EOPNOTSUPP`: not a type that names one directory.
    Unsupported,
}

/// `get_path()`: where the directory of `t` comes from.
// port: src/libsystemd/sd-path/sd-path.c get_path tested=path_differential
pub fn source(t: u64) -> Source {
    use Source::*;
    let home = |env, suffix| HomeBelow { env, suffix };
    match t {
        TEMPORARY => Tmp(b"/tmp"),
        TEMPORARY_LARGE => Tmp(b"/var/tmp"),
        SYSTEM_BINARIES => Fixed(b"/usr/bin"),
        SYSTEM_INCLUDE => Fixed(b"/usr/include"),
        SYSTEM_LIBRARY_PRIVATE => Fixed(b"/usr/lib"),
        SYSTEM_LIBRARY_ARCH => Fixed(LIBDIR),
        SYSTEM_SHARED => Fixed(b"/usr/share"),
        SYSTEM_CONFIGURATION_FACTORY => Fixed(b"/usr/share/factory/etc"),
        SYSTEM_STATE_FACTORY => Fixed(b"/usr/share/factory/var"),
        SYSTEM_CONFIGURATION => Fixed(b"/etc"),
        SYSTEM_RUNTIME => Fixed(b"/run"),
        SYSTEM_RUNTIME_LOGS => Fixed(b"/run/log"),
        SYSTEM_STATE_PRIVATE => Fixed(b"/var/lib"),
        SYSTEM_STATE_LOGS => Fixed(b"/var/log"),
        SYSTEM_STATE_CACHE => Fixed(b"/var/cache"),
        SYSTEM_STATE_SPOOL => Fixed(b"/var/spool"),
        USER_BINARIES => home(None, b".local/bin"),
        USER_LIBRARY_PRIVATE => home(None, b".local/lib"),
        USER_LIBRARY_ARCH => home(None, USER_LIBRARY_ARCH_SUFFIX),
        USER_SHARED => home(Some(c"XDG_DATA_HOME"), b".local/share"),
        USER_CONFIGURATION => home(Some(c"XDG_CONFIG_HOME"), b".config"),
        USER_RUNTIME => Runtime,
        USER_STATE_CACHE => home(Some(c"XDG_CACHE_HOME"), b".cache"),
        USER_STATE_PRIVATE => home(Some(c"XDG_STATE_HOME"), b".local/state"),
        USER => Home,
        USER_DOCUMENTS => UserDir(b"XDG_DOCUMENTS_DIR"),
        USER_MUSIC => UserDir(b"XDG_MUSIC_DIR"),
        USER_PICTURES => UserDir(b"XDG_PICTURES_DIR"),
        USER_VIDEOS => UserDir(b"XDG_VIDEOS_DIR"),
        USER_DOWNLOAD => UserDir(b"XDG_DOWNLOAD_DIR"),
        USER_PUBLIC => UserDir(b"XDG_PUBLICSHARE_DIR"),
        USER_TEMPLATES => UserDir(b"XDG_TEMPLATES_DIR"),
        USER_DESKTOP => UserDir(b"XDG_DESKTOP_DIR"),
        USER_PROJECTS => UserDir(b"XDG_PROJECTS_DIR"),
        SYSTEMD_UTIL => Fixed(b"/usr/lib/systemd"),
        SYSTEMD_SYSTEM_UNIT => Fixed(b"/usr/lib/systemd/system"),
        SYSTEMD_SYSTEM_PRESET => Fixed(b"/usr/lib/systemd/system-preset"),
        SYSTEMD_USER_UNIT => Fixed(b"/usr/lib/systemd/user"),
        SYSTEMD_USER_PRESET => Fixed(b"/usr/lib/systemd/user-preset"),
        SYSTEMD_INITRD_PRESET => Fixed(b"/usr/lib/systemd/initrd-preset"),
        SYSTEMD_SYSTEM_CONF => Fixed(b"/etc/systemd/system"),
        SYSTEMD_USER_CONF => Fixed(b"/etc/systemd/user"),
        SYSTEMD_SYSTEM_GENERATOR => Fixed(b"/usr/lib/systemd/system-generators"),
        SYSTEMD_USER_GENERATOR => Fixed(b"/usr/lib/systemd/user-generators"),
        SYSTEMD_SLEEP => Fixed(b"/usr/lib/systemd/system-sleep"),
        SYSTEMD_SHUTDOWN => Fixed(b"/usr/lib/systemd/system-shutdown"),
        TMPFILES => Fixed(b"/usr/lib/tmpfiles.d"),
        SYSUSERS => Fixed(b"/usr/lib/sysusers.d"),
        SYSCTL => Fixed(b"/usr/lib/sysctl.d"),
        BINFMT => Fixed(b"/usr/lib/binfmt.d"),
        MODULES_LOAD => Fixed(b"/usr/lib/modules-load.d"),
        CATALOG => Fixed(b"/usr/lib/systemd/catalog"),
        SYSTEMD_SYSTEM_ENVIRONMENT_GENERATOR => Fixed(b"/usr/lib/systemd/system-environment-generators"),
        SYSTEMD_USER_ENVIRONMENT_GENERATOR => Fixed(b"/usr/lib/systemd/user-environment-generators"),
        SYSTEM_CREDENTIAL_STORE => Fixed(b"/etc/credstore"),
        SYSTEM_CREDENTIAL_STORE_ENCRYPTED => Fixed(b"/etc/credstore.encrypted"),
        USER_CREDENTIAL_STORE => ConfigBelow(b"credstore"),
        USER_CREDENTIAL_STORE_ENCRYPTED => ConfigBelow(b"credstore.encrypted"),
        _ => Unsupported,
    }
}

/// Where the search list of a type comes from: the cases of
/// `get_search()`.
#[derive(Clone, Copy, Debug)]
pub enum Search {
    /// A list that is compiled in.
    Fixed(&'static [&'static [u8]]),
    /// `search_from_environment()` with these arguments.
    Env {
        env_home: Option<&'static CStr>,
        home_suffix: Option<&'static [u8]>,
        env_search: Option<&'static CStr>,
        sufficient: bool,
        defaults: &'static [&'static [u8]],
    },
    /// `default_PATH()`.
    DefaultPath,
    /// The unit search path of the system manager or of a user's.
    Units { user: bool },
    /// The directories of generators, or of environment generators.
    Generators { user: bool, environment: bool },
    /// This name below the user's configuration, runtime directory and
    /// private library directory.
    UserCredstore(&'static [u8]),
    /// `EOPNOTSUPP`: not a type that names a list.
    Unsupported,
}

/// `get_search()`: where the list of `t` comes from.
// port: src/libsystemd/sd-path/sd-path.c get_search tested=path_differential
pub fn search(t: u64) -> Search {
    use Search::*;
    match t {
        SYSTEM_SEARCH_CONFIGURATION => Fixed(&[b"/etc/", b"/run/", b"/usr/local/lib/", b"/usr/lib/"]),
        SEARCH_BINARIES => Env {
            env_home: None,
            home_suffix: Some(b".local/bin"),
            env_search: Some(c"PATH"),
            sufficient: true,
            // ARRAY_SBIN_BIN()
            defaults: if SPLIT_BIN {
                &[b"/usr/local/sbin", b"/usr/local/bin", b"/usr/sbin", b"/usr/bin"]
            } else {
                &[b"/usr/local/bin", b"/usr/bin"]
            },
        },
        SEARCH_LIBRARY_PRIVATE => Env {
            env_home: None,
            home_suffix: Some(b".local/lib"),
            env_search: None,
            sufficient: false,
            defaults: &[b"/usr/local/lib", b"/usr/lib"],
        },
        SEARCH_LIBRARY_ARCH => Env {
            env_home: None,
            home_suffix: Some(USER_LIBRARY_ARCH_SUFFIX),
            env_search: Some(c"LD_LIBRARY_PATH"),
            sufficient: true,
            defaults: &[LIBDIR],
        },
        SEARCH_SHARED => Env {
            env_home: Some(c"XDG_DATA_HOME"),
            home_suffix: Some(b".local/share"),
            env_search: Some(c"XDG_DATA_DIRS"),
            sufficient: false,
            defaults: &[b"/usr/local/share", b"/usr/share"],
        },
        SEARCH_CONFIGURATION_FACTORY => Env {
            env_home: None,
            home_suffix: None,
            env_search: None,
            sufficient: false,
            defaults: &[b"/usr/local/share/factory/etc", b"/usr/share/factory/etc"],
        },
        SEARCH_STATE_FACTORY => Env {
            env_home: None,
            home_suffix: None,
            env_search: None,
            sufficient: false,
            defaults: &[b"/usr/local/share/factory/var", b"/usr/share/factory/var"],
        },
        SEARCH_CONFIGURATION => Env {
            env_home: Some(c"XDG_CONFIG_HOME"),
            home_suffix: Some(b".config"),
            env_search: Some(c"XDG_CONFIG_DIRS"),
            sufficient: false,
            defaults: &[b"/etc"],
        },
        SEARCH_BINARIES_DEFAULT => DefaultPath,
        SYSTEMD_SEARCH_SYSTEM_UNIT => Units { user: false },
        SYSTEMD_SEARCH_USER_UNIT => Units { user: true },
        SYSTEMD_SEARCH_SYSTEM_GENERATOR => Generators { user: false, environment: false },
        SYSTEMD_SEARCH_USER_GENERATOR => Generators { user: true, environment: false },
        SYSTEMD_SEARCH_SYSTEM_ENVIRONMENT_GENERATOR => Generators { user: false, environment: true },
        SYSTEMD_SEARCH_USER_ENVIRONMENT_GENERATOR => Generators { user: true, environment: true },
        SYSTEMD_SEARCH_NETWORK => Fixed(&[
            b"/etc/systemd/network",
            b"/run/systemd/network",
            b"/usr/local/lib/systemd/network",
            b"/usr/lib/systemd/network",
        ]),
        SYSTEM_SEARCH_CREDENTIAL_STORE => {
            Fixed(&[b"/etc/credstore", b"/run/credstore", b"/usr/local/lib/credstore", b"/usr/lib/credstore"])
        },
        SYSTEM_SEARCH_CREDENTIAL_STORE_ENCRYPTED => Fixed(&[
            b"/etc/credstore.encrypted",
            b"/run/credstore.encrypted",
            b"/usr/local/lib/credstore.encrypted",
            b"/usr/lib/credstore.encrypted",
        ]),
        USER_SEARCH_CREDENTIAL_STORE => UserCredstore(b"credstore"),
        USER_SEARCH_CREDENTIAL_STORE_ENCRYPTED => UserCredstore(b"credstore.encrypted"),
        _ => Unsupported,
    }
}

/// The directories of the generators of a manager, the most important
/// first: `system_generator_paths` and its three siblings in
/// `path-lookup.c`.
pub fn generator_dirs(user: bool, environment: bool) -> Vec<Vec<u8>> {
    let name: &[u8] = match (user, environment) {
        (false, false) => b"system-generators",
        (true, false) => b"user-generators",
        (false, true) => b"system-environment-generators",
        (true, true) => b"user-environment-generators",
    };
    let below: [&[u8]; 4] = [b"/run/systemd/", b"/etc/systemd/", b"/usr/local/lib/systemd/", b"/usr/lib/systemd/"];
    below.iter().map(|d| [d, name].concat()).collect()
}

verus! {

/// `NAME_MAX`
const NAME_MAX: usize = 255;

/// Whether a component of `p` is longer than a file name may be.
/// `path_simplify_full()` stops at such a component and leaves the rest
/// of the path as it is.
fn has_long_component(p: &[u8]) -> bool {
    let mut run: usize = 0;
    let mut i = 0;
    while i < p.len()
        invariant
            i <= p.len(),
            run <= i,
        decreases p.len() - i,
    {
        if p[i] == b'/' {
            run = 0;
        } else {
            run += 1;
            if run > NAME_MAX {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// `path_simplify_full()` with `PATH_SIMPLIFY_KEEP_TRAILING_SLASH`:
/// simplified, and a path that ended in `/` or in `/.`, which both say
/// "this is a directory", ends in a slash afterwards. Not so where a
/// component is too long for a file name: upstream gives up there, before
/// it comes to the slash.
// port: src/basic/path-util.c path_simplify_full tested=path_differential
pub fn simplify_keep(p: &[u8]) -> (r: Vec<u8>)
    ensures
        is_absolute_spec(r@) == is_absolute_spec(p@),
{
    let n = p.len();
    let keep = n >= 1 && (p[n - 1] == b'/' || (n >= 2 && p[n - 2] == b'/' && p[n - 1] == b'.'));
    let mut out = simplify(p);
    if keep && out.len() > 0 && out[out.len() - 1] != b'/' && !has_long_component(p) {
        out.push(b'/');
    }
    out
}

/// The end of `get_path_alloc()`: a suffix that is not empty is joined to
/// the directory and the result simplified; without one the directory is
/// returned as it is.
// port: src/libsystemd/sd-path/sd-path.c get_path_alloc tested=path_differential
pub fn suffixed(dir: &[u8], suffix: Option<&[u8]>) -> (r: Vec<u8>)
    ensures
        suffix is None ==> r@ == dir@,
        suffix matches Some(s) && s.len() == 0 ==> r@ == dir@,
{
    match suffix {
        Some(s) => {
            if s.len() > 0 {
                let j = join(dir, s);
                simplify_keep(j.as_slice())
            } else {
                to_vec(dir)
            }
        },
        None => to_vec(dir),
    }
}

/// A copy of a list.
fn copy_list(l: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    ensures
        views(r@) == views(l@),
        r.len() == l.len(),
{
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut i = 0;
    while i < l.len()
        invariant
            i <= l.len(),
            out.len() == i,
            views(out@) =~= views(l@).subrange(0, i as int),
        decreases l.len() - i,
    {
        let ghost before = out@;
        let item = to_vec(l[i].as_slice());
        out.push(item);
        proof {
            lemma_views_push(before, item);
        }
        i += 1;
    }
    assert(views(l@).subrange(0, l.len() as int) =~= views(l@));
    out
}

/// What `sd_path_lookup_strv()` does to each entry of a search list when
/// there is a suffix, an empty one too: joined and simplified.
pub fn extended(l: &Vec<Vec<u8>>, suffix: Option<&[u8]>) -> (r: Vec<Vec<u8>>)
    ensures
        r.len() == l.len(),
        suffix is None ==> views(r@) == views(l@),
{
    match suffix {
        Some(s) => {
            let mut out: Vec<Vec<u8>> = Vec::new();
            let mut i = 0;
            while i < l.len()
                invariant
                    i <= l.len(),
                    out.len() == i,
                decreases l.len() - i,
            {
                let j = join(l[i].as_slice(), s);
                out.push(simplify_keep(j.as_slice()));
                i += 1;
            }
            out
        },
        None => {
            let out = copy_list(l);
            assert(views(out@).len() == out@.len() && views(l@).len() == l@.len());
            out
        },
    }
}

/// What a line of `user-dirs.dirs` gives a directory as.
pub enum UserDir {
    /// `"$HOME"`
    Home,
    /// `"$HOME/..."`: what follows the slash.
    Below(Vec<u8>),
    /// An absolute path.
    Absolute(Vec<u8>),
}

/// One line of `user-dirs.dirs`, stripped, in `from_xdg_user_dir()`: the
/// value of `field` if the line is `FIELD="..."` (white space allowed
/// around the `=`; the value ends at the last quote of the line) and the
/// value is `$HOME`, starts with `$HOME/` or is an absolute path. `None`
/// for any other line, which upstream skips.
pub fn user_dir_line(line: &[u8], field: &[u8]) -> (r: Option<UserDir>)
    ensures
        r matches Some(UserDir::Absolute(v)) ==> v.len() > 0 && v[0] == b'/',
{
    if line.len() < field.len() || !starts_with(line, 0, field) {
        return None;
    }
    let mut i = field.len();
    while i < line.len() && is_ws(line[i])
        invariant
            i <= line.len(),
        decreases line.len() - i,
    {
        i += 1;
    }
    if i >= line.len() || line[i] != b'=' {
        return None;
    }
    i += 1;
    while i < line.len() && is_ws(line[i])
        invariant
            i <= line.len(),
        decreases line.len() - i,
    {
        i += 1;
    }
    if i >= line.len() || line[i] != b'"' {
        return None;
    }
    i += 1;
    // strrchr(): the last quote behind the opening one
    let mut e = line.len();
    while e > i && line[e - 1] != b'"'
        invariant
            i <= e <= line.len(),
        decreases e,
    {
        e -= 1;
    }
    if e == i {
        return None;
    }
    let v = slice_subrange(line, i, e - 1);
    let home = [b'$', b'H', b'O', b'M', b'E'];
    let home_slash = [b'$', b'H', b'O', b'M', b'E', b'/'];
    if bytes_eq(v, &home) {
        return Some(UserDir::Home);
    }
    if v.len() >= 6 && starts_with(v, 0, &home_slash) {
        return Some(UserDir::Below(to_vec(slice_subrange(v, 6, v.len()))));
    }
    if v.len() > 0 && v[0] == b'/' {
        let abs = to_vec(v);
        return Some(UserDir::Absolute(abs));
    }
    None
}

fn is_absolute(p: &[u8]) -> (r: bool)
    ensures
        r == is_absolute_spec(p@),
{
    p.len() > 0 && p[0] == b'/'
}

/// The user's own directory in front of a search list, if there is one:
/// the home variable if that is an absolute path, else `suffix` below
/// `$HOME` if that is one.
pub open spec fn front_spec(env_home: Option<&[u8]>, home: Option<&[u8]>, suffix: Option<&[u8]>) -> Option<Seq<u8>> {
    if env_home matches Some(e) && is_absolute_spec(e@) {
        Some(env_home->0@)
    } else if home matches Some(h) && is_absolute_spec(h@) && suffix is Some {
        Some(join_spec(home->0@, suffix->0@))
    } else {
        None
    }
}

/// `search_from_environment()`. The list is `env_search` (the value of
/// the variable of that name, if there is one and it is set) split at
/// colons, and that alone if it is `sufficient`; without the variable it
/// is `defaults`. In front of it goes `env_home` if that is an absolute
/// path, else `home_suffix` below `home` (`$HOME` as it is set, not the
/// home directory of the user database) if that is one.
// port: src/libsystemd/sd-path/sd-path.c search_from_environment tested=path_differential
pub fn search_from_env(
    env_search: Option<&[u8]>,
    sufficient: bool,
    defaults: &Vec<Vec<u8>>,
    env_home: Option<&[u8]>,
    home: Option<&[u8]>,
    home_suffix: Option<&[u8]>,
) -> (r: Vec<Vec<u8>>)
    ensures
        env_search is None ==> views(r@) == match front_spec(env_home, home, home_suffix) {
            Some(h) => seq![h] + views(defaults@),
            None => views(defaults@),
        },
{
    let l = match env_search {
        Some(e) => {
            let l = split_colon(e);
            if sufficient {
                return l;
            }
            l
        },
        None => copy_list(defaults),
    };
    let mut h: Option<Vec<u8>> = None;
    match env_home {
        Some(e) => {
            if is_absolute(e) {
                h = Some(to_vec(e));
            }
        },
        None => {},
    }
    if h.is_none() {
        match home_suffix {
            Some(s) => match home {
                Some(e) => {
                    if is_absolute(e) {
                        h = Some(join(e, s));
                    }
                },
                None => {},
            },
            None => {},
        }
    }
    assert(match h {
        Some(v) => front_spec(env_home, home, home_suffix) == Some(v@),
        None => front_spec(env_home, home, home_suffix) is None,
    });
    match h {
        Some(first) => {
            let ghost front = first@;
            // strv_consume_prepend()
            let mut out: Vec<Vec<u8>> = Vec::new();
            out.push(first);
            let mut i = 0;
            while i < l.len()
                invariant
                    i <= l.len(),
                    out.len() == i + 1,
                    views(out@) =~= seq![front] + views(l@).subrange(0, i as int),
                decreases l.len() - i,
            {
                let ghost before = out@;
                let item = to_vec(l[i].as_slice());
                out.push(item);
                proof {
                    lemma_views_push(before, item);
                }
                i += 1;
            }
            assert(views(l@).subrange(0, l.len() as int) =~= views(l@));
            out
        },
        None => l,
    }
}

/// The three values of `default_PATH()`: with `/usr/sbin` apart from
/// `/usr/bin`, both `sbin` directories; with only `/usr/local/sbin` apart
/// from `/usr/local/bin`, that one; else neither, as always in a build
/// without `HAVE_SPLIT_BIN`.
// port: src/basic/path-util.c default_PATH tested=path_differential
pub fn default_path(usr_split: bool, local_split: bool) -> (r: Vec<Vec<u8>>)
    ensures
        r.len() == if usr_split { 4int } else if local_split { 3int } else { 2int },
{
    let mut out: Vec<Vec<u8>> = Vec::new();
    let local_sbin = [b'/', b'u', b's', b'r', b'/', b'l', b'o', b'c', b'a', b'l', b'/', b's', b'b', b'i', b'n'];
    let local_bin = [b'/', b'u', b's', b'r', b'/', b'l', b'o', b'c', b'a', b'l', b'/', b'b', b'i', b'n'];
    let sbin = [b'/', b'u', b's', b'r', b'/', b's', b'b', b'i', b'n'];
    let bin = [b'/', b'u', b's', b'r', b'/', b'b', b'i', b'n'];
    if usr_split || local_split {
        out.push(to_vec(&local_sbin));
    }
    out.push(to_vec(&local_bin));
    if usr_split {
        out.push(to_vec(&sbin));
    }
    out.push(to_vec(&bin));
    out
}

/// `strv_join(l, ":")`: the entries with a colon between them.
// port: src/basic/strv.c strv_join_full partial
pub fn join_colon(l: &Vec<Vec<u8>>) -> (r: Vec<u8>)
    ensures
        l.len() == 0 ==> r.len() == 0,
        l.len() == 1 ==> r@ == l[0]@,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < l.len()
        invariant
            i <= l.len(),
            i == 0 ==> out.len() == 0,
            i == 1 ==> out@ == l[0]@,
        decreases l.len() - i,
    {
        if i > 0 {
            out.push(b':');
        }
        append(&mut out, l[i].as_slice());
        i += 1;
    }
    out
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trailing_slash_is_kept() {
        assert_eq!(simplify_keep(b"/a//b/"), b"/a/b/");
        assert_eq!(simplify_keep(b"/a/b/."), b"/a/b/");
        assert_eq!(simplify_keep(b"/a/b"), b"/a/b");
        assert_eq!(simplify_keep(b"/"), b"/");
        assert_eq!(simplify_keep(b"./"), b"./");
        assert_eq!(simplify_keep(b""), b"");
        let long = [b"/a/".as_slice(), &[b'y'; 256], b"/."].concat();
        assert_eq!(simplify_keep(&long), long);
    }

    #[test]
    fn user_dir_lines() {
        let f = b"XDG_MUSIC_DIR";
        assert!(matches!(user_dir_line(b"XDG_MUSIC_DIR=\"$HOME\"", f), Some(UserDir::Home)));
        assert!(matches!(user_dir_line(b"XDG_MUSIC_DIR = \"$HOME/Music\"", f), Some(UserDir::Below(v)) if v == b"Music"));
        assert!(matches!(user_dir_line(b"XDG_MUSIC_DIR=\"/m\" # \"x", f), Some(UserDir::Absolute(v)) if v == b"/m\" # "));
        assert!(user_dir_line(b"XDG_MUSIC_DIR=\"rel\"", f).is_none());
        assert!(user_dir_line(b"XDG_MUSIC_DIR=\"/m", f).is_none());
        assert!(user_dir_line(b"XDG_MUSIC_DIR=/m", f).is_none());
        assert!(user_dir_line(b"XDG_MUSIC", f).is_none());
    }
}
