// SPDX-License-Identifier: LGPL-2.1-or-later
//! sd-path: `sd_path_lookup()` and `sd_path_lookup_strv()` of
//! `src/libsystemd/sd-path/sd-path.c`, which tell where the directories
//! of the system and of the user are.
//!
//! What a type names and how lists and suffixes are put together is
//! decided in [`crate::paths`]; this module reads what those decisions
//! depend on: the environment (through the C library's
//! `secure_getenv()` and `getenv()`, as upstream does), the user
//! database, the directories `$TMPDIR` names and the user's
//! `user-dirs.dirs`.
//!
//! Differences from upstream:
//! - The unit search path (`SD_PATH_SYSTEMD_SEARCH_SYSTEM_UNIT` and
//!   `..._USER_UNIT`) is `sd_unit_file::resolve::search_path()`, the port
//!   of `lookup_paths_init()` the unit loader uses.
//! - `default_PATH()` looks at `/usr/sbin` and `/usr/local/sbin` on every
//!   call; upstream remembers the first answer.
//! - Nothing is logged.

use crate::cabi::{cstr_out, names_out, OptStr, OutNames, OutStr};
use crate::login::LONG_LINE_MAX;
use crate::paths::{
    default_path, extended, generator_dirs, join_colon, search, search_from_env, source, suffixed, user_dir_line,
    Search, Source, UserDir, ENOBUFS, SPLIT_BIN, USER_CONFIGURATION, USER_LIBRARY_PRIVATE, USER_RUNTIME,
};
use crate::sd_daemon::inode_same;
use crate::sd_login::{errno, io_errno};
use crate::shim;
use crate::sys::{self, EINTR, EINVAL, ENOENT, ENXIO, EOPNOTSUPP};
use core::ffi::{c_int, CStr};
use sd_unit_file::facts::{synthesize_nobody, tmp_dir};
use sd_unit_file::lexer::read_line;
use sd_unit_file::lookup::{safe_getcwd, LookupPaths};
use sd_unit_file::path;
use sd_unit_file::resolve::{generator_paths, search_path, PathError, Scope};
use sd_verified::ascii::strip;
use std::ffi::{CString, OsStr};
use std::fs::File;
use std::io::Read;
use std::os::unix::ffi::OsStrExt;

/// `UID_NOBODY`
const UID_NOBODY: u32 = 65534;

/// `secure_getenv(name)` if the value is an absolute path.
fn secure_absolute(name: &CStr) -> Option<Vec<u8>> {
    sys::secure_env(name).filter(|e| e.first() == Some(&b'/'))
}

/// `secure_getenv()` and `getenv()` for a name given as a string.
fn by_name(get: fn(&CStr) -> Option<Vec<u8>>, name: &str) -> Option<Vec<u8>> {
    get(&CString::new(name).ok()?)
}

/// `get_home_dir()`: `$HOME` if it is a valid, absolute path, else `/root`
/// for root and `/` for nobody, else what the user database says.
// port: src/basic/user-util.c get_home_dir tested=path_differential
fn get_home_dir() -> Result<Vec<u8>, i32> {
    let usable = |p: &[u8]| path::is_valid(p) && p.first() == Some(&b'/');
    // Take the user specified one
    if let Some(e) = sys::secure_env(c"HOME").filter(|e| usable(e)) {
        return Ok(path::simplify(&e));
    }
    // Hardcode home directory for root and nobody to avoid NSS
    let uid = sys::uid();
    if uid == 0 {
        return Ok(b"/root".to_vec());
    }
    if uid == UID_NOBODY && synthesize_nobody() {
        return Ok(b"/".to_vec());
    }
    // Check the database...
    match sys::passwd_dir(uid)? {
        Some(dir) if usable(&dir) => Ok(path::simplify(&dir)),
        _ => Err(EINVAL),
    }
}

/// `from_home_dir()`: the variable if it names an absolute path, else
/// `suffix` below the home directory.
// port: src/libsystemd/sd-path/sd-path.c from_home_dir tested=path_differential
fn from_home_dir(env: Option<&CStr>, suffix: &[u8]) -> Result<Vec<u8>, i32> {
    if let Some(e) = env.and_then(secure_absolute) {
        return Ok(e);
    }
    Ok(path::join(&get_home_dir()?, suffix))
}

/// A file read line by line, no further than the lines that are asked for
/// need it.
struct Lines {
    file: File,
    /// What was read and not dropped yet, and where the next line starts
    /// in it.
    buf: Vec<u8>,
    pos: usize,
    eof: bool,
}

impl Lines {
    /// How much is read at a time.
    const CHUNK: usize = 4096;

    fn new(file: File) -> Lines {
        Lines { file, buf: Vec::new(), pos: 0, eof: false }
    }

    /// Reads one piece more.
    fn fill(&mut self) -> Result<(), i32> {
        self.buf.drain(..self.pos.min(self.buf.len()));
        self.pos = 0;
        let mut chunk = [0u8; Lines::CHUNK];
        match self.file.read(&mut chunk) {
            Ok(0) => self.eof = true,
            Ok(n) => self.buf.extend_from_slice(chunk.get(..n).unwrap_or_default()),
            Err(e) if e.raw_os_error() == Some(EINTR) => {},
            Err(e) => return Err(io_errno(&e)),
        }
        Ok(())
    }

    /// `read_line(f, LONG_LINE_MAX)`: the next line, `None` at the end.
    fn next(&mut self) -> Result<Option<Vec<u8>>, i32> {
        // An end-of-line marker has at most three bytes, so with that many
        // read from where the line's text ends, or with the end of the
        // file, the line is the one the whole file would give.
        let mut text = 0;
        loop {
            let rest = self.buf.get(self.pos..).unwrap_or_default();
            text = rest.iter().skip(text).position(|c| matches!(c, b'\n' | b'\r' | 0)).map_or(rest.len(), |i| text + i);
            if self.eof || text >= LONG_LINE_MAX || rest.len() >= text + 3 {
                break;
            }
            self.fill()?;
        }
        if self.pos > self.buf.len() {
            return Ok(None);
        }
        match read_line(&self.buf, self.pos, LONG_LINE_MAX) {
            Ok(Some((line, next))) => {
                self.pos = next;
                Ok(Some(line))
            },
            Ok(None) => Ok(None),
            Err(_) => Err(ENOBUFS),
        }
    }
}

/// `from_xdg_user_dir()`: the directory `user-dirs.dirs` in the user's
/// configuration gives for `field`. Without the file or the field it is
/// the home directory, and `Desktop` below it for the desktop.
// port: src/libsystemd/sd-path/sd-path.c from_xdg_user_dir tested=path_differential
fn from_xdg_user_dir(field: &[u8]) -> Result<Vec<u8>, i32> {
    let file = lookup(USER_CONFIGURATION, Some(b"user-dirs.dirs"))?;
    let mut lines = match File::open(OsStr::from_bytes(&file)) {
        Ok(f) => Some(Lines::new(f)),
        Err(e) if io_errno(&e) == ENOENT => None,
        Err(e) => return Err(io_errno(&e)),
    };
    // This is an awful parse, but it follows closely what xdg-user-dirs does upstream
    while let Some(line) = lines.as_mut().map_or(Ok(None), Lines::next)? {
        let (start, end) = strip(&line);
        // Three syntaxes permitted: relative to $HOME, $HOME itself, and absolute path
        match line.get(start..end).and_then(|l| user_dir_line(l, field)) {
            Some(UserDir::Home) => return get_home_dir(),
            Some(UserDir::Below(s)) => return from_home_dir(None, &s),
            Some(UserDir::Absolute(p)) => return Ok(p),
            None => {},
        }
    }
    // The desktop directory defaults to $HOME/Desktop, the others to $HOME
    if field == b"XDG_DESKTOP_DIR" {
        return from_home_dir(None, b"Desktop");
    }
    get_home_dir()
}

/// `get_path()`: the directory of a type that names one.
fn get_path(t: u64) -> Result<Vec<u8>, i32> {
    match source(t) {
        Source::Fixed(p) => Ok(p.to_vec()),
        Source::Tmp(def) => tmp_dir(&|name| by_name(sys::secure_env, name), def),
        Source::HomeBelow { env, suffix } => from_home_dir(env, suffix),
        // from_environment() without a fallback
        Source::Runtime => secure_absolute(c"XDG_RUNTIME_DIR").ok_or(ENXIO),
        Source::Home => get_home_dir(),
        Source::UserDir(field) => from_xdg_user_dir(field),
        Source::ConfigBelow(name) => lookup(USER_CONFIGURATION, Some(name)),
        Source::Unsupported => Err(EOPNOTSUPP),
    }
}

/// `sd_path_lookup()`: the directory of `t` with `suffix` below it. A type
/// that names a list gives its entries with colons between them.
// port: src/libsystemd/sd-path/sd-path.c sd_path_lookup tested=path_differential
pub fn lookup(t: u64, suffix: Option<&[u8]>) -> Result<Vec<u8>, i32> {
    match get_path(t) {
        Ok(p) => Ok(suffixed(&p, suffix)),
        // Fall back to sd_path_lookup_strv
        Err(EOPNOTSUPP) => Ok(join_colon(&lookup_strv(t, suffix)?)),
        Err(e) => Err(e),
    }
}

/// `dir_is_split()`: whether `a` is a directory of its own and not `b`
/// under another name. A directory that cannot be looked at counts as
/// one, unless it is not there.
// port: src/basic/path-util.c dir_is_split
fn dir_is_split(a: &CStr, b: &CStr) -> bool {
    // inode_same(a, b, AT_NO_AUTOMOUNT)
    let same = sys::stat_no_automount(a).and_then(|sa| Ok(inode_same(&sa, &sys::stat_no_automount(b)?)));
    match same {
        Ok(same) => !same,
        Err(e) => e != ENOENT,
    }
}

/// The unit search path of the system manager or of this user's.
fn unit_search(user: bool) -> Result<Vec<Vec<u8>>, i32> {
    let scope = if user { Scope::User } else { Scope::System };
    // $SYSTEMD_UNIT_PATH and $PWD are read with getenv(), the rest is asked
    // of sd_path_lookup(), which reads with secure_getenv().
    let getenv = |name: &str| match name {
        "SYSTEMD_UNIT_PATH" | "PWD" => by_name(sys::env, name),
        _ => by_name(sys::secure_env, name),
    };
    let mut input = LookupPaths::input_with(scope, None, getenv).map_err(|e| io_errno(&e))?;
    let home = get_home_dir();
    input.home_dir = home.as_ref().ok().cloned();
    search_path(&input).map_err(|e| match e {
        PathError::Invalid => EINVAL,
        PathError::NoHome => home.err().unwrap_or(ENXIO),
        PathError::NoCwd(e) => e,
    })
}

/// `get_search()`: the list of a type that names one.
fn get_search(t: u64) -> Result<Vec<Vec<u8>>, i32> {
    let list = |l: &[&[u8]]| l.iter().map(|d| d.to_vec()).collect::<Vec<_>>();
    match search(t) {
        Search::Fixed(l) => Ok(list(l)),
        Search::Env { env_home, home_suffix, env_search, sufficient, defaults } => Ok(search_from_env(
            env_search.and_then(sys::secure_env).as_deref(),
            sufficient,
            &list(defaults),
            env_home.and_then(sys::secure_env).as_deref(),
            sys::secure_env(c"HOME").as_deref(),
            home_suffix,
        )),
        Search::DefaultPath => Ok(default_path(
            SPLIT_BIN && dir_is_split(c"/usr/sbin", c"/usr/bin"),
            SPLIT_BIN && dir_is_split(c"/usr/local/sbin", c"/usr/local/bin"),
        )),
        Search::Units { user } => unit_search(user),
        Search::Generators { user, environment } => {
            let name = if environment { c"SYSTEMD_ENVIRONMENT_GENERATOR_PATH" } else { c"SYSTEMD_GENERATOR_PATH" };
            let cwd = safe_getcwd(|name| by_name(sys::env, name));
            generator_paths(sys::env(name).as_deref(), &cwd, &generator_dirs(user, environment)).map_err(|e| match e {
                PathError::NoCwd(e) => e,
                PathError::Invalid | PathError::NoHome => EINVAL,
            })
        },
        Search::UserCredstore(name) => {
            let mut l = Vec::new();
            for dir in [USER_CONFIGURATION, USER_RUNTIME, USER_LIBRARY_PRIVATE] {
                match lookup(dir, Some(name)) {
                    Ok(p) => l.push(p),
                    Err(ENXIO) => {},
                    Err(e) => return Err(e),
                }
            }
            Ok(l)
        },
        Search::Unsupported => Err(EOPNOTSUPP),
    }
}

/// `sd_path_lookup_strv()`: the list of `t` with `suffix` below each
/// entry. A type that names one directory gives a list of that.
// port: src/libsystemd/sd-path/sd-path.c sd_path_lookup_strv tested=path_differential
pub fn lookup_strv(t: u64, suffix: Option<&[u8]>) -> Result<Vec<Vec<u8>>, i32> {
    match get_search(t) {
        Ok(l) => Ok(extended(&l, suffix)),
        Err(EOPNOTSUPP) => Ok(vec![suffixed(&get_path(t)?, suffix)]),
        Err(e) => Err(e),
    }
}

shim! {
    /// `int sd_path_lookup(uint64_t type, const char *suffix, char **ret)`
    fn sd_path_lookup<'a>(path_type: u64, suffix: OptStr<'a>, ret: OutStr<'a>) -> c_int {
        let Some(mut out) = ret else {
            return -EINVAL;
        };
        let r = lookup(path_type, suffix.map(CStr::to_bytes)).and_then(|p| cstr_out(&p, &mut out));
        match r {
            Ok(()) => 0,
            Err(e) => errno(e),
        }
    }
}

shim! {
    /// `int sd_path_lookup_strv(uint64_t type, const char *suffix, char ***ret)`
    fn sd_path_lookup_strv<'a>(path_type: u64, suffix: OptStr<'a>, ret: OutNames<'a>) -> c_int {
        let Some(mut out) = ret else {
            return -EINVAL;
        };
        let r = lookup_strv(path_type, suffix.map(CStr::to_bytes)).and_then(|l| names_out(&l, &mut out));
        match r {
            Ok(()) => 0,
            Err(e) => errno(e),
        }
    }
}
