// SPDX-License-Identifier: LGPL-2.1-or-later
//! The exported functions of systemd v263's
//! `src/libsystemd/sd-id128/sd-id128.c`, under upstream's names and
//! prototypes (`src/systemd/sd-id128.h`): all twelve that
//! `libsystemd.sym` lists.
//!
//! Text and values are `sd_verified::id128`; this module reads the files,
//! the environment and the keyring around it and holds no `unsafe`.
//!
//! Behaviour at the edges, compared with the C code:
//!
//! - the machine, boot and invocation IDs are cached per thread once
//!   read, as upstream's `thread_local` variables do;
//! - `sd_id128_randomize()` uses `getrandom(GRND_INSECURE)` and then
//!   `/dev/urandom` like upstream. Upstream's last resort, a hash of
//!   times, ids and `AT_RANDOM`, is replaced by a hash of the time, the
//!   pid and a counter: never reached on a kernel that has either source;
//! - where upstream's `assert_return()` logs before it returns the error,
//!   nothing is logged.
// `unsafe` is denied crate-wide; `shim!` allows it for `no_mangle` alone and
// forbids it in each body.

use crate::cabi::{ret_out, Id128, OptStr, Out, OutBuf, OutVal};
use crate::shim;
use crate::sys::{self, Fd, EACCES, EAFNOSUPPORT, EINVAL, EIO, ENOENT, ENOKEY, ENOMEDIUM, ENOPROTOOPT, ENOSYS, ENOTTY, ENXIO, EOPNOTSUPP, EPERM, EPFNOSUPPORT, EPROTONOSUPPORT, ESOCKTNOSUPPORT, EUCLEAN};
use core::ffi::{c_char, c_int};
use sd_verified::id128::{self, ReadFlags};
use sd_verified::sha256::Sha256;
use std::cell::Cell;
use std::fs::File;
use std::io::Read;
use std::os::fd::OwnedFd;
use std::os::unix::fs::OpenOptionsExt;

const O_NOCTTY: c_int = 0o400;
const O_PATH: c_int = 0o10000000;

/// `ERRNO_IS_NOT_SUPPORTED()`.
// port: src/basic/errno-util.h ERRNO_IS_NEG_NOT_SUPPORTED
pub fn errno_is_not_supported(e: i32) -> bool {
    matches!(e, EOPNOTSUPP | ENOTTY | ENOSYS | EAFNOSUPPORT | EPFNOSUPPORT | EPROTONOSUPPORT | ESOCKTNOSUPPORT | ENOPROTOOPT)
}

/// `ERRNO_IS_PRIVILEGE()`.
// port: src/basic/errno-util.h ERRNO_IS_NEG_PRIVILEGE
pub fn errno_is_privilege(e: i32) -> bool {
    matches!(e, EACCES | EPERM)
}

fn io_errno(e: &std::io::Error) -> i32 {
    match e.raw_os_error() {
        Some(e) if 0 < e && e < 4096 => e,
        _ => EIO,
    }
}

/// The end of a function that returns 0 and an ID through `ret`, or a
/// negative errno value.
fn ret_id(r: Result<[u8; 16], i32>, ret: Option<OutVal<'_, Id128>>) -> c_int {
    ret_out(0, r.map(Id128::from_bytes), ret)
}

/// `id128_read()`: the ID in the file at `path`, which is read like
/// upstream's `loop_read()` of a buffer of 38 bytes.
// port: src/libsystemd/sd-id128/id128-util.c id128_read_at partial
pub fn read_id_file(path: &str, flags: &ReadFlags) -> Result<[u8; 16], i32> {
    let mut f = std::fs::OpenOptions::new().read(true).custom_flags(O_NOCTTY).open(path).map_err(|e| io_errno(&e))?;
    let mut buf = [0u8; 38];
    let mut n = 0;
    while let Some(rest) = buf.get_mut(n..).filter(|r| !r.is_empty()) {
        match f.read(rest) {
            Ok(0) => break,
            Ok(k) => n += k,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {},
            Err(e) => {
                if n > 0 {
                    break;
                }
                return Err(io_errno(&e));
            },
        }
    }
    id128::read_contents(buf.get(..n).unwrap_or(&[]), flags)
}

thread_local! {
    static MACHINE_ID: Cell<[u8; 16]> = const { Cell::new([0; 16]) };
    static BOOT_ID: Cell<[u8; 16]> = const { Cell::new([0; 16]) };
    static INVOCATION_ID: Cell<[u8; 16]> = const { Cell::new([0; 16]) };
    static FALLBACK_COUNTER: Cell<u64> = const { Cell::new(0) };
}

/// An ID that is read once per thread and kept.
fn cached(cell: &'static std::thread::LocalKey<Cell<[u8; 16]>>, get: impl FnOnce() -> Result<[u8; 16], i32>) -> Result<[u8; 16], i32> {
    let saved = cell.get();
    if !id128::is_null(&saved) {
        return Ok(saved);
    }
    let id = get()?;
    cell.set(id);
    Ok(id)
}

// port: src/libsystemd/sd-id128/sd-id128.c sd_id128_get_machine
fn get_machine() -> Result<[u8; 16], i32> {
    cached(&MACHINE_ID, || read_id_file("/etc/machine-id", &ReadFlags { plain: true, uuid: false, refuse_null: true }))
}

/// `proc_mounted()`: whether `/proc/` is a procfs; `Err` for what
/// upstream returns as a negative value other than "no".
// port: src/basic/stat-util.c proc_mounted
fn proc_mounted() -> Result<bool, i32> {
    match std::fs::OpenOptions::new().read(true).custom_flags(O_PATH).open("/proc/") {
        Ok(f) => {
            let fd = OwnedFd::from(f);
            Ok(sys::fstatfs_type(&Fd::from(&fd))? == sys::PROC_SUPER_MAGIC)
        },
        Err(e) if io_errno(&e) == ENOENT => Ok(false),
        Err(e) => Err(io_errno(&e)),
    }
}

// port: src/libsystemd/sd-id128/sd-id128.c id128_get_boot
// port: src/libsystemd/sd-id128/sd-id128.c sd_id128_get_boot tested=id128_differential
fn get_boot() -> Result<[u8; 16], i32> {
    cached(&BOOT_ID, || {
        match read_id_file("/proc/sys/kernel/random/boot_id", &ReadFlags { plain: false, uuid: true, refuse_null: true }) {
            Err(ENOENT) if proc_mounted() == Ok(false) => Err(ENOSYS),
            r => r,
        }
    })
}

// port: src/libsystemd/sd-id128/sd-id128.c get_invocation_from_environment tested=id128_differential
fn invocation_from_environment() -> Result<[u8; 16], i32> {
    let e = sys::secure_env(c"INVOCATION_ID").ok_or(ENXIO)?;
    id128::from_string(&e).ok_or(EUCLEAN)
}

fn invocation_from_keyring() -> Result<[u8; 16], i32> {
    let key = match sys::request_user_key(c"invocation_id") {
        Ok(key) => key,
        // Keyring support not available? Keyring access locked down? No
        // invocation key stored?
        Err(e) if errno_is_not_supported(e) || errno_is_privilege(e) || e == ENOKEY => return Err(ENXIO),
        Err(e) => return Err(e),
    };
    let description = sys::keyring_describe(key)?;
    crate::daemon::invocation_key_check(&description)?;
    let (size, id) = sys::keyring_read16(key)?;
    if size != 16 {
        return Err(EUCLEAN);
    }
    Ok(id)
}

// port: src/libsystemd/sd-id128/sd-id128.c sd_id128_get_invocation tested=id128_differential
fn get_invocation() -> Result<[u8; 16], i32> {
    cached(&INVOCATION_ID, || {
        let id = match invocation_from_environment() {
            Err(ENXIO) => invocation_from_keyring()?,
            r => r?,
        };
        if id128::is_null(&id) {
            return Err(ENOMEDIUM);
        }
        Ok(id)
    })
}

/// `random_bytes()` for 16 bytes.
// port: src/basic/random-util.c random_bytes partial
fn random_id() -> [u8; 16] {
    let mut id = [0u8; 16];
    let mut done = 0;
    while let Some(rest) = id.get_mut(done..).filter(|r| !r.is_empty()) {
        let l = sys::getrandom_insecure(rest);
        if l <= 0 {
            break;
        }
        done += l as usize;
    }
    if done == 16 {
        return id;
    }
    let rest = id.get_mut(done..).unwrap_or(&mut []);
    if let Ok(mut f) = File::open("/dev/urandom") {
        if f.read_exact(rest).is_ok() {
            return id;
        }
    }
    // Neither source: not random, only different from call to call.
    let counter = FALLBACK_COUNTER.get();
    FALLBACK_COUNTER.set(counter.wrapping_add(1));
    let mut h = Sha256::new();
    h.update(b"systemd fallback random bytes v1");
    h.update(&counter.to_ne_bytes());
    h.update(&std::process::id().to_ne_bytes());
    if let Ok(t) = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH) {
        h.update(&t.as_nanos().to_ne_bytes());
    }
    let digest = h.finish();
    for (dst, src) in rest.iter_mut().zip(digest.iter()) {
        *dst = *src;
    }
    id
}

fn app_specific(base: Result<[u8; 16], i32>, app_id: [u8; 16], ret: Option<OutVal<'_, Id128>>) -> c_int {
    // assert_return(ret, -EINVAL) comes first in each of these.
    if ret.is_none() {
        return -EINVAL;
    }
    let r = base.and_then(|base| {
        if id128::is_null(&app_id) {
            return Err(ENXIO);
        }
        Ok(id128::app_specific(&base, &app_id))
    });
    ret_id(r, ret)
}

fn with_nul<const N: usize, const M: usize>(digits: [u8; N]) -> [u8; M] {
    let mut b = [0u8; M];
    for (dst, src) in b.iter_mut().zip(digits.iter()) {
        *dst = *src;
    }
    b
}

shim! {
    /// `char *sd_id128_to_string(sd_id128_t id, char s[static SD_ID128_STRING_MAX])`
    fn sd_id128_to_string<'a>(id: Id128, s: OutBuf<'a, 33>) -> *mut c_char {
        s.fill(with_nul::<32, 33>(id128::to_string(&id)))
    }
}

shim! {
    /// `char *sd_id128_to_uuid_string(sd_id128_t id, char s[static SD_ID128_UUID_STRING_MAX])`
    fn sd_id128_to_uuid_string<'a>(id: Id128, s: OutBuf<'a, 37>) -> *mut c_char {
        s.fill(with_nul::<36, 37>(id128::to_uuid_string(&id)))
    }
}

shim! {
    /// `int sd_id128_from_string(const char *s, sd_id128_t *ret)`
    fn sd_id128_from_string<'a>(s: OptStr<'a>, ret: Out<'a, Id128>) -> c_int {
        let Some(s) = s else {
            return -EINVAL;
        };
        ret_id(id128::from_string(s.to_bytes()).ok_or(EINVAL), ret)
    }
}

shim! {
    /// `int sd_id128_string_equal(const char *s, sd_id128_t id)`
    // port: src/libsystemd/sd-id128/sd-id128.c sd_id128_string_equal tested=id128_differential
    fn sd_id128_string_equal<'a>(s: OptStr<'a>, id: Id128) -> c_int {
        let Some(s) = s else {
            return 0;
        };
        match id128::from_string(s.to_bytes()) {
            Some(parsed) => c_int::from(parsed == id),
            None => -EINVAL,
        }
    }
}

shim! {
    /// `int sd_id128_get_machine(sd_id128_t *ret)`
    fn sd_id128_get_machine<'a>(ret: Out<'a, Id128>) -> c_int {
        ret_id(get_machine(), ret)
    }
}

shim! {
    /// `int sd_id128_get_boot(sd_id128_t *ret)`
    fn sd_id128_get_boot<'a>(ret: Out<'a, Id128>) -> c_int {
        ret_id(get_boot(), ret)
    }
}

shim! {
    /// `int sd_id128_get_invocation(sd_id128_t *ret)`
    fn sd_id128_get_invocation<'a>(ret: Out<'a, Id128>) -> c_int {
        ret_id(get_invocation(), ret)
    }
}

shim! {
    /// `int sd_id128_randomize(sd_id128_t *ret)`
    // port: src/libsystemd/sd-id128/sd-id128.c sd_id128_randomize tested=id128_differential
    fn sd_id128_randomize<'a>(ret: Out<'a, Id128>) -> c_int {
        if ret.is_none() {
            return -EINVAL;
        }
        ret_id(Ok(id128::make_v4_uuid(random_id())), ret)
    }
}

shim! {
    /// `int sd_id128_get_app_specific(sd_id128_t base, sd_id128_t app_id, sd_id128_t *ret)`
    fn sd_id128_get_app_specific<'a>(base: Id128, app_id: Id128, ret: Out<'a, Id128>) -> c_int {
        app_specific(Ok(base), app_id, ret)
    }
}

shim! {
    /// `int sd_id128_get_machine_app_specific(sd_id128_t app_id, sd_id128_t *ret)`
    // port: src/libsystemd/sd-id128/sd-id128.c sd_id128_get_machine_app_specific
    fn sd_id128_get_machine_app_specific<'a>(app_id: Id128, ret: Out<'a, Id128>) -> c_int {
        if ret.is_none() {
            return -EINVAL;
        }
        app_specific(get_machine(), app_id, ret)
    }
}

shim! {
    /// `int sd_id128_get_boot_app_specific(sd_id128_t app_id, sd_id128_t *ret)`
    // port: src/libsystemd/sd-id128/sd-id128.c sd_id128_get_boot_app_specific tested=id128_differential
    fn sd_id128_get_boot_app_specific<'a>(app_id: Id128, ret: Out<'a, Id128>) -> c_int {
        if ret.is_none() {
            return -EINVAL;
        }
        app_specific(get_boot(), app_id, ret)
    }
}

shim! {
    /// `int sd_id128_get_invocation_app_specific(sd_id128_t app_id, sd_id128_t *ret)`
    // port: src/libsystemd/sd-id128/sd-id128.c sd_id128_get_invocation_app_specific tested=id128_differential
    fn sd_id128_get_invocation_app_specific<'a>(app_id: Id128, ret: Out<'a, Id128>) -> c_int {
        if ret.is_none() {
            return -EINVAL;
        }
        app_specific(get_invocation(), app_id, ret)
    }
}
