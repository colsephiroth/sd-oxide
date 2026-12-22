// SPDX-License-Identifier: LGPL-2.1-or-later
//! The sending half of sd-journal: `sd_journal_sendv()` and the functions
//! around it in `src/libsystemd/sd-journal/journal-send.c`. The datagram
//! goes to `/run/systemd/journal/socket`; a message too large for the
//! socket is written to a sealed memfd whose descriptor is passed instead.
//! `sd_journal_stream_fd()` connects a stream to
//! `/run/systemd/journal/stdout` and writes the header journald expects.
//!
//! The wire bytes are built by [`crate::journal_send::frame`], which Verus
//! checks. This module opens the socket, reads the program name, falls back
//! to the memfd and sends; the variadic entry points (`sd_journal_print()`
//! and the rest) format with the C library's `vsnprintf()`/`vasprintf()` in
//! `variadic.c` and call these. Compared with v263 by `journal_send_differential`.
//!
//! `sd_journal_printv()`, `sd_journal_send()` and their `_with_location`
//! forms are not here: `variadic.c` holds them, as `sd-daemon`'s three
//! variadic functions are.

#![allow(
    clippy::needless_return,
    clippy::single_match,
    clippy::question_mark,
    clippy::collapsible_if,
    clippy::collapsible_else_if
)]

use crate::cabi::IoVecsPtr;
use crate::cabi::OptStr;
use crate::daemon::{self};
use crate::sd_daemon::fd_inc_sndbuf;
use crate::shim;
use crate::sys::{
    self, Fd, AF_UNIX, EAGAIN, EINVAL, EMSGSIZE, ENOBUFS, ENOENT, EREMOTE, SOCK_DGRAM, SOCK_STREAM,
};
use core::ffi::{c_int, CStr};
use sd_verified::utf8::utf8_valid;
use std::os::fd::{IntoRawFd, OwnedFd};

const SNDBUF_SIZE: c_int = 8 * 1024 * 1024;

/// `/run/systemd/journal/socket`, where `sd_journal_sendv()` sends.
const JOURNAL_SOCKET: &[u8] = b"/run/systemd/journal/socket";
/// `/run/systemd/journal/stdout`, the stream `sd_journal_stream_fd()` opens.
const JOURNAL_STDOUT: &[u8] = b"/run/systemd/journal/stdout";
/// `NAME_MAX`.
const NAME_MAX: usize = 255;
/// `LOG_NAMESPACE_MAX = NAME_MAX - (SD_ID128_STRING_MAX - 1) - 1`.
const LOG_NAMESPACE_MAX: usize = NAME_MAX - 32 - 1;

/// `string_is_safe(p, 0)`: not empty, valid UTF-8, no control byte,
/// `0x7f`, backslash, quote or glob character. Used to decide whether the
/// implicit `SYSLOG_IDENTIFIER` is added.
// port: src/basic/string-util.c string_is_safe partial
fn string_is_safe(s: &[u8]) -> bool {
    if s.is_empty() || !utf8_valid(s) {
        return false;
    }
    for &b in s {
        if (1..=0x1f).contains(&b) || b == 0x7f {
            return false;
        }
        if matches!(b, b'\\' | b'"' | b'\'' | b'*' | b'?' | b'[') {
            return false;
        }
    }
    true
}

/// The program's name for `SYSLOG_IDENTIFIER`, or `None` when it is unset
/// or not safe.
fn safe_program_name() -> Option<Vec<u8>> {
    let name = sys::program_invocation_short_name()?;
    if string_is_safe(&name) {
        Some(name)
    } else {
        None
    }
}

/// Opens the journal datagram socket, with its large send buffer.
fn journal_socket() -> Result<OwnedFd, i32> {
    let fd = sys::socket_cloexec(AF_UNIX, SOCK_DGRAM)?;
    let _ = fd_inc_sndbuf(&Fd::from(&fd), SNDBUF_SIZE);
    Ok(fd)
}

/// Sends `wire` as one datagram, with the memfd fallback for a message the
/// socket will not take. `sd_journal_sendv()` from `fd = journal_fd()` on.
fn send_wire(wire: &[u8]) -> Result<(), i32> {
    let addr = daemon::unix_address(JOURNAL_SOCKET)?;
    let fd = journal_socket()?;
    match sys::send_msg(&fd, Some(&addr.bytes), wire, &[]) {
        Ok(_) => return Ok(()),
        // Fail silently if the journal is not there.
        Err(ENOENT) => return Ok(()),
        Err(e) if e != EMSGSIZE && e != ENOBUFS && e != EAGAIN => return Err(e),
        Err(_) => {},
    }
    // Too large: dump the bytes in a sealed memfd and pass its descriptor.
    let buffer = sys::memfd_sealable(c"journal-data")?;
    sys::write_all(&buffer, wire)?;
    sys::memfd_set_sealed(&buffer)?;
    let control = daemon::control(&[buffer.as_raw_fd()], None);
    match sys::send_msg(&fd, Some(&addr.bytes), &[], &control) {
        Ok(_) => Ok(()),
        Err(ENOENT) => Ok(()),
        Err(e) => Err(e),
    }
}

/// The body of `sd_journal_sendv()` for fields already gathered as slices.
/// 0 on success, a negative errno otherwise.
fn sendv(fields: &[&[u8]]) -> c_int {
    let prog = safe_program_name();
    let wire = match crate::journal_send::frame(fields, prog.as_deref()) {
        Ok(w) => w,
        Err(e) => return -e,
    };
    match send_wire(&wire) {
        Ok(()) => 0,
        Err(e) => -e,
    }
}

use std::os::fd::AsRawFd;

shim! {
    // The variadic entry points of `variadic.c` format their arguments
    // with `vasprintf()`, which stays C, then hand the fields to the
    // functions here; so what they do beyond the formatting is ported.
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_print tested=journal_send_differential
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_printv tested=journal_send_differential
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_send tested=journal_send_differential
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_sendv tested=journal_send_differential
    fn sd_journal_sendv<'a>(iov: IoVecsPtr<'a>, n: c_int) -> c_int {
        if iov.is_null() || n <= 0 {
            return -EINVAL;
        }
        match iov.slices(n as usize) {
            Some(fields) => sendv(&fields),
            None => -EINVAL,
        }
    }
}

shim! {
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_print_with_location tested=journal_send_differential
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_printv_with_location tested=journal_send_differential
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_send_with_location tested=journal_send_differential
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_sendv_with_location tested=journal_send_differential
    fn sd_journal_sendv_with_location<'a>(
        file: OptStr<'a>,
        line: OptStr<'a>,
        func: OptStr<'a>,
        iov: IoVecsPtr<'a>,
        n: c_int,
    ) -> c_int {
        if iov.is_null() || n <= 0 {
            return -EINVAL;
        }
        let Some(mut fields) = iov.slices(n as usize) else {
            return -EINVAL;
        };
        let code_func = alloca_code_func(func);
        // file and line are already "CODE_FILE=…"/"CODE_LINE=…" (the macros
        // in sd-journal.h add the prefix); CODE_FUNC= is added here.
        fields.push(cstr_bytes(file));
        fields.push(cstr_bytes(line));
        fields.push(&code_func);
        sendv(&fields)
    }
}

/// The bytes of an optional C string, empty when NULL. A NULL field makes
/// [`sendv`] return `EINVAL`, as `IOVEC_MAKE_STRING(NULL)` does upstream.
fn cstr_bytes(s: Option<&CStr>) -> &[u8] {
    match s {
        Some(s) => s.to_bytes(),
        None => b"",
    }
}

/// `ALLOCA_CODE_FUNC(f, func)`: `CODE_FUNC=` and the function name.
fn alloca_code_func(func: Option<&CStr>) -> Vec<u8> {
    let mut v = b"CODE_FUNC=".to_vec();
    if let Some(f) = func {
        v.extend_from_slice(f.to_bytes());
    }
    v
}

/// `fill_iovec_perror_and_send()`: the saved errno's message as a
/// `MESSAGE=` field, `PRIORITY=3` and `ERRNO=`, after the location fields.
fn perror_send(saved_errno: i32, message: Option<&CStr>, prefix: &[&[u8]]) -> c_int {
    let text = sys::strerror(saved_errno);
    let mut buffer = b"MESSAGE=".to_vec();
    match message {
        Some(m) if !m.to_bytes().is_empty() => {
            buffer.extend_from_slice(m.to_bytes());
            buffer.extend_from_slice(b": ");
        },
        _ => {},
    }
    buffer.extend_from_slice(&text);
    let mut error = b"ERRNO=".to_vec();
    error.extend_from_slice(decimal(saved_errno).as_slice());

    let mut fields: Vec<&[u8]> = Vec::with_capacity(prefix.len() + 3);
    for p in prefix {
        fields.push(p);
    }
    fields.push(b"PRIORITY=3");
    fields.push(&buffer);
    fields.push(&error);
    sendv(&fields)
}

/// A non-negative integer as ASCII digits.
fn decimal(n: i32) -> Vec<u8> {
    let mut v = n.to_string().into_bytes();
    if v.is_empty() {
        v.push(b'0');
    }
    v
}

shim! {
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_perror tested=journal_send_differential
    fn sd_journal_perror<'a>(message: OptStr<'a>) -> c_int {
        let saved = sys::last_errno();
        perror_send(saved, message, &[])
    }
}

shim! {
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_perror_with_location tested=journal_send_differential
    fn sd_journal_perror_with_location<'a>(
        file: OptStr<'a>,
        line: OptStr<'a>,
        func: OptStr<'a>,
        message: OptStr<'a>,
    ) -> c_int {
        let saved = sys::last_errno();
        let code_func = alloca_code_func(func);
        let prefix: [&[u8]; 3] = [cstr_bytes(file), cstr_bytes(line), &code_func];
        perror_send(saved, message, &prefix)
    }
}

/// `log_namespace_name_valid()`: `string_is_safe(STRING_FILENAME)`, at most
/// `LOG_NAMESPACE_MAX`, and a valid unit instance.
// port: src/basic/syslog-util.c log_namespace_name_valid
fn log_namespace_name_valid(s: &[u8]) -> bool {
    if s.is_empty() || !utf8_valid(s) {
        return false;
    }
    // string_is_safe baseline (STRING_FILENAME keeps the same byte rules).
    for &b in s {
        if (1..=0x1f).contains(&b) || b == 0x7f {
            return false;
        }
        if matches!(b, b'\\' | b'"' | b'\'' | b'*' | b'?' | b'[') {
            return false;
        }
    }
    // filename_is_valid: not "." or "..", no '/', at most NAME_MAX.
    if s == b"." || s == b".." || s.contains(&b'/') || s.len() > NAME_MAX {
        return false;
    }
    if s.len() > LOG_NAMESPACE_MAX {
        return false;
    }
    // unit_instance_is_valid: every byte in "@" + alphanumerics + ":-_.\".
    s.iter().all(|&b| b == b'@' || b.is_ascii_alphanumeric() || matches!(b, b':' | b'-' | b'_' | b'.' | b'\\'))
}

/// `journal_stream_path()`: the stdout socket for the namespace, or `None`
/// (→ `EINVAL`) for a name that is not valid.
fn journal_stream_path(name_space: Option<&[u8]>) -> Option<Vec<u8>> {
    match name_space {
        None => Some(JOURNAL_STDOUT.to_vec()),
        Some(ns) if log_namespace_name_valid(ns) => {
            let mut p = b"/run/systemd/journal.".to_vec();
            p.extend_from_slice(ns);
            p.extend_from_slice(b"/stdout");
            Some(p)
        },
        Some(_) => None,
    }
}

/// The body of `sd_journal_stream_fd_with_namespace()`: the connected,
/// write-only stream with journald's header written, or a negative errno.
fn stream_fd(name_space: Option<&CStr>, identifier: Option<&CStr>, priority: c_int, level_prefix: c_int) -> c_int {
    if !(0..=7).contains(&priority) {
        return -EINVAL;
    }
    let mut ns = name_space.map(CStr::to_bytes);
    if let Some(n) = ns {
        // If $LOG_NAMESPACE is set we are already in the namespace's mount
        // namespace: a matching name uses the standard path, another is a
        // mismatch.
        if let Some(env) = sys::secure_env(c"LOG_NAMESPACE") {
            if env != n {
                return -EREMOTE;
            }
            ns = None;
        }
    }
    let Some(path) = journal_stream_path(ns) else {
        return -EINVAL;
    };
    let fd = match sys::socket_cloexec(AF_UNIX, SOCK_STREAM) {
        Ok(fd) => fd,
        Err(e) => return -e,
    };
    let addr = match daemon::unix_address(&path) {
        Ok(a) => a,
        Err(e) => return -e,
    };
    if let Err(e) = sys::connect_addr(&fd, &addr.bytes) {
        return -e;
    }
    if let Err(e) = sys::shutdown_read(&fd) {
        return -e;
    }
    let _ = fd_inc_sndbuf(&Fd::from(&fd), SNDBUF_SIZE);

    let id = identifier.map_or(&b""[..], CStr::to_bytes);
    let mut header = Vec::with_capacity(id.len() + 13);
    header.extend_from_slice(id);
    header.push(b'\n'); // identifier
    header.push(b'\n'); // unit id
    header.push(b'0' + priority as u8);
    header.push(b'\n');
    header.push(b'0' + u8::from(level_prefix != 0));
    header.push(b'\n');
    header.extend_from_slice(b"0\n0\n0\n"); // the three remaining fields

    if let Err(e) = sys::write_all(&fd, &header) {
        return -e;
    }
    fd.into_raw_fd()
}

shim! {
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_stream_fd_with_namespace tested=journal_send_differential
    fn sd_journal_stream_fd_with_namespace<'a>(
        name_space: OptStr<'a>,
        identifier: OptStr<'a>,
        priority: c_int,
        level_prefix: c_int,
    ) -> c_int {
        stream_fd(name_space, identifier, priority, level_prefix)
    }
}

shim! {
    // port: src/libsystemd/sd-journal/journal-send.c sd_journal_stream_fd tested=journal_send_differential
    fn sd_journal_stream_fd<'a>(identifier: OptStr<'a>, priority: c_int, level_prefix: c_int) -> c_int {
        stream_fd(None, identifier, priority, level_prefix)
    }
}
