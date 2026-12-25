// SPDX-License-Identifier: LGPL-2.1-or-later
//! Socket addresses for the `[Socket]` `Listen*=` keys: the part of
//! `socket_address_parse_and_warn()` and `socket_port_to_address()` that
//! `config_parse_socket_listen()` reaches, as far as `systemctl show`'s
//! `Listen=` `a(ss)` property needs them. Ports of
//! `src/shared/socket-netlink.c` (`socket_address_parse()`,
//! `socket_address_parse_netlink()`,
//! `in_addr_port_ifindex_name_from_string_auto()`),
//! `src/basic/socket-util.c` (`socket_address_parse_unix()`,
//! `socket_address_parse_vsock()`, `sockaddr_un_set_path()`,
//! `sockaddr_pretty()`, the `netlink_family` string table) and
//! `src/basic/in-addr-util.c` (`in_addr_from_string()` via `inet_pton`,
//! `in_addr_to_string()` via `inet_ntop`).
//!
//! Plain Rust, compared with v263 by `tests/settings_differential.rs`; it is
//! not in the Verus scope.
//!
//! An IPv6 address needs the host to support IPv6
//! (`socket_ipv6_is_supported()`, `/proc/net/if_inet6`). Where it does not,
//! the address is dropped with [`SocketError::Unsupported`] and no warning
//! (`-EAFNOSUPPORT`). The IPv6 scope-id form (`[fe80::1%eth0]:53`), which
//! upstream resolves against the running kernel, is not ported: a value with
//! a `%` is refused as a parse failure (a warning), as is one with a `#`
//! server-name suffix, which `config_parse_socket_listen()` passes
//! `ret_server_name = NULL` and so always rejects.

use crate::dropin::cescape;
use crate::parse::{self, AtoFlags};
use crate::words::{extract_first_word, ExtractFlags};

/// `sizeof(((struct sockaddr_un*)0)->sun_path)`.
const SUN_PATH_MAX: usize = 108;

/// The address family of a parsed socket address, as far as the
/// `ListenSequentialPacket=` check and `socket_find_symlink_target()` need
/// it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Family {
    Unix,
    Inet,
    Vsock,
}

/// A parsed, rendered `Listen*=` socket address.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Parsed {
    pub family: Family,
    /// The address as `socket_port_to_address()` renders it for
    /// `systemctl show`.
    pub address: Vec<u8>,
    /// `socket_address_get_path()`: the file-system path of a non-abstract
    /// `AF_UNIX` address, `None` otherwise. Used to count symlink targets.
    pub fs_path: Option<Vec<u8>>,
}

/// Why a `Listen*=` socket value did not yield a port.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SocketError {
    /// A parse failure `config_parse_socket_listen()` logs a warning for.
    Invalid,
    /// `-EAFNOSUPPORT`: an IPv6 address on a host without IPv6. Dropped
    /// without a warning.
    Unsupported,
}

/// `AtoFlags` with nothing refused (plain `safe_atou()`).
fn plain_flags() -> AtoFlags {
    AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: false }
}

/// The value of one hex digit.
fn hexval(c: u8) -> Option<u32> {
    match c {
        b'0'..=b'9' => Some(u32::from(c - b'0')),
        b'a'..=b'f' => Some(u32::from(c - b'a') + 10),
        b'A'..=b'F' => Some(u32::from(c - b'A') + 10),
        _ => None,
    }
}

/// `inet_pton(AF_INET, s, ...)`: strict dotted-decimal, exactly four octets
/// of 0..=255, no leading zeros.
pub fn inet_pton4(s: &[u8]) -> Option<[u8; 4]> {
    let mut octets: Vec<u8> = Vec::new();
    let mut cur: u16 = 0;
    let mut saw_digit = false;
    for &ch in s {
        if ch.is_ascii_digit() {
            if saw_digit && cur == 0 {
                return None; // a leading zero
            }
            cur = cur * 10 + u16::from(ch - b'0');
            if cur > 255 {
                return None;
            }
            if !saw_digit {
                if octets.len() >= 4 {
                    return None;
                }
                saw_digit = true;
                octets.push(0);
            }
            if let Some(last) = octets.last_mut() {
                *last = cur as u8;
            }
        } else if ch == b'.' && saw_digit {
            if octets.len() == 4 {
                return None;
            }
            saw_digit = false;
            cur = 0;
        } else {
            return None;
        }
    }
    if octets.len() != 4 {
        return None;
    }
    let mut out = [0u8; 4];
    for (o, v) in out.iter_mut().zip(octets) {
        *o = v;
    }
    Some(out)
}

/// `inet_pton(AF_INET6, s, ...)`.
pub fn inet_pton6(src: &[u8]) -> Option<[u8; 16]> {
    let mut tp: Vec<u8> = Vec::new();
    let mut colonp: Option<usize> = None;
    let mut saw_xdigit = false;
    let mut val: u32 = 0;
    // A leading ':' is only allowed as part of "::".
    let mut start = 0usize;
    if src.first() == Some(&b':') {
        if src.get(1) != Some(&b':') {
            return None;
        }
        start = 1;
    }
    let mut curtok = start;
    let mut i = start;
    while let Some(&ch) = src.get(i) {
        i += 1;
        if let Some(d) = hexval(ch) {
            val = (val << 4) | d;
            if val > 0xffff {
                return None;
            }
            saw_xdigit = true;
            continue;
        }
        if ch == b':' {
            curtok = i;
            if !saw_xdigit {
                if colonp.is_some() {
                    return None;
                }
                colonp = Some(tp.len());
                continue;
            }
            src.get(i)?; // a trailing single ':' is rejected
            if tp.len() + 2 > 16 {
                return None;
            }
            tp.push((val >> 8) as u8);
            tp.push((val & 0xff) as u8);
            saw_xdigit = false;
            val = 0;
            continue;
        }
        if ch == b'.' && tp.len() + 4 <= 16 {
            if let Some(v4) = inet_pton4(src.get(curtok..)?) {
                tp.extend_from_slice(&v4);
                saw_xdigit = false;
                break;
            }
        }
        return None;
    }
    if saw_xdigit {
        if tp.len() + 2 > 16 {
            return None;
        }
        tp.push((val >> 8) as u8);
        tp.push((val & 0xff) as u8);
    }
    if let Some(cp) = colonp {
        if tp.len() == 16 {
            return None;
        }
        let zeros = 16 - tp.len();
        let mut result: Vec<u8> = Vec::with_capacity(16);
        result.extend_from_slice(tp.get(..cp)?);
        result.resize(result.len() + zeros, 0);
        result.extend_from_slice(tp.get(cp..)?);
        tp = result;
    }
    if tp.len() != 16 {
        return None;
    }
    let mut out = [0u8; 16];
    for (o, v) in out.iter_mut().zip(tp) {
        *o = v;
    }
    Some(out)
}

/// `inet_ntop(AF_INET6, ...)`: the canonical text with the longest run of
/// zero groups compressed to `::`. Only reached where the host supports
/// IPv6 (not the reference environment), so it is exercised by this module's
/// own tests rather than the differential test.
pub fn inet_ntop6(addr: &[u8; 16]) -> Vec<u8> {
    let words: Vec<u32> = (0..8)
        .map(|i| {
            let hi = addr.get(i * 2).copied().unwrap_or(0);
            let lo = addr.get(i * 2 + 1).copied().unwrap_or(0);
            (u32::from(hi) << 8) | u32::from(lo)
        })
        .collect();
    // The longest run of zero groups of length >= 2.
    let (mut best_base, mut best_len): (Option<usize>, usize) = (None, 0);
    let (mut cur_base, mut cur_len): (Option<usize>, usize) = (None, 0);
    for (i, w) in words.iter().enumerate() {
        if *w == 0 {
            match cur_base {
                None => {
                    cur_base = Some(i);
                    cur_len = 1;
                }
                Some(_) => cur_len += 1,
            }
        } else if let Some(cb) = cur_base.take() {
            if best_base.is_none() || cur_len > best_len {
                best_base = Some(cb);
                best_len = cur_len;
            }
            cur_len = 0;
        }
    }
    if let Some(cb) = cur_base {
        if best_base.is_none() || cur_len > best_len {
            best_base = Some(cb);
            best_len = cur_len;
        }
    }
    if best_len < 2 {
        best_base = None;
    }
    let in_best = |i: usize| best_base.is_some_and(|b| i >= b && i < b + best_len);
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0usize;
    while i < 8 {
        if in_best(i) {
            if Some(i) == best_base {
                out.push(b':');
            }
            i += 1;
            continue;
        }
        if i != 0 {
            out.push(b':');
        }
        // An IPv4 tail for ::ffff:x and the like.
        if i == 6
            && best_base == Some(0)
            && (best_len == 6
                || (best_len == 7 && words.get(7) != Some(&1))
                || (best_len == 5 && words.get(5) == Some(&0xffff)))
        {
            let a = addr.get(12).copied().unwrap_or(0);
            let b = addr.get(13).copied().unwrap_or(0);
            let c = addr.get(14).copied().unwrap_or(0);
            let d = addr.get(15).copied().unwrap_or(0);
            out.extend_from_slice(format!("{a}.{b}.{c}.{d}").as_bytes());
            break;
        }
        out.extend_from_slice(format!("{:x}", words.get(i).copied().unwrap_or(0)).as_bytes());
        i += 1;
    }
    if best_base.is_some_and(|b| b + best_len == 8) {
        out.push(b':');
    }
    out
}

/// `parse_ip_port()`: a decimal (C-guess base) port of 1..=65535, else
/// `None`.
fn parse_ip_port(s: &[u8]) -> Option<u16> {
    let flags = AtoFlags { refuse_plus_minus: false, refuse_leading_zero: false, refuse_leading_whitespace: true };
    match parse::safe_atou(s, 0, &flags, 65535) {
        Ok(0) | Err(_) => None,
        Ok(v) => Some(v as u16),
    }
}

/// `socket_address_parse_unix()` plus `sockaddr_un_set_path()` and the
/// `AF_UNIX` branch of `sockaddr_pretty()`. `s` starts with `/` or `@`.
fn parse_unix(s: &[u8]) -> Option<Parsed> {
    if s.len() < 2 {
        return None;
    }
    // sockaddr_un_set_path(): the path and its trailing NUL must fit.
    if s.len() + 1 > SUN_PATH_MAX {
        return None;
    }
    if s.first() == Some(&b'@') {
        let mut address = vec![b'@'];
        address.extend_from_slice(&cescape(s.get(1..).unwrap_or_default()));
        Some(Parsed { family: Family::Unix, address, fs_path: None })
    } else {
        Some(Parsed { family: Family::Unix, address: cescape(s), fs_path: Some(s.to_vec()) })
    }
}

/// `vsock_parse_cid()`.
fn vsock_parse_cid(s: &[u8]) -> Option<u32> {
    match s {
        b"hypervisor" => Some(0),
        b"local" => Some(1),
        b"host" => Some(2),
        b"any" | b"-1" => Some(u32::MAX),
        _ => parse::safe_atou(s, 0, &plain_flags(), u64::from(u32::MAX)).ok().map(|v| v as u32),
    }
}

/// `socket_address_parse_vsock()` plus the `AF_VSOCK` branch of
/// `sockaddr_pretty()`. `None` means no `vsock` prefix (`-EPROTO`, try an IP
/// address next); `Some(Err)` is a definite parse failure.
fn parse_vsock(s: &[u8]) -> Option<Result<Parsed, SocketError>> {
    let rest = [b"vsock:".as_slice(), b"vsock-dgram:", b"vsock-seqpacket:", b"vsock-stream:"]
        .iter()
        .find_map(|p| s.strip_prefix(*p))?;
    let Some(colon) = rest.iter().position(|&c| c == b':') else {
        return Some(Err(SocketError::Invalid));
    };
    let cid_str = rest.get(..colon).unwrap_or_default();
    let port_str = rest.get(colon + 1..).unwrap_or_default();
    // vsock_parse_port(): an unsigned, but not VMADDR_PORT_ANY (UINT32_MAX).
    let port = match parse::safe_atou(port_str, 0, &plain_flags(), u64::from(u32::MAX)) {
        Ok(p) if p != u64::from(u32::MAX) => p as u32,
        _ => return Some(Err(SocketError::Invalid)),
    };
    let cid = if cid_str.is_empty() {
        u32::MAX
    } else {
        match vsock_parse_cid(cid_str) {
            Some(c) => c,
            None => return Some(Err(SocketError::Invalid)),
        }
    };
    let address = if cid == u32::MAX {
        format!("vsock::{port}").into_bytes()
    } else {
        format!("vsock:{cid}:{port}").into_bytes()
    };
    Some(Ok(Parsed { family: Family::Vsock, address, fs_path: None }))
}

/// `a.b.c.d:port` the way the `AF_INET` branch of `sockaddr_pretty()` prints
/// it.
fn render_inet4(octets: [u8; 4], port: u16) -> Vec<u8> {
    format!("{}.{}.{}.{}:{}", octets[0], octets[1], octets[2], octets[3], port).into_bytes()
}

/// `[addr]:port` the way the `AF_INET6` branch of `sockaddr_pretty()` prints
/// it (without a scope id, which this port does not accept).
fn render_inet6(addr: &[u8; 16], port: u16) -> Vec<u8> {
    let mut out = vec![b'['];
    out.extend_from_slice(&inet_ntop6(addr));
    out.extend_from_slice(format!("]:{port}").as_bytes());
    out
}

/// `socket_address_parse_and_warn()` plus `socket_port_to_address()` for the
/// `ListenStream=`/`ListenDatagram=`/`ListenSequentialPacket=` keys: an
/// `AF_UNIX` path or abstract name, an `AF_VSOCK` address, a bare port, or an
/// IP `host:port`. `ipv6` is `socket_ipv6_is_supported()`.
pub fn parse_socket(s: &[u8], ipv6: bool) -> Result<Parsed, SocketError> {
    // socket_address_parse_unix(): a path or abstract name.
    if matches!(s.first(), Some(&b'/') | Some(&b'@')) {
        return parse_unix(s).ok_or(SocketError::Invalid);
    }
    // socket_address_parse_vsock().
    if let Some(r) = parse_vsock(s) {
        return r;
    }
    // parse_ip_port(): a bare port is INADDR_ANY / in6addr_any.
    if let Some(port) = parse_ip_port(s) {
        return Ok(inet_any(port, ipv6));
    }
    // in_addr_port_ifindex_name_from_string_auto(), the host:port forms.
    // ret_server_name is NULL, so a '#' is rejected; a '%' scope id is not
    // ported.
    if s.contains(&b'#') || s.contains(&b'%') {
        return Err(SocketError::Invalid);
    }
    let Some(mi) = s.iter().rposition(|&c| c == b':') else {
        // No port: in_addr_from_string(AF_INET) leaves the port at 0, which
        // socket_address_parse() then refuses (-EINVAL).
        return Err(SocketError::Invalid);
    };
    if s.first() == Some(&b'[') {
        let before = mi.checked_sub(1).and_then(|i| s.get(i));
        if before != Some(&b']') {
            return Err(SocketError::Invalid);
        }
        let ip = s.get(1..mi - 1).unwrap_or_default();
        if inet_pton6(ip).is_none() {
            return Err(SocketError::Invalid);
        }
        let port = parse_ip_port(s.get(mi + 1..).unwrap_or_default()).ok_or(SocketError::Invalid)?;
        return inet6_result(ip, port, ipv6);
    }
    // A bare IPv6 address parses here with no port, which is then refused.
    if inet_pton6(s).is_some() {
        return Err(SocketError::Invalid);
    }
    let ip_str = s.get(..mi).unwrap_or_default();
    let octets = inet_pton4(ip_str).ok_or(SocketError::Invalid)?;
    let port = parse_ip_port(s.get(mi + 1..).unwrap_or_default()).ok_or(SocketError::Invalid)?;
    Ok(Parsed { family: Family::Inet, address: render_inet4(octets, port), fs_path: None })
}

/// A bare port: `in6addr_any` where the host has IPv6, `INADDR_ANY`
/// otherwise.
fn inet_any(port: u16, ipv6: bool) -> Parsed {
    let address = if ipv6 { render_inet6(&[0u8; 16], port) } else { render_inet4([0, 0, 0, 0], port) };
    Parsed { family: Family::Inet, address, fs_path: None }
}

/// An IPv6 `host:port`, dropped where the host has no IPv6.
fn inet6_result(ip: &[u8], port: u16, ipv6: bool) -> Result<Parsed, SocketError> {
    if !ipv6 {
        return Err(SocketError::Unsupported);
    }
    let addr = inet_pton6(ip).ok_or(SocketError::Invalid)?;
    Ok(Parsed { family: Family::Inet, address: render_inet6(&addr, port), fs_path: None })
}

/// `netlink_family_table`: `(value, name)` for the families 263 names, the
/// gaps left out.
const NETLINK_FAMILIES: &[(u32, &str)] = &[
    (0, "route"),
    (3, "firewall"),
    (4, "inet-diag"),
    (5, "nflog"),
    (6, "xfrm"),
    (7, "selinux"),
    (8, "iscsi"),
    (9, "audit"),
    (10, "fib-lookup"),
    (11, "connector"),
    (12, "netfilter"),
    (13, "ip6-fw"),
    (14, "dnrtmsg"),
    (15, "kobject-uevent"),
    (16, "generic"),
    (18, "scsitransport"),
    (19, "ecryptfs"),
    (20, "rdma"),
];

/// `netlink_family_from_string()`: a name, or a number of up to `INT_MAX`.
fn netlink_family_from_string(s: &[u8]) -> Option<u32> {
    if let Some((value, _)) = NETLINK_FAMILIES.iter().find(|(_, name)| name.as_bytes() == s) {
        return Some(*value);
    }
    // string_table_lookup_from_string_fallback(): safe_atou(), then reject
    // values above the table's max (INT_MAX).
    match parse::safe_atou(s, 0, &plain_flags(), u64::from(u32::MAX)) {
        Ok(v) if v <= i32::MAX as u64 => Some(v as u32),
        _ => None,
    }
}

/// `netlink_family_to_string_alloc()`: the name, or the number in decimal.
fn netlink_family_to_string(value: u32) -> Vec<u8> {
    match NETLINK_FAMILIES.iter().find(|(v, _)| *v == value) {
        Some((_, name)) => name.as_bytes().to_vec(),
        None => value.to_string().into_bytes(),
    }
}

/// `socket_address_parse_netlink()` plus the `AF_NETLINK` branch of
/// `socket_address_print()`: `"FAMILY GROUP"`, or `None` on a parse failure
/// (a warning).
pub fn parse_netlink(s: &[u8]) -> Option<Vec<u8>> {
    let mut cursor = Some(s);
    let word = match extract_first_word(&mut cursor, None, ExtractFlags::NONE) {
        Ok(Some(w)) => w,
        _ => return None,
    };
    let family = netlink_family_from_string(&word)?;
    let group: u32 = match cursor {
        Some(rest) if !rest.is_empty() => {
            match parse::safe_atou(rest, 0, &plain_flags(), u64::from(u32::MAX)) {
                Ok(v) => v as u32,
                Err(_) => return None,
            }
        }
        _ => 0,
    };
    let mut out = netlink_family_to_string(family);
    out.push(b' ');
    out.extend_from_slice(group.to_string().as_bytes());
    Some(out)
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, clippy::panic)]
    use super::*;

    #[test]
    fn pton4() {
        assert_eq!(inet_pton4(b"1.2.3.4"), Some([1, 2, 3, 4]));
        assert_eq!(inet_pton4(b"0.0.0.0"), Some([0, 0, 0, 0]));
        assert_eq!(inet_pton4(b"255.255.255.255"), Some([255, 255, 255, 255]));
        assert_eq!(inet_pton4(b"01.2.3.4"), None); // leading zero
        assert_eq!(inet_pton4(b"1.2.3.256"), None);
        assert_eq!(inet_pton4(b"1.2.3"), None);
        assert_eq!(inet_pton4(b"1.2.3.4.5"), None);
        assert_eq!(inet_pton4(b"1.2.3."), None);
        assert_eq!(inet_pton4(b""), None);
    }

    #[test]
    fn pton6_ntop6_round_trip() {
        for (text, canon) in [
            (&b"::1"[..], &b"::1"[..]),
            (b"::", b"::"),
            (b"fe80::1", b"fe80::1"),
            (b"2001:db8::1", b"2001:db8::1"),
            (b"2001:0db8:0000:0000:0000:0000:0000:0001", b"2001:db8::1"),
            (b"1:2:3:4:5:6:7:8", b"1:2:3:4:5:6:7:8"),
            (b"::ffff:1.2.3.4", b"::ffff:1.2.3.4"),
            (b"2001:db8:0:0:1:0:0:1", b"2001:db8::1:0:0:1"),
        ] {
            let a = inet_pton6(text).unwrap_or_else(|| panic!("parse {:?}", std::str::from_utf8(text)));
            assert_eq!(inet_ntop6(&a), canon.to_vec(), "ntop of {:?}", std::str::from_utf8(text));
        }
        assert_eq!(inet_pton6(b":::"), None);
        assert_eq!(inet_pton6(b"1:2:3:4:5:6:7:8:9"), None);
        assert_eq!(inet_pton6(b"fe80::1::2"), None);
        assert_eq!(inet_pton6(b"gggg::"), None);
    }

    #[test]
    fn netlink() {
        assert_eq!(parse_netlink(b"audit 1").as_deref(), Some(&b"audit 1"[..]));
        assert_eq!(parse_netlink(b"route 1361").as_deref(), Some(&b"route 1361"[..]));
        assert_eq!(parse_netlink(b"kobject-uevent").as_deref(), Some(&b"kobject-uevent 0"[..]));
        assert_eq!(parse_netlink(b"42 7").as_deref(), Some(&b"42 7"[..]));
        assert_eq!(parse_netlink(b"bogus 1"), None);
        assert_eq!(parse_netlink(b""), None);
    }

    #[test]
    fn socket_forms() {
        let unix = parse_socket(b"/run/x", false).unwrap();
        assert_eq!(unix.family, Family::Unix);
        assert_eq!(unix.address, b"/run/x");
        assert_eq!(unix.fs_path.as_deref(), Some(&b"/run/x"[..]));
        let abs = parse_socket(b"@name", false).unwrap();
        assert_eq!(abs.address, b"@name");
        assert_eq!(abs.fs_path, None);
        assert_eq!(parse_socket(b"80", false).unwrap().address, b"0.0.0.0:80");
        assert_eq!(parse_socket(b"80", true).unwrap().address, b"[::]:80");
        assert_eq!(parse_socket(b"1.2.3.4:1234", false).unwrap().address, b"1.2.3.4:1234");
        assert_eq!(parse_socket(b"vsock:2:1234", false).unwrap().address, b"vsock:2:1234");
        assert_eq!(parse_socket(b"[::1]:53", false), Err(SocketError::Unsupported));
        assert_eq!(parse_socket(b"[::1]:53", true).unwrap().address, b"[::1]:53");
        assert_eq!(parse_socket(b"1.2.3.4", false), Err(SocketError::Invalid));
        assert_eq!(parse_socket(b"foo#bar", false), Err(SocketError::Invalid));
        assert_eq!(parse_socket(b"relative/path", false), Err(SocketError::Invalid));
    }
}
