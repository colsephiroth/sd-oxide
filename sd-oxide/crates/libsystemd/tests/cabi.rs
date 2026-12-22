// SPDX-License-Identifier: LGPL-2.1-or-later
//! Tests of the side that faces the C caller on its own: the argument
//! types of `cabi` and the exported functions that make no system call.
//! `tools/miri.sh` runs these under Miri, so the unsafe code in `cabi.rs`
//! is executed with its checks, not only read. The functions that reach
//! the kernel are compared with upstream by the differential tests.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::indexing_slicing, clippy::panic)]

use sd_libsystemd::cabi::{
    array_out, cbuf_copy, cstr_null, cstr_out, names_out, ptr_put_null, ret_out, strv_put_null, AddrLen, Arg, ArrSlot,
    FdsPtr, Handle, Id128, IoVecC, IoVecCount, IoVecsPtr, NamesSlot, OptStr, Out, OutBuf, OwnedHandle, PathPtr, SockAddrPtr,
    StrSlot, UnixPath,
};
use sd_libsystemd::sd_login::{
    fd_to_monitor, monitor_to_fd, sd_login_monitor_flush, sd_login_monitor_get_events, sd_login_monitor_get_fd,
    sd_login_monitor_get_timeout, sd_login_monitor_new, sd_login_monitor_unref,
    sd_machine_get_class, sd_machine_get_ifindices, sd_peer_get_cgroup, sd_peer_get_owner_uid, sd_pid_get_owner_uid,
    sd_pid_get_session, sd_pidfd_get_owner_uid, sd_pidfd_get_session, sd_seat_can_multi_session, sd_session_get_seat,
    sd_session_is_active, sd_uid_get_sessions, sd_uid_get_state,
};
use sd_libsystemd::paths;
use sd_libsystemd::sd_path::{sd_path_lookup, sd_path_lookup_strv};
use sd_libsystemd::sd_id128::{
    sd_id128_from_string, sd_id128_get_app_specific, sd_id128_string_equal, sd_id128_to_string, sd_id128_to_uuid_string,
};
use std::ffi::CString;

const EINVAL: i32 = 22;
const ENXIO: i32 = 6;

fn id(n: u8) -> Id128 {
    let mut b = [0u8; 16];
    for (i, x) in b.iter_mut().enumerate() {
        *x = n.wrapping_mul(17).wrapping_add(i as u8);
    }
    Id128::from_bytes(b)
}

#[test]
fn an_id_is_formatted_into_the_callers_buffer() {
    let mut buf = [b'Z'; 33];
    let p = sd_id128_to_string(Id128::from_bytes([0xab; 16]), OutBuf::from_mut(Some(&mut buf)));
    assert!(!p.is_null());
    assert_eq!(&buf[..32], [b"ab".as_slice(); 16].concat());
    assert_eq!(buf[32], 0);

    let mut buf = [b'Z'; 37];
    let p = sd_id128_to_uuid_string(Id128::from_bytes([0x01; 16]), OutBuf::from_mut(Some(&mut buf)));
    assert!(!p.is_null());
    assert_eq!(&buf[..36], b"01010101-0101-0101-0101-010101010101");
    assert_eq!(buf[36], 0);

    // NULL comes back as NULL.
    assert!(sd_id128_to_string(id(1), OutBuf::from_mut(None)).is_null());
    assert!(sd_id128_to_uuid_string(id(1), OutBuf::from_mut(None)).is_null());
}

#[test]
fn a_string_is_parsed_into_the_out_parameter_or_leaves_it_alone() {
    for n in 0..8 {
        let mut buf = [0u8; 33];
        sd_id128_to_string(id(n), OutBuf::from_mut(Some(&mut buf)));
        let s = CString::new(&buf[..32]).unwrap();
        let mut ret = Id128::from_bytes([0xee; 16]);
        assert_eq!(sd_id128_from_string(OptStr::from_cstr(Some(&s)), Out::from_mut(Some(&mut ret))), 0);
        assert_eq!(ret.bytes(), id(n).bytes());
        // "If ret is passed as NULL the function will validate the passed
        // ID string, but not actually return it in parsed form."
        assert_eq!(sd_id128_from_string(OptStr::from_cstr(Some(&s)), Out::from_mut(None)), 0);
        assert_eq!(sd_id128_string_equal(OptStr::from_cstr(Some(&s)), id(n)), 1);
        assert_eq!(sd_id128_string_equal(OptStr::from_cstr(Some(&s)), id(n + 1)), 0);
    }
    let bad = CString::new("0123456789abcdef0123456789abcdeg").unwrap();
    let mut ret = Id128::from_bytes([0xee; 16]);
    assert_eq!(sd_id128_from_string(OptStr::from_cstr(Some(&bad)), Out::from_mut(Some(&mut ret))), -EINVAL);
    assert_eq!(ret.bytes(), [0xee; 16]);
    assert_eq!(sd_id128_from_string(OptStr::from_cstr(None), Out::from_mut(Some(&mut ret))), -EINVAL);
    assert_eq!(ret.bytes(), [0xee; 16]);
    assert_eq!(sd_id128_string_equal(OptStr::from_cstr(None), id(0)), 0);
}

#[test]
fn an_app_specific_id_is_a_v4_uuid() {
    let mut ret = Id128::from_bytes([0; 16]);
    assert_eq!(sd_id128_get_app_specific(id(3), id(4), Out::from_mut(Some(&mut ret))), 0);
    let b = ret.bytes();
    assert_eq!((b[6] >> 4, b[8] >> 6), (4, 2));
    let mut again = Id128::from_bytes([0; 16]);
    assert_eq!(sd_id128_get_app_specific(id(3), id(4), Out::from_mut(Some(&mut again))), 0);
    assert_eq!(again.bytes(), b);
    // A null application ID is refused, and nothing is written.
    let mut untouched = Id128::from_bytes([0xee; 16]);
    assert_eq!(sd_id128_get_app_specific(id(4), Id128::from_bytes([0; 16]), Out::from_mut(Some(&mut untouched))), -ENXIO);
    assert_eq!(untouched.bytes(), [0xee; 16]);
}

#[test]
fn a_result_goes_out_whole_or_not_at_all() {
    let mut v = 7u64;
    assert_eq!(ret_out(1, Ok(9u64), Out::from_mut(Some(&mut v)).take()), 1);
    assert_eq!(v, 9);
    assert_eq!(ret_out(1, Err::<u64, i32>(EINVAL), Out::from_mut(Some(&mut v)).take()), -EINVAL);
    assert_eq!(v, 9);
    assert_eq!(ret_out(2, Ok(1u64), Out::from_mut(None).take()), 2);
    // An error outside the errno range becomes EIO rather than a
    // non-negative return value.
    assert_eq!(ret_out(0, Err::<u64, i32>(0), Out::from_mut(Some(&mut v)).take()), -5);
    assert_eq!(ret_out(0, Err::<u64, i32>(-3), Out::from_mut(None).take()), -5);
}

#[test]
fn names_go_out_all_or_none() {
    let names = vec![b"a".to_vec(), Vec::new(), b"http".to_vec(), vec![0xff, b':']];
    let mut slot = NamesSlot::new();
    {
        let mut out = slot.arg().take().unwrap();
        assert_eq!(names_out(&names, &mut out), Ok(()));
    }
    assert_eq!(slot.take(), Some(names));
    assert_eq!(slot.take(), None);

    // No names: an array that holds only its NULL.
    {
        let mut out = slot.arg().take().unwrap();
        assert_eq!(names_out(&Vec::new(), &mut out), Ok(()));
    }
    assert_eq!(slot.take(), Some(Vec::new()));

    // A name with a NUL cannot be a C string: nothing is handed out, and
    // what was allocated for the names before it is freed (Miri checks).
    {
        let mut out = slot.arg().take().unwrap();
        assert_eq!(names_out(&vec![b"ok".to_vec(), b"a\0b".to_vec()], &mut out), Err(EINVAL));
    }
    assert_eq!(slot.take(), None);
    assert!(NamesSlot::null().take().is_none());

    // A slot that is dropped with names in it frees them.
    let mut slot = NamesSlot::new();
    let mut out = slot.arg().take().unwrap();
    assert_eq!(names_out(&vec![b"x".to_vec()], &mut out), Ok(()));
}

#[test]
fn iovec_arguments() {
    let list = [IoVecC::of(b"MESSAGE=hello"), IoVecC::null(), IoVecC::of(b""), IoVecC::of(b"x"), IoVecC::of(b"A=")];
    let (p, n) = IoVecsPtr::from_slice(&list);
    let v = p.with(n).unwrap();
    assert_eq!(v.len(), 5);
    // An entry too short to be a field reads as an empty one.
    let got: Vec<&[u8]> = (0..6).map(|i| v.get(i)).collect();
    assert_eq!(got, [&b"MESSAGE=hello"[..], b"", b"", b"", b"A=", b""]);
    // No list: NULL, or a count that is not positive.
    let (_, n) = IoVecsPtr::from_slice(&list);
    assert!(IoVecsPtr::null().with(n).is_none());
    for count in [0, -1] {
        let (p, _) = IoVecsPtr::from_slice(&list);
        assert!(p.with(IoVecCount::none(count)).is_none());
    }
}

#[test]
fn descriptor_and_address_arguments() {
    let fds = [3, 4, 5];
    let (p, count, size) = FdsPtr::from_slice(&fds);
    assert!(!p.is_null());
    assert_eq!(p.with_count(count), Some(&fds[..]));
    let (p, _, _) = FdsPtr::from_slice(&fds);
    assert_eq!(p.with_size(size), Some(&fds[..]));
    // NULL with a count of 0 is no descriptors; with another count it is
    // the caller's error.
    let (p, count, _) = FdsPtr::null(0);
    assert_eq!(p.with_count(count), Some(&[][..]));
    let (p, count, _) = FdsPtr::null(2);
    assert_eq!(p.with_count(count), None);

    let addr = [2u8, 0, 0, 80, 127, 0, 0, 1];
    let (p, len) = SockAddrPtr::from_slice(&addr);
    assert_eq!(p.with_len(len), Some(&addr[..]));
    let (p, len): (SockAddrPtr<'_>, AddrLen) = SockAddrPtr::null(16);
    assert_eq!(p.with_len(len), None);
}

#[test]
fn the_path_of_sd_is_socket_unix() {
    let (p, len) = PathPtr::null();
    assert!(matches!(p.with_len(len), UnixPath::Null));

    // A length of 0: a C string.
    let s = CString::new("/run/x").unwrap();
    let (p, len) = PathPtr::from_cstr(&s);
    assert!(matches!(p.with_len(len), UnixPath::Str(c) if c.to_bytes() == b"/run/x"));

    // A path with its length: the byte after it is read only if the name
    // of the socket is long enough to be compared with it.
    let (p, len) = PathPtr::from_slice(b"/run/x\0");
    let UnixPath::Path(bytes) = p.with_len(len) else { panic!("not a path") };
    assert_eq!(bytes.if_fits(7), Some(&b"/run/x\0"[..]));
    assert_eq!(bytes.if_fits(100), Some(&b"/run/x\0"[..]));
    assert_eq!(bytes.if_fits(6), None);
    assert_eq!(bytes.if_fits(0), None);

    // An abstract name: exactly its bytes.
    let (p, len) = PathPtr::from_slice(b"\0name");
    assert!(matches!(p.with_len(len), UnixPath::Abstract(b) if b == b"\0name"));
}

#[test]
fn bus_signatures_and_names_through_their_entry_points() {
    use sd_libsystemd::sd_bus::{
        bus_type_get_alignment, bus_type_get_size, bus_type_is_container, sd_bus_member_name_is_valid,
        sd_bus_object_path_is_valid, signature_element_length, signature_is_pair, signature_is_single, signature_is_valid,
    };
    let c = |s: &str| CString::new(s).unwrap();
    let sig = c("a{sv}(ii)");
    let mut l = 4242usize;
    assert_eq!(signature_element_length(OptStr::from_cstr(Some(&sig)), Out::from_mut(Some(&mut l))), 0);
    assert_eq!(l, 5);
    // A result with nowhere to go, an invalid signature and NULL.
    assert_eq!(signature_element_length(OptStr::from_cstr(Some(&sig)), Out::from_mut(None)), 0);
    let mut l = 4242usize;
    assert_eq!(signature_element_length(OptStr::from_cstr(Some(&c("a"))), Out::from_mut(Some(&mut l))), -EINVAL);
    assert_eq!(signature_element_length(OptStr::from_cstr(None), Out::from_mut(Some(&mut l))), -EINVAL);
    assert_eq!(l, 4242);
    assert!(signature_is_valid(OptStr::from_cstr(Some(&sig)), false));
    assert!(!signature_is_single(OptStr::from_cstr(Some(&sig)), false));
    assert!(signature_is_pair(OptStr::from_cstr(Some(&c("sv")))));
    assert!(!signature_is_valid(OptStr::from_cstr(None), true));
    assert_eq!(bus_type_get_alignment(b'x' as _), 8);
    assert_eq!(bus_type_get_size(b's' as _), -EINVAL);
    assert!(bus_type_is_container(b'a' as _));
    assert_eq!(sd_bus_object_path_is_valid(OptStr::from_cstr(Some(&c("/org/freedesktop")))), 1);
    assert_eq!(sd_bus_object_path_is_valid(OptStr::from_cstr(Some(&c("/org/")))), 0);
    assert_eq!(sd_bus_member_name_is_valid(OptStr::from_cstr(None)), -EINVAL);
}

#[test]
fn a_string_goes_out_as_a_c_string_or_not_at_all() {
    let mut slot = StrSlot::new();
    {
        let mut out = slot.arg().take().unwrap();
        assert_eq!(cstr_out(b"seat0", &mut out), Ok(()));
    }
    assert_eq!(slot.take(), Some(b"seat0".to_vec()));
    assert_eq!(slot.take(), None);

    // The empty string is a string, not NULL.
    {
        let mut out = slot.arg().take().unwrap();
        assert_eq!(cstr_out(b"", &mut out), Ok(()));
    }
    assert_eq!(slot.take(), Some(Vec::new()));

    // Bytes that are not UTF-8 go out as they are.
    {
        let mut out = slot.arg().take().unwrap();
        assert_eq!(cstr_out(&[0xff, b'/', 0x80], &mut out), Ok(()));
    }
    assert_eq!(slot.take(), Some(vec![0xff, b'/', 0x80]));

    // A string with a NUL cannot be a C string: nothing is handed out.
    {
        let mut out = slot.arg().take().unwrap();
        assert_eq!(cstr_out(b"a\0b", &mut out), Err(EINVAL));
    }
    assert_eq!(slot.take(), None);
    {
        let mut out = slot.arg().take().unwrap();
        cstr_null(&mut out);
    }
    assert_eq!(slot.take(), None);
    assert!(StrSlot::null().take().is_none());

    // A slot that is dropped with a string in it frees it.
    let mut slot = StrSlot::new();
    let mut out = slot.arg().take().unwrap();
    assert_eq!(cstr_out(b"x", &mut out), Ok(()));
}

#[test]
fn an_array_goes_out_as_a_block_of_its_own() {
    // What a block holds, where its length is known.
    assert_eq!(cbuf_copy(&[1i32, -2, 3]).unwrap().to_vec(), vec![1, -2, 3]);
    assert_eq!(cbuf_copy(&[1000u32, 0, 4_294_967_294]).unwrap().to_vec(), vec![1000, 0, 4_294_967_294]);
    assert_eq!(cbuf_copy::<i32>(&[]).unwrap().to_vec(), Vec::<i32>::new());
    assert_eq!(cbuf_copy(&[u64::MAX, 1]).unwrap().to_vec(), vec![u64::MAX, 1]);

    let mut slot = ArrSlot::<u32>::new();
    assert!(slot.is_null());
    {
        let mut out = slot.arg().take().unwrap();
        assert_eq!(array_out(&[1000u32, 0, 4_294_967_294], &mut out), Ok(()));
    }
    assert!(!slot.is_null());

    // An array of nothing is a pointer too, as upstream's is.
    let mut empty = ArrSlot::<i32>::new();
    {
        let mut out = empty.arg().take().unwrap();
        assert_eq!(array_out(&[], &mut out), Ok(()));
    }
    assert!(!empty.is_null());

    // NULL where upstream returns no array.
    let mut none = ArrSlot::<i32>::new();
    {
        let mut out = none.arg().take().unwrap();
        ptr_put_null(&mut out);
    }
    assert!(none.is_null());
    assert!(ArrSlot::<u32>::null().take().is_none());
    // The slots are dropped here, and Miri sees the two arrays freed.
}

#[test]
fn no_list_is_null() {
    let mut slot = NamesSlot::new();
    {
        let mut out = slot.arg().take().unwrap();
        strv_put_null(&mut out);
    }
    assert_eq!(slot.take(), None);
}

/// Who hands a descriptor to `sd_login_monitor_unref()` no longer has it.
/// Not under Miri: `close()` is a call into the C library.
#[test]
#[cfg_attr(miri, ignore)]
fn a_monitor_is_closed_once() {
    let (mut reader, writer) = std::io::pipe().unwrap();
    assert_eq!(sd_login_monitor_unref(OwnedHandle::from_fd(writer.into())), 0);
    // The end of the pipe: its only writer is gone.
    assert_eq!(std::io::Read::read(&mut reader, &mut [0]).unwrap(), 0);
}

/// The entry points of sd-path for the types that are compiled in, which
/// read neither the environment nor a file and so run under Miri: the
/// result pointer is checked first, the string and the list are handed
/// over whole, and an error leaves the caller's variable alone. The rest
/// is `path_differential`.
#[test]
fn sd_path_through_its_entry_points() {
    let c = |s: &str| CString::new(s).unwrap();
    let none = || OptStr::from_cstr(None);

    assert_eq!(sd_path_lookup(paths::SYSTEM_BINARIES, none(), StrSlot::null()), -EINVAL);
    assert_eq!(sd_path_lookup_strv(paths::SYSTEM_BINARIES, none(), NamesSlot::null()), -EINVAL);

    let mut slot = StrSlot::new();
    assert_eq!(sd_path_lookup(paths::SYSTEM_BINARIES, none(), slot.arg()), 0);
    assert_eq!(slot.take().unwrap(), b"/usr/bin");
    assert_eq!(sd_path_lookup(paths::SYSTEM_CONFIGURATION, OptStr::from_cstr(Some(&c("//a/./b/"))), slot.arg()), 0);
    assert_eq!(slot.take().unwrap(), b"/etc/a/b/");
    assert_eq!(sd_path_lookup(paths::SYSTEMD_SEARCH_NETWORK, OptStr::from_cstr(Some(&c("x"))), slot.arg()), 0);
    assert_eq!(
        slot.take().unwrap(),
        b"/etc/systemd/network/x:/run/systemd/network/x:/usr/local/lib/systemd/network/x:/usr/lib/systemd/network/x"
    );
    assert_eq!(sd_path_lookup(paths::MAX, none(), slot.arg()), -95);
    assert_eq!(slot.take(), None);

    let mut list = NamesSlot::new();
    assert_eq!(sd_path_lookup_strv(paths::SYSTEM_SEARCH_CONFIGURATION, none(), list.arg()), 0);
    assert_eq!(list.take().unwrap(), [&b"/etc/"[..], b"/run/", b"/usr/local/lib/", b"/usr/lib/"]);
    assert_eq!(sd_path_lookup_strv(paths::SYSTEM_SEARCH_CREDENTIAL_STORE, OptStr::from_cstr(Some(&c(""))), list.arg()), 0);
    assert_eq!(list.take().unwrap().len(), 4);
    assert_eq!(sd_path_lookup_strv(paths::CATALOG, OptStr::from_cstr(Some(&c("de"))), list.arg()), 0);
    assert_eq!(list.take().unwrap(), [b"/usr/lib/systemd/catalog/de"]);
    assert_eq!(sd_path_lookup_strv(u64::MAX, none(), list.arg()), -95);
    assert_eq!(list.take(), None);
}

/// The entry points of sd-login as far as they answer without reading a
/// file, which Miri cannot do: the argument checks, and the machine
/// `.host`. The rest is `login_differential`.
#[test]
fn sd_login_through_its_entry_points() {
    let c = |s: &str| CString::new(s).unwrap();
    assert_eq!(sd_seat_can_multi_session(OptStr::from_cstr(None)), 1);
    assert_eq!(sd_seat_can_multi_session(OptStr::from_cstr(Some(&c("a/b")))), 1);

    let mut slot = StrSlot::new();
    assert_eq!(sd_pid_get_session(-1, slot.arg()), -EINVAL);
    assert_eq!(sd_pid_get_session(-1, StrSlot::null()), -EINVAL);
    assert_eq!(sd_uid_get_state(u32::MAX, slot.arg()), -EINVAL);
    assert_eq!(sd_uid_get_state(65535, StrSlot::null()), -EINVAL);
    assert_eq!(sd_session_get_seat(OptStr::from_cstr(Some(&c("a/b"))), slot.arg()), -EINVAL);
    assert_eq!(sd_session_is_active(OptStr::from_cstr(Some(&c("")))), -EINVAL);
    assert_eq!(slot.take(), None);

    let mut uid = 7u32;
    assert_eq!(sd_pid_get_owner_uid(-5, Out::from_mut(Some(&mut uid))), -EINVAL);
    assert_eq!(uid, 7);

    // A negative number is no descriptor, before anything is asked.
    assert_eq!(sd_pidfd_get_session(-1, slot.arg()), -9);
    assert_eq!(sd_peer_get_cgroup(i32::MIN, slot.arg()), -9);
    assert_eq!(sd_pidfd_get_owner_uid(-1, Out::from_mut(Some(&mut uid))), -9);
    assert_eq!(sd_peer_get_owner_uid(-2, Out::from_mut(None)), -9);
    assert_eq!((uid, slot.take()), (7, None));

    let mut names = NamesSlot::new();
    assert_eq!(sd_uid_get_sessions(u32::MAX, 0, names.arg()), -EINVAL);
    assert_eq!(names.take(), None);

    // The host is a machine of class "host" without a file.
    assert_eq!(sd_machine_get_class(OptStr::from_cstr(Some(&c(".host"))), slot.arg()), 0);
    assert_eq!(slot.take(), Some(b"host".to_vec()));
    assert_eq!(sd_machine_get_class(OptStr::from_cstr(Some(&c(".host"))), StrSlot::null()), 0);
    // NULL and what is no host name.
    assert_eq!(sd_machine_get_class(OptStr::from_cstr(None), slot.arg()), -EINVAL);
    assert_eq!(sd_machine_get_class(OptStr::from_cstr(Some(&c("a..b"))), slot.arg()), -EINVAL);
    let mut indices = ArrSlot::<i32>::new();
    assert_eq!(sd_machine_get_ifindices(OptStr::from_cstr(None), indices.arg()), -EINVAL);
    assert_eq!(sd_machine_get_ifindices(OptStr::from_cstr(Some(&c(".host"))), indices.arg()), -EINVAL);
    assert!(indices.is_null());
    assert_eq!(slot.take(), None);
}

/// A monitor is a descriptor number plus one in a pointer that is never
/// followed. What needs no descriptor: the conversion and the checks.
#[test]
fn a_monitor_is_a_descriptor_number_plus_one() {
    assert_eq!((monitor_to_fd(1), monitor_to_fd(5), monitor_to_fd(0)), (0, 4, -1));
    // Only the low 32 bits count.
    assert_eq!((monitor_to_fd(0x1_0000_0005), monitor_to_fd(0xffff_ffff)), (4, -2));
    assert_eq!(monitor_to_fd(0x8000_0000), i32::MAX);
    assert_eq!((fd_to_monitor(0), fd_to_monitor(4), fd_to_monitor(i32::MAX - 1)), (1, 5, 0x7fff_ffff));
    for fd in [0, 1, 3, 1023, 1_000_000] {
        assert_eq!(monitor_to_fd(fd_to_monitor(fd)), fd);
    }

    let null = || Handle::from_bits(0);
    assert_eq!(sd_login_monitor_get_fd(null()), -EINVAL);
    assert_eq!(sd_login_monitor_get_fd(Handle::from_bits(5)), 4);
    assert_eq!(sd_login_monitor_get_events(null()), -EINVAL);
    assert_eq!(sd_login_monitor_get_events(Handle::from_bits(9)), 1);
    let mut timeout = 7u64;
    assert_eq!(sd_login_monitor_get_timeout(null(), Out::from_mut(Some(&mut timeout))), -EINVAL);
    assert_eq!(sd_login_monitor_get_timeout(Handle::from_bits(5), Out::from_mut(None)), -EINVAL);
    assert_eq!(timeout, 7);
    assert_eq!(sd_login_monitor_get_timeout(Handle::from_bits(5), Out::from_mut(Some(&mut timeout))), 0);
    assert_eq!(timeout, u64::MAX);
    assert_eq!(sd_login_monitor_flush(null()), -EINVAL);
    // A negative descriptor has nothing to read, as poll() has it.
    assert_eq!(sd_login_monitor_flush(Handle::from_bits(0xffff_ffff)), 0);
    assert_eq!(sd_login_monitor_unref(OwnedHandle::null()), 0);
    assert!(OwnedHandle::null().take().is_none());
    // Without a place for the monitor, none is made.
    assert_eq!(sd_login_monitor_new(OptStr::from_cstr(None), Out::from_mut(None)), -EINVAL);
}
