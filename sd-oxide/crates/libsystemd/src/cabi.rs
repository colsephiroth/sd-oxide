// SPDX-License-Identifier: LGPL-2.1-or-later
//! The edge to the C caller: every pointer an exported function receives
//! is read or written here and nowhere else.
//!
//! One of the two modules of the crate that allow `unsafe` (the other is
//! [`crate::sys`], the edge to the kernel). The exported functions are
//! `shim!`s whose parameters have the types below; the macro converts each
//! to its safe form and the body, in which `unsafe` is forbidden, never
//! sees a raw pointer.
//!
//! # The one assumption
//!
//! Pointers the C caller passes are what the prototype and the man page
//! say: a `const char *` is NULL or a NUL-terminated string that stays
//! valid and unchanged for the call; an out-parameter is NULL or points
//! to writable storage of its type; `char s[static N]` is NULL or points
//! to `N` writable bytes; an array comes with its true length. The
//! argument types stand for exactly that, their fields are private, and
//! Rust code can only build them from references (`from_cstr`, `from_mut`,
//! `from_slice`), so the only values that rest on the assumption are the
//! ones C passes. Nothing checks it, and nothing can.
//!
//! A pointer and its length arrive as two arguments. They can only be
//! combined through their types: an [`FdsPtr`] takes an [`FdCount`] or a
//! [`FdSize`], a [`SockAddrPtr`] an [`AddrLen`], a [`PathPtr`] a
//! [`PathLen`], and each of those can only come from C or from a slice
//! together with its pointer. A body cannot pair a pointer with a length
//! of its own making. A `const struct iovec *` ([`IoVecsPtr`]) takes an
//! [`IoVecCount`] in the same way, and each entry's length is in the entry.
//!
//! # Trusted and proved
//!
//! Trusted (`external_body` contracts in `verus!`, rows in
//! `docs/properties/cabi.md`): [`out_put`], one value written through an
//! out-parameter; [`strv_alloc`], [`strv_push`], [`strv_put`], a
//! NULL-terminated array of strings from `malloc()` built entry by entry
//! and handed over only when full, and [`strv_put_null`] for no list;
//! [`cbuf_copy`], [`ptr_put`], [`ptr_put_null`], a copy of a slice in a
//! block from `malloc()` and the pointer to it, or NULL, written through
//! an out-parameter.
//!
//! Proved by [Verus] on top of them: [`ret_put`] writes the result only on
//! success and returns a negative errno value otherwise; [`strv_copy`] is
//! a full array of exactly the names given, in order, and [`names_out`]
//! hands that over, or nothing;
//! [`array_out`] hands over exactly the items given; [`cstr_out`] hands
//! over the string given with one NUL at its end, and refuses a string
//! with a NUL in it; none of them can panic.
//!
//! The conversions of arguments (a string as `&CStr`, an array as a
//! slice) are outside `verus!`; each is a few lines and tested, under
//! Miri too.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]
#![allow(clippy::indexing_slicing, clippy::len_zero, clippy::ptr_arg)]

use core::ffi::{c_char, c_int, c_uint, c_void, CStr};
use core::marker::PhantomData;
use core::ptr::NonNull;
use crate::sd_login::{fd_to_monitor, monitor_to_fd};
use crate::sys;
use std::os::fd::{FromRawFd, OwnedFd};
use vstd::prelude::*;

unsafe extern "C" {
    fn malloc(size: usize) -> *mut c_void;
    fn calloc(n: usize, size: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}

verus! {

pub const ENOMEM: i32 = 12;

pub const EINVAL: i32 = 22;

/// A positive errno value.
pub open spec fn is_errno(e: i32) -> bool {
    0 < e < 4096
}

/// There is a NUL byte in `s`.
pub open spec fn has_nul(s: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < s.len() && s[i] == 0
}

/// An out-parameter `T *ret` that is not NULL. What this call has written
/// through it is its ghost view.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct OutVal<'a, T> {
    slot: NonNull<T>,
    life: PhantomData<&'a mut T>,
}

impl<'a, T> OutVal<'a, T> {
    pub uninterp spec fn view(&self) -> Option<T>;
}

/// `*ret = v`.
#[verifier::external_body]
pub fn out_put<T>(o: &mut OutVal<'_, T>, v: T)
    ensures
        final(o)@ == Some(v),
{
    // SAFETY: the one assumption of this module. `slot` comes from an Out
    // that was not NULL, which only C (bound by the prototype: writable
    // storage for one T) and `&mut T` references can make; this OutVal
    // borrows it exclusively for the call. Writing does not drop the old
    // value, which C may have left uninitialized.
    unsafe { o.slot.as_ptr().write(v) };
}

/// The end of a function that returns `code` and a value through an
/// out-parameter, or a negative errno value and nothing.
pub fn ret_put<T>(code: i32, r: Result<T, i32>, out: &mut OutVal<'_, T>) -> (c: i32)
    requires
        code >= 0,
        r matches Err(e) ==> is_errno(e),
    ensures
        match r {
            Ok(v) => c == code && final(out)@ == Some(v),
            Err(e) => c == -e && c < 0 && final(out)@ == old(out)@,
        },
{
    match r {
        Ok(v) => {
            out_put(out, v);
            code
        },
        Err(e) => -e,
    }
}

/// The same when there is nothing to write to.
pub fn ret_only<T>(code: i32, r: &Result<T, i32>) -> (c: i32)
    requires
        code >= 0,
        *r matches Err(e) ==> is_errno(e),
    ensures
        match *r {
            Ok(_) => c == code,
            Err(e) => c == -e && c < 0,
        },
{
    match r {
        Ok(_) => code,
        Err(e) => -*e,
    }
}

/// A NULL-terminated array of C strings from `malloc()`, under
/// construction: `cap` entries and the NULL after them. Dropping it frees
/// the array and the strings in it.
#[verifier::external_body]
pub struct Strv {
    ptr: NonNull<*mut c_char>,
    cap: usize,
    len: usize,
}

impl Strv {
    /// The strings in the array so far.
    pub uninterp spec fn view(&self) -> Seq<Seq<u8>>;

    /// How many it is for.
    pub uninterp spec fn cap(&self) -> nat;
}

/// An array for `cap` strings, every entry NULL. `None` when `calloc()`
/// fails.
#[verifier::external_body]
pub fn strv_alloc(cap: usize) -> (r: Option<Strv>)
    ensures
        r matches Some(v) ==> v@.len() == 0 && v.cap() == cap,
{
    let n = cap.checked_add(1)?;
    // SAFETY: calloc() may be called with any sizes; it checks the
    // multiplication, and the result is checked for NULL.
    let p = unsafe { calloc(n, core::mem::size_of::<*mut c_char>()) };
    NonNull::new(p.cast::<*mut c_char>()).map(|ptr| Strv { ptr, cap, len: 0 })
}

/// Appends a copy of `s` as a C string. `ENOMEM` when `malloc()` fails,
/// and the array is unchanged.
#[verifier::external_body]
pub fn strv_push(v: &mut Strv, s: &[u8]) -> (r: Result<(), i32>)
    requires
        old(v)@.len() < old(v).cap(),
        !has_nul(s@),
    ensures
        final(v).cap() == old(v).cap(),
        match r {
            Ok(()) => final(v)@ == old(v)@.push(s@),
            Err(e) => e == ENOMEM && final(v)@ == old(v)@,
        },
{
    if v.len >= v.cap || s.contains(&0) {
        // Never reached from verified code (the precondition).
        std::process::abort();
    }
    let Some(size) = s.len().checked_add(1) else {
        return Err(ENOMEM);
    };
    // SAFETY: malloc() may be called with any size; the result is checked
    // for NULL before it is used.
    let Some(p) = NonNull::new(unsafe { malloc(size) }.cast::<u8>()) else {
        return Err(ENOMEM);
    };
    // SAFETY: `p` is a fresh block of `s.len() + 1` bytes that nothing
    // else points into, so it cannot overlap `s`; the copy fills the first
    // `s.len()` bytes and the write the last one.
    unsafe {
        core::ptr::copy_nonoverlapping(s.as_ptr(), p.as_ptr(), s.len());
        p.as_ptr().add(s.len()).write(0);
    }
    // SAFETY: the array has `cap + 1` entries (strv_alloc()) and
    // `len < cap` was checked, so the entry written is inside it.
    unsafe { v.ptr.as_ptr().add(v.len).write(p.as_ptr().cast::<c_char>()) };
    v.len += 1;
    Ok(())
}

/// A `char ***ret` out-parameter that is not NULL, and what this call has
/// written through it.
#[verifier::external_body]
pub struct OutStrv<'a> {
    slot: NonNull<*mut *mut c_char>,
    life: PhantomData<&'a mut *mut *mut c_char>,
}

impl<'a> OutStrv<'a> {
    pub uninterp spec fn view(&self) -> Option<Seq<Seq<u8>>>;
}

/// `*ret = v`, and C owns the array and its strings from here on.
#[verifier::external_body]
pub fn strv_put(o: &mut OutStrv<'_>, v: Strv)
    requires
        v@.len() == v.cap(),
    ensures
        final(o)@ == Some(v@),
{
    if v.len != v.cap {
        // Never reached from verified code: an array with NULL entries
        // before its end would read as a shorter one.
        std::process::abort();
    }
    let p = v.ptr.as_ptr();
    core::mem::forget(v);
    // SAFETY: the one assumption of this module, as in out_put(): `slot`
    // is writable storage for one pointer, borrowed for the call.
    unsafe { o.slot.as_ptr().write(p) };
}

/// `*ret = NULL`: no list, which the C functions that take a list read as
/// one without strings.
#[verifier::external_body]
pub fn strv_put_null(o: &mut OutStrv<'_>)
    ensures
        final(o)@ == Some(Seq::<Seq<u8>>::empty()),
{
    // SAFETY: as in strv_put().
    unsafe { o.slot.as_ptr().write(core::ptr::null_mut()) };
}

/// The views of the strings of a list.
pub open spec fn views(l: Seq<Vec<u8>>) -> Seq<Seq<u8>> {
    l.map_values(|v: Vec<u8>| v@)
}

/// Whether there is a NUL byte in `s`.
fn contains_nul(s: &[u8]) -> (r: bool)
    ensures
        r == has_nul(s@),
{
    let mut i = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|j: int| 0 <= j < i ==> s[j] != 0,
        decreases s.len() - i,
    {
        if s[i] == 0 {
            return true;
        }
        i += 1;
    }
    false
}

/// `names` as an array for C that is full, so that nothing can fail
/// between here and [`strv_put`]. A name with a NUL byte in it cannot be a
/// C string and is `EINVAL`.
pub fn strv_copy(names: &Vec<Vec<u8>>) -> (r: Result<Strv, i32>)
    ensures
        match r {
            Ok(v) => v@ == views(names@) && v@.len() == v.cap(),
            Err(e) => e == ENOMEM || e == EINVAL,
        },
{
    let mut v = match strv_alloc(names.len()) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };
    let mut i: usize = 0;
    while i < names.len()
        invariant
            i <= names.len(),
            v.cap() == names.len(),
            v@ == views(names@).subrange(0, i as int),
        decreases names.len() - i,
    {
        if contains_nul(names[i].as_slice()) {
            return Err(EINVAL);
        }
        match strv_push(&mut v, names[i].as_slice()) {
            Ok(()) => {},
            Err(e) => return Err(e),
        }
        i += 1;
        assert(v@ =~= views(names@).subrange(0, i as int));
    }
    assert(views(names@).subrange(0, names@.len() as int) =~= views(names@));
    Ok(v)
}

/// Hands `names` to C as a NULL-terminated array of strings: all of them,
/// in order, or nothing.
pub fn names_out(names: &Vec<Vec<u8>>, out: &mut OutStrv<'_>) -> (r: Result<(), i32>)
    ensures
        match r {
            Ok(()) => final(out)@ == Some(views(names@)),
            Err(e) => (e == ENOMEM || e == EINVAL) && final(out)@ == old(out)@,
        },
{
    match strv_copy(names) {
        Ok(v) => {
            strv_put(out, v);
            Ok(())
        },
        Err(e) => Err(e),
    }
}

/// A block from `malloc()` that holds a copy of a slice. Dropping it
/// frees it.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct CBuf<T> {
    ptr: NonNull<T>,
    len: usize,
}

impl<T> CBuf<T> {
    /// What is in the block.
    pub uninterp spec fn view(&self) -> Seq<T>;
}

/// A copy of `items` in a block from `malloc()`, which is never a NULL
/// pointer, also for no items. `None` when `malloc()` fails.
#[verifier::external_body]
pub fn cbuf_copy<T: Copy>(items: &[T]) -> (r: Option<CBuf<T>>)
    ensures
        r matches Some(b) ==> b@ == items@,
{
    // malloc() aligns a block for every type of C that fits into it;
    // nothing stricter is copied.
    if core::mem::align_of::<T>() > core::mem::align_of::<u128>() {
        return None;
    }
    let size = core::mem::size_of::<T>().checked_mul(items.len())?;
    // An empty array is a pointer too, as upstream's `new(T, 0)` is. A
    // block smaller than T's alignment need not be aligned for T, so one
    // T's alignment at least is asked for; any larger size here is a
    // multiple of T's size and so no smaller than its alignment.
    let size = size.max(core::mem::align_of::<T>());
    // SAFETY: malloc() may be called with any size; the result is checked
    // for NULL before it is used.
    let ptr = NonNull::new(unsafe { malloc(size) }.cast::<T>())?;
    // SAFETY: `ptr` is a fresh block of at least `items.len()` values of
    // T, aligned for T (checked above), that nothing else points into, so
    // it cannot overlap `items`; T is Copy, so the copy duplicates nothing
    // that is owned.
    unsafe { core::ptr::copy_nonoverlapping(items.as_ptr(), ptr.as_ptr(), items.len()) };
    Some(CBuf { ptr, len: items.len() })
}

/// A `T **ret` out-parameter that is not NULL, and what this call has
/// written through it: nothing yet, NULL, or an array.
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
pub struct OutPtr<'a, T> {
    slot: NonNull<*mut T>,
    life: PhantomData<&'a mut *mut T>,
}

impl<'a, T> OutPtr<'a, T> {
    pub uninterp spec fn view(&self) -> Option<Option<Seq<T>>>;
}

/// `*ret = b`, and C owns the block from here on.
#[verifier::external_body]
pub fn ptr_put<T>(o: &mut OutPtr<'_, T>, b: CBuf<T>)
    ensures
        final(o)@ == Some(Some(b@)),
{
    let p = b.ptr.as_ptr();
    core::mem::forget(b);
    // SAFETY: the one assumption of this module, as in out_put(): `slot`
    // is writable storage for one pointer, borrowed for the call.
    unsafe { o.slot.as_ptr().write(p) };
}

/// `*ret = NULL`.
#[verifier::external_body]
pub fn ptr_put_null<T>(o: &mut OutPtr<'_, T>)
    ensures
        final(o)@ == Some(None::<Seq<T>>),
{
    // SAFETY: as in ptr_put().
    unsafe { o.slot.as_ptr().write(core::ptr::null_mut()) };
}

/// Hands `items` to C as an array from `malloc()`: all of them, in
/// order, or nothing.
pub fn array_out<T: Copy>(items: &[T], out: &mut OutPtr<'_, T>) -> (r: Result<(), i32>)
    ensures
        match r {
            Ok(()) => final(out)@ == Some(Some(items@)),
            Err(e) => e == ENOMEM && final(out)@ == old(out)@,
        },
{
    match cbuf_copy(items) {
        Some(b) => {
            ptr_put(out, b);
            Ok(())
        },
        None => Err(ENOMEM),
    }
}

/// A `char **ret` out-parameter that is not NULL. Only [`cstr_out`] and
/// [`cstr_null`] write through it, so what it points to afterwards is
/// NULL or a NUL-terminated string.
pub struct OutCStr<'a> {
    inner: OutPtr<'a, u8>,
}

impl<'a> OutCStr<'a> {
    /// What this call has written: nothing yet, NULL, or a string (given
    /// without its NUL).
    pub closed spec fn view(&self) -> Option<Option<Seq<u8>>> {
        match self.inner@ {
            None => None,
            Some(None) => Some(None),
            Some(Some(bytes)) => Some(Some(bytes.drop_last())),
        }
    }

    /// The block written ends in the string's only NUL.
    pub closed spec fn terminated(&self) -> bool {
        self.inner@ matches Some(Some(bytes)) ==> bytes.len() > 0 && bytes.last() == 0 && !has_nul(bytes.drop_last())
    }
}

/// Hands `s` to C as a string from `malloc()`, or nothing. A string with
/// a NUL byte in it cannot be a C string and is `EINVAL`.
pub fn cstr_out(s: &[u8], out: &mut OutCStr<'_>) -> (r: Result<(), i32>)
    ensures
        match r {
            Ok(()) => final(out)@ == Some(Some(s@)) && final(out).terminated(),
            Err(e) => (e == ENOMEM || e == EINVAL) && final(out)@ == old(out)@,
        },
{
    if contains_nul(s) {
        return Err(EINVAL);
    }
    let mut v: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            v@ == s@.subrange(0, i as int),
        decreases s.len() - i,
    {
        v.push(s[i]);
        i += 1;
    }
    assert(v@ == s@);
    v.push(0);
    assert(v@.drop_last() == s@);
    match array_out(v.as_slice(), &mut out.inner) {
        Ok(()) => Ok(()),
        Err(e) => Err(e),
    }
}

/// `*ret = NULL` for a string.
pub fn cstr_null(out: &mut OutCStr<'_>)
    ensures
        final(out)@ == Some(None::<Seq<u8>>),
        final(out).terminated(),
{
    ptr_put_null(&mut out.inner);
}

} // verus!

impl<T> Drop for CBuf<T> {
    fn drop(&mut self) {
        // SAFETY: `ptr` came from malloc() in cbuf_copy() and this value
        // is its only owner; ptr_put() forgets the CBuf it gives away.
        unsafe { free(self.ptr.as_ptr().cast::<c_void>()) };
    }
}

impl<T: Copy> CBuf<T> {
    /// What is in the block: for the tests.
    pub fn to_vec(&self) -> Vec<T> {
        // SAFETY: cbuf_copy() filled `len` values of T in the block, and
        // nothing has changed them since.
        unsafe { core::slice::from_raw_parts(self.ptr.as_ptr(), self.len) }.to_vec()
    }
}

impl Drop for Strv {
    fn drop(&mut self) {
        for i in 0..self.len {
            // SAFETY: entries below `len` were written by strv_push() with
            // blocks from malloc() that this array owns; the array has
            // `cap + 1 > len` entries.
            unsafe { free(self.ptr.as_ptr().add(i).read().cast::<c_void>()) };
        }
        // SAFETY: `ptr` came from calloc() in strv_alloc() and this value
        // is its only owner; strv_put() forgets the Strv it gives away.
        unsafe { free(self.ptr.as_ptr().cast::<c_void>()) };
    }
}

// ---------------------------------------------------------------------------
// The argument types of the entry points.
// ---------------------------------------------------------------------------

/// How an argument of an entry point becomes what the shim's body works
/// with.
pub trait Arg<'a> {
    type Safe;
    fn take(self) -> Self::Safe;
}

impl<'a> Arg<'a> for c_int {
    type Safe = c_int;
    fn take(self) -> c_int {
        self
    }
}
impl<'a> Arg<'a> for c_uint {
    type Safe = c_uint;
    fn take(self) -> c_uint {
        self
    }
}
/// A C `bool` (`_Bool`): the C ABI passes 0 or 1 and nothing else, which
/// is part of the one assumption.
impl<'a> Arg<'a> for bool {
    type Safe = bool;
    fn take(self) -> bool {
        self
    }
}
/// A C `char`, as the byte it is.
impl<'a> Arg<'a> for c_char {
    type Safe = u8;
    fn take(self) -> u8 {
        self as u8
    }
}
impl<'a> Arg<'a> for u16 {
    type Safe = u16;
    fn take(self) -> u16 {
        self
    }
}
impl<'a> Arg<'a> for u64 {
    type Safe = u64;
    fn take(self) -> u64 {
        self
    }
}

/// A `const char *` argument that may be NULL.
#[repr(transparent)]
pub struct OptStr<'a> {
    ptr: Option<NonNull<c_char>>,
    life: PhantomData<&'a CStr>,
}

impl<'a> OptStr<'a> {
    pub fn from_cstr(s: Option<&'a CStr>) -> OptStr<'a> {
        OptStr { ptr: s.and_then(|s| NonNull::new(s.as_ptr().cast_mut())), life: PhantomData }
    }
}

impl<'a> Arg<'a> for OptStr<'a> {
    type Safe = Option<&'a CStr>;
    fn take(self) -> Option<&'a CStr> {
        // SAFETY: the one assumption of this module: a `const char *` that
        // is not NULL is a NUL-terminated string, valid and unchanged for
        // the call, whose lifetime `'a` is.
        self.ptr.map(|p| unsafe { CStr::from_ptr(p.as_ptr()) })
    }
}

/// `sd_id128_t` by value: a union of 16 bytes and two 64-bit words, which
/// C passes like a struct of two 64-bit words.
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Id128 {
    qwords: [u64; 2],
}

impl Id128 {
    pub fn from_bytes(b: [u8; 16]) -> Id128 {
        let (lo, hi) = b.split_at(8);
        let word = |s: &[u8]| u64::from_ne_bytes(<[u8; 8]>::try_from(s).unwrap_or([0; 8]));
        Id128 { qwords: [word(lo), word(hi)] }
    }

    pub fn bytes(self) -> [u8; 16] {
        let mut b = [0u8; 16];
        let [w0, w1] = self.qwords;
        let (lo, hi) = b.split_at_mut(8);
        lo.copy_from_slice(&w0.to_ne_bytes());
        hi.copy_from_slice(&w1.to_ne_bytes());
        b
    }
}

impl<'a> Arg<'a> for Id128 {
    type Safe = [u8; 16];
    fn take(self) -> [u8; 16] {
        self.bytes()
    }
}

/// A handle that C holds as a pointer and that points to nothing, like
/// `sd_login_monitor *`, which is a descriptor number plus one. Only its
/// bits are looked at; it is never dereferenced.
#[repr(transparent)]
pub struct Handle(*mut c_void);

impl Handle {
    /// The handle with these bits, 0 for NULL.
    pub fn from_bits(bits: usize) -> Handle {
        Handle(core::ptr::without_provenance_mut(bits))
    }
}

impl<'a> Arg<'a> for Handle {
    type Safe = usize;
    fn take(self) -> usize {
        self.0.addr()
    }
}

/// A [`Handle`] of a descriptor that the function takes from the caller to
/// close it, as `sd_login_monitor_unref()` does. The body gets the
/// descriptor itself, once, or `None` for NULL and for a negative number,
/// which is no descriptor. Rust code makes one only out of a descriptor it
/// owns, so that it cannot have one closed that is somebody else's.
#[repr(transparent)]
pub struct OwnedHandle(*mut c_void);

impl OwnedHandle {
    pub fn from_fd(fd: OwnedFd) -> OwnedHandle {
        OwnedHandle(core::ptr::without_provenance_mut(fd_to_monitor(sys::fd_release(fd))))
    }

    pub fn null() -> OwnedHandle {
        OwnedHandle(core::ptr::null_mut())
    }
}

impl<'a> Arg<'a> for OwnedHandle {
    type Safe = Option<OwnedFd>;
    fn take(self) -> Option<OwnedFd> {
        let bits = self.0.addr();
        let fd = monitor_to_fd(bits);
        if bits == 0 || fd < 0 {
            return None;
        }
        // SAFETY: the number came with ownership of the descriptor: from
        // from_fd(), or from C, which passes a handle here to have it
        // closed and does not use it afterwards. That is the same
        // assumption about the caller as for every pointer of this module.
        // Should the descriptor not be open, the only thing done with it,
        // sys::fd_close(), fails with EBADF, as upstream's close() does.
        Some(unsafe { OwnedFd::from_raw_fd(fd) })
    }
}

/// An out-parameter `T *ret` that may be NULL.
#[repr(transparent)]
pub struct Out<'a, T> {
    slot: Option<NonNull<T>>,
    life: PhantomData<&'a mut T>,
}

impl<'a, T> Out<'a, T> {
    pub fn from_mut(slot: Option<&'a mut T>) -> Out<'a, T> {
        Out { slot: slot.map(NonNull::from), life: PhantomData }
    }
}

impl<'a, T> Arg<'a> for Out<'a, T> {
    type Safe = Option<OutVal<'a, T>>;
    fn take(self) -> Option<OutVal<'a, T>> {
        self.slot.map(|slot| OutVal { slot, life: PhantomData })
    }
}

/// A `char s[static N]` argument: NULL or `N` writable bytes.
#[repr(transparent)]
pub struct OutBuf<'a, const N: usize> {
    ptr: Option<NonNull<[u8; N]>>,
    life: PhantomData<&'a mut [u8; N]>,
}

impl<'a, const N: usize> OutBuf<'a, N> {
    pub fn from_mut(buf: Option<&'a mut [u8; N]>) -> OutBuf<'a, N> {
        OutBuf { ptr: buf.map(NonNull::from), life: PhantomData }
    }

    /// Writes the buffer and returns the pointer that came in; NULL comes
    /// back as NULL and nothing is written.
    pub fn fill(self, bytes: [u8; N]) -> *mut c_char {
        match self.ptr {
            Some(p) => {
                // SAFETY: the one assumption of this module: the argument
                // points to N writable bytes (`char s[static N]`), borrowed
                // for the call.
                unsafe { p.as_ptr().write(bytes) };
                p.as_ptr().cast::<c_char>()
            },
            None => core::ptr::null_mut(),
        }
    }
}

impl<'a, const N: usize> Arg<'a> for OutBuf<'a, N> {
    type Safe = OutBuf<'a, N>;
    fn take(self) -> OutBuf<'a, N> {
        self
    }
}

/// A `char ***ret` argument that may be NULL.
#[repr(transparent)]
pub struct OutNames<'a> {
    slot: Option<NonNull<*mut *mut c_char>>,
    life: PhantomData<&'a mut *mut *mut c_char>,
}

impl<'a> Arg<'a> for OutNames<'a> {
    type Safe = Option<OutStrv<'a>>;
    fn take(self) -> Option<OutStrv<'a>> {
        self.slot.map(|slot| OutStrv { slot, life: PhantomData })
    }
}

/// A `char **` variable for an [`OutNames`] to point to, for Rust callers
/// (the tests). It starts out NULL and only [`strv_put`] writes it.
pub struct NamesSlot {
    ptr: *mut *mut c_char,
}

impl NamesSlot {
    #[allow(clippy::new_without_default)]
    pub fn new() -> NamesSlot {
        NamesSlot { ptr: core::ptr::null_mut() }
    }

    pub fn arg(&mut self) -> OutNames<'_> {
        OutNames { slot: Some(NonNull::from(&mut self.ptr)), life: PhantomData }
    }

    pub fn null<'a>() -> OutNames<'a> {
        OutNames { slot: None, life: PhantomData }
    }

    /// The strings of the array in the slot, which is freed and the slot
    /// set to NULL again; `None` if the slot holds NULL.
    pub fn take(&mut self) -> Option<Vec<Vec<u8>>> {
        let ptr = NonNull::new(core::mem::replace(&mut self.ptr, core::ptr::null_mut()))?;
        let mut names = Vec::new();
        let mut len = 0;
        loop {
            // SAFETY: the slot only ever holds an array strv_put() handed
            // over: entries up to and including a NULL one are readable,
            // and each entry before it is a C string.
            let entry = unsafe { ptr.as_ptr().add(len).read() };
            if entry.is_null() {
                break;
            }
            // SAFETY: as above.
            names.push(unsafe { CStr::from_ptr(entry) }.to_bytes().to_vec());
            len += 1;
        }
        // What strv_put() gave away comes back into Rust's ownership.
        drop(Strv { ptr, cap: len, len });
        Some(names)
    }
}

impl Drop for NamesSlot {
    fn drop(&mut self) {
        self.take();
    }
}

/// A `char **ret` argument that may be NULL: where a string from
/// `malloc()` goes.
#[repr(transparent)]
pub struct OutStr<'a> {
    slot: Option<NonNull<*mut u8>>,
    life: PhantomData<&'a mut *mut u8>,
}

impl<'a> Arg<'a> for OutStr<'a> {
    type Safe = Option<OutCStr<'a>>;
    fn take(self) -> Option<OutCStr<'a>> {
        self.slot.map(|slot| OutCStr { inner: OutPtr { slot, life: PhantomData } })
    }
}

/// A `char *` variable for an [`OutStr`] to point to, for Rust callers
/// (the tests). It starts out NULL and only [`cstr_out`] and [`cstr_null`]
/// write it.
pub struct StrSlot {
    ptr: *mut u8,
}

impl StrSlot {
    #[allow(clippy::new_without_default)]
    pub fn new() -> StrSlot {
        StrSlot { ptr: core::ptr::null_mut() }
    }

    pub fn arg(&mut self) -> OutStr<'_> {
        OutStr { slot: Some(NonNull::from(&mut self.ptr)), life: PhantomData }
    }

    pub fn null<'a>() -> OutStr<'a> {
        OutStr { slot: None, life: PhantomData }
    }

    /// The string in the slot, which is freed and the slot set to NULL
    /// again; `None` if the slot holds NULL.
    pub fn take(&mut self) -> Option<Vec<u8>> {
        let ptr = NonNull::new(core::mem::replace(&mut self.ptr, core::ptr::null_mut()))?;
        // SAFETY: the slot only ever holds a block cstr_out() handed
        // over, which ends in a NUL byte.
        let bytes = unsafe { CStr::from_ptr(ptr.as_ptr().cast::<c_char>()) }.to_bytes().to_vec();
        // What ptr_put() gave away comes back into Rust's ownership.
        drop(CBuf { ptr, len: bytes.len() + 1 });
        Some(bytes)
    }
}

impl Drop for StrSlot {
    fn drop(&mut self) {
        self.take();
    }
}

/// A `T **ret` argument that may be NULL: where an array from `malloc()`
/// goes (`uid_t **`, `int **`). Its length is the function's to tell.
#[repr(transparent)]
pub struct OutArr<'a, T> {
    slot: Option<NonNull<*mut T>>,
    life: PhantomData<&'a mut *mut T>,
}

impl<'a, T> Arg<'a> for OutArr<'a, T> {
    type Safe = Option<OutPtr<'a, T>>;
    fn take(self) -> Option<OutPtr<'a, T>> {
        self.slot.map(|slot| OutPtr { slot, life: PhantomData })
    }
}

/// A `T *` variable for an [`OutArr`] to point to, for Rust callers (the
/// tests). It starts out NULL and only [`ptr_put`] and [`ptr_put_null`]
/// write it. The array cannot be read back from here, since its length is
/// not known to the slot; it is freed when the slot is dropped.
pub struct ArrSlot<T> {
    ptr: *mut T,
}

impl<T> ArrSlot<T> {
    #[allow(clippy::new_without_default)]
    pub fn new() -> ArrSlot<T> {
        ArrSlot { ptr: core::ptr::null_mut() }
    }

    pub fn arg(&mut self) -> OutArr<'_, T> {
        OutArr { slot: Some(NonNull::from(&mut self.ptr)), life: PhantomData }
    }

    pub fn null<'a>() -> OutArr<'a, T> {
        OutArr { slot: None, life: PhantomData }
    }

    pub fn is_null(&self) -> bool {
        self.ptr.is_null()
    }
}

impl<T> Drop for ArrSlot<T> {
    fn drop(&mut self) {
        if let Some(ptr) = NonNull::new(self.ptr) {
            // What ptr_put() gave away comes back into Rust's ownership;
            // freeing does not look at the length.
            drop(CBuf { ptr, len: 0 });
        }
    }
}

/// One `struct iovec` as C lays it out: a pointer and a length.
#[repr(C)]
pub struct IoVecC<'a> {
    base: *const u8,
    len: usize,
    life: PhantomData<&'a [u8]>,
}

/// A `const struct iovec *iov` argument. Its length is the [`IoVecCount`].
#[repr(transparent)]
pub struct IoVecsPtr<'a> {
    ptr: *const IoVecC<'a>,
}

/// The number of entries of an [`IoVecsPtr`], an `int n` argument.
#[repr(transparent)]
pub struct IoVecCount(c_int);

/// The entries of a `const struct iovec *iov, int n` pair.
pub struct IoVecs<'a> {
    entries: &'a [IoVecC<'a>],
}

impl<'a> Arg<'a> for IoVecsPtr<'a> {
    type Safe = IoVecsPtr<'a>;
    fn take(self) -> IoVecsPtr<'a> {
        self
    }
}

impl<'a> Arg<'a> for IoVecCount {
    type Safe = IoVecCount;
    fn take(self) -> IoVecCount {
        self
    }
}

impl<'a> IoVecsPtr<'a> {
    /// The entries, or `None` for a NULL pointer or a count that is not
    /// positive.
    pub fn with(self, n: IoVecCount) -> Option<IoVecs<'a>> {
        if self.ptr.is_null() || n.0 <= 0 {
            return None;
        }
        // SAFETY: the one assumption of this module: `iov` points to `n`
        // entries, readable for the call. The two only come together from
        // C or from from_slice().
        Some(IoVecs { entries: unsafe { core::slice::from_raw_parts(self.ptr, n.0 as usize) } })
    }

    /// The two arguments for a Rust slice, for tests.
    pub fn from_slice(s: &'a [IoVecC<'a>]) -> (IoVecsPtr<'a>, IoVecCount) {
        (IoVecsPtr { ptr: s.as_ptr() }, IoVecCount(c_int::try_from(s.len()).unwrap_or(0)))
    }

    /// A NULL pointer, for tests.
    pub fn null() -> IoVecsPtr<'a> {
        IoVecsPtr { ptr: core::ptr::null() }
    }
}

impl IoVecCount {
    /// A count that is not positive, `n` or else 0, for tests: any other
    /// comes with its pointer, from from_slice().
    pub fn none(n: c_int) -> IoVecCount {
        IoVecCount(n.min(0))
    }
}

impl<'a> IoVecs<'a> {
    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// The bytes of entry `i`, or nothing if its pointer is NULL. An entry
    /// of a single byte also gives nothing, so that the pointer is not used
    /// where upstream does not use it (`iov_len <= 1`): no caller tells the
    /// two apart.
    pub fn get(&self, i: usize) -> &'a [u8] {
        match self.entries.get(i) {
            // No object is larger than isize::MAX.
            Some(e) if !e.base.is_null() && e.len > 1 && isize::try_from(e.len).is_ok() => {
                // SAFETY: the one assumption of this module: an entry that
                // is not NULL points to `len` bytes, readable for the call.
                unsafe { core::slice::from_raw_parts(e.base, e.len) }
            },
            _ => &[],
        }
    }
}

impl<'a> IoVecC<'a> {
    /// The entry for `b`, for tests.
    pub fn of(b: &'a [u8]) -> IoVecC<'a> {
        IoVecC { base: b.as_ptr(), len: b.len(), life: PhantomData }
    }

    /// An entry with a NULL pointer, for tests.
    pub fn null() -> IoVecC<'a> {
        IoVecC { base: core::ptr::null(), len: 7, life: PhantomData }
    }
}

/// A `const int *fds` argument.
#[repr(transparent)]
pub struct FdsPtr<'a> {
    ptr: *const c_int,
    life: PhantomData<&'a [c_int]>,
}

impl<'a> Arg<'a> for FdsPtr<'a> {
    type Safe = FdsPtr<'a>;
    fn take(self) -> FdsPtr<'a> {
        self
    }
}

impl<'a> FdsPtr<'a> {
    pub fn is_null(&self) -> bool {
        self.ptr.is_null()
    }
}

/// The length C passed with the pointer.
#[repr(transparent)]
pub struct FdCount(c_uint);

impl<'a> Arg<'a> for FdCount {
    type Safe = FdCount;
    fn take(self) -> FdCount {
        self
    }
}

impl FdCount {
    pub fn get(&self) -> usize {
        self.0 as usize
    }
}

/// The length C passed with the pointer.
#[repr(transparent)]
pub struct FdSize(usize);

impl<'a> Arg<'a> for FdSize {
    type Safe = FdSize;
    fn take(self) -> FdSize {
        self
    }
}

impl FdSize {
    pub fn get(&self) -> usize {
        self.0
    }
}

/// A `const struct sockaddr *addr` argument.
#[repr(transparent)]
pub struct SockAddrPtr<'a> {
    ptr: *const u8,
    life: PhantomData<&'a [u8]>,
}

impl<'a> Arg<'a> for SockAddrPtr<'a> {
    type Safe = SockAddrPtr<'a>;
    fn take(self) -> SockAddrPtr<'a> {
        self
    }
}

impl<'a> SockAddrPtr<'a> {
    pub fn is_null(&self) -> bool {
        self.ptr.is_null()
    }
}

/// The length C passed with the pointer.
#[repr(transparent)]
pub struct AddrLen(c_uint);

impl<'a> Arg<'a> for AddrLen {
    type Safe = AddrLen;
    fn take(self) -> AddrLen {
        self
    }
}

impl AddrLen {
    pub fn get(&self) -> usize {
        self.0 as usize
    }
}

/// The `const char *path` argument of `sd_is_socket_unix()`.
#[repr(transparent)]
pub struct PathPtr<'a> {
    ptr: *const u8,
    life: PhantomData<&'a [u8]>,
}

impl<'a> Arg<'a> for PathPtr<'a> {
    type Safe = PathPtr<'a>;
    fn take(self) -> PathPtr<'a> {
        self
    }
}

impl<'a> PathPtr<'a> {
    pub fn is_null(&self) -> bool {
        self.ptr.is_null()
    }
}

/// The length C passed with the pointer.
#[repr(transparent)]
pub struct PathLen(usize);

impl<'a> Arg<'a> for PathLen {
    type Safe = PathLen;
    fn take(self) -> PathLen {
        self
    }
}

impl PathLen {
    pub fn get(&self) -> usize {
        self.0
    }
}

impl<'a> FdsPtr<'a> {
    pub fn from_slice(s: &'a [c_int]) -> (FdsPtr<'a>, FdCount, FdSize) {
        (FdsPtr { ptr: s.as_ptr(), life: PhantomData }, FdCount(s.len() as c_uint), FdSize(s.len()))
    }

    pub fn null(n: usize) -> (FdsPtr<'a>, FdCount, FdSize) {
        (FdsPtr { ptr: core::ptr::null(), life: PhantomData }, FdCount(n as c_uint), FdSize(n))
    }

    fn slice(self, n: usize) -> Option<&'a [c_int]> {
        if self.ptr.is_null() {
            return if n == 0 { Some(&[]) } else { None };
        }
        // SAFETY: the one assumption of this module: `fds` points to
        // `n_fds` descriptors, valid and unchanged for the call; `n` is
        // the length C passed with it (an FdCount or FdSize cannot be
        // made otherwise). An `int` has no invalid values.
        Some(unsafe { core::slice::from_raw_parts(self.ptr, n) })
    }

    /// The descriptors: `None` for NULL with a count that is not zero.
    pub fn with_count(self, n: FdCount) -> Option<&'a [c_int]> {
        self.slice(n.get())
    }

    /// The same for a `size_t` count.
    pub fn with_size(self, n: FdSize) -> Option<&'a [c_int]> {
        self.slice(n.get())
    }
}

impl<'a> SockAddrPtr<'a> {
    pub fn from_slice(s: &'a [u8]) -> (SockAddrPtr<'a>, AddrLen) {
        (SockAddrPtr { ptr: s.as_ptr(), life: PhantomData }, AddrLen(s.len() as c_uint))
    }

    pub fn null(n: usize) -> (SockAddrPtr<'a>, AddrLen) {
        (SockAddrPtr { ptr: core::ptr::null(), life: PhantomData }, AddrLen(n as c_uint))
    }

    /// The `addr_len` bytes of the address: `None` for NULL.
    pub fn with_len(self, n: AddrLen) -> Option<&'a [u8]> {
        if self.ptr.is_null() {
            return None;
        }
        // SAFETY: the one assumption of this module: `addr` points to
        // `addr_len` bytes, valid and unchanged for the call.
        Some(unsafe { core::slice::from_raw_parts(self.ptr, n.get()) })
    }
}

/// The path argument of `sd_is_socket_unix()` with its length.
pub enum UnixPath<'a> {
    /// No path was given.
    Null,
    /// `length` was 0: the path is a C string.
    Str(&'a CStr),
    /// `length` bytes that start with a byte that is not NUL.
    Path(PathBytes<'a>),
    /// `length` bytes that start with a NUL: an abstract address.
    Abstract(&'a [u8]),
}

/// A path given with its length. Upstream compares `length + 1` bytes of
/// it with the name of the socket, but only when the name is that long;
/// so the byte after the path is read under the same condition only.
pub struct PathBytes<'a> {
    ptr: *const u8,
    length: usize,
    life: PhantomData<&'a [u8]>,
}

impl<'a> PathBytes<'a> {
    /// The path and the byte after it, if a name of `room` bytes can
    /// hold them; `None` if not, and then nothing is read.
    pub fn if_fits(&self, room: usize) -> Option<&'a [u8]> {
        let n = self.length.checked_add(1)?;
        if n > room {
            return None;
        }
        // SAFETY: the one assumption of this module: `length` bytes of
        // path are readable, and the byte after them where the caller
        // measured a string, as upstream's memcmp() of `length + 1`
        // bytes needs in this same case.
        Some(unsafe { core::slice::from_raw_parts(self.ptr, n) })
    }
}

impl<'a> PathPtr<'a> {
    pub fn from_cstr(s: &'a CStr) -> (PathPtr<'a>, PathLen) {
        (PathPtr { ptr: s.as_ptr().cast::<u8>(), life: PhantomData }, PathLen(0))
    }

    /// `s` with its true length: for a path, `s` without its last byte.
    pub fn from_slice(s: &'a [u8]) -> (PathPtr<'a>, PathLen) {
        let length = match s.first() {
            Some(0) | None => s.len(),
            Some(_) => s.len().saturating_sub(1),
        };
        (PathPtr { ptr: s.as_ptr(), life: PhantomData }, PathLen(length))
    }

    pub fn null() -> (PathPtr<'a>, PathLen) {
        (PathPtr { ptr: core::ptr::null(), life: PhantomData }, PathLen(0))
    }

    pub fn with_len(self, n: PathLen) -> UnixPath<'a> {
        if self.ptr.is_null() {
            return UnixPath::Null;
        }
        let length = n.get();
        if length == 0 {
            // SAFETY: the one assumption of this module: with a length of
            // 0, `path` is a NUL-terminated string (sd_is_socket_unix(3)).
            return UnixPath::Str(unsafe { CStr::from_ptr(self.ptr.cast::<c_char>()) });
        }
        // SAFETY: `length > 0`, so by the one assumption at least one byte
        // is readable.
        let first = unsafe { self.ptr.read() };
        if first != 0 {
            UnixPath::Path(PathBytes { ptr: self.ptr, length, life: PhantomData })
        } else {
            // SAFETY: the one assumption: `length` bytes are readable.
            UnixPath::Abstract(unsafe { core::slice::from_raw_parts(self.ptr, length) })
        }
    }
}

/// [`ret_put`] for an out-parameter that may be NULL: then the result is
/// worked out and dropped, as upstream does. An error outside upstream's
/// range of errno values, which no port returns, is `EIO`.
pub fn ret_out<T>(code: c_int, r: Result<T, i32>, out: Option<OutVal<'_, T>>) -> c_int {
    let r = match r {
        Err(e) if !(0 < e && e < 4096) => Err(5),
        r => r,
    };
    match out {
        Some(mut o) => ret_put(code, r, &mut o),
        None => ret_only(code, &r),
    }
}

/// Defines one entry point: an `extern "C"` function under upstream's name,
/// with upstream's prototype spelled in the argument types of this module.
/// The body is an ordinary function that gets the safe counterpart of each
/// argument and may not use `unsafe`.
///
/// The entry points are not `unsafe fn`: their argument types carry the
/// promise instead (see the module documentation), and Rust code can only
/// build those from references.
#[macro_export]
macro_rules! shim {
    ($(#[$meta:meta])* fn $name:ident<$lt:lifetime>($($arg:ident: $ty:ty),* $(,)?) -> $ret:ty $body:block) => {
        $(#[$meta])*
        // `no_mangle` is what the `unsafe_code` lint objects to here: the
        // symbol is upstream's.
        #[allow(unsafe_code)]
        #[allow(clippy::extra_unused_lifetimes)]
        #[no_mangle]
        pub extern "C" fn $name<$lt>($($arg: $ty),*) -> $ret {
            #[forbid(unsafe_code)]
            #[allow(clippy::extra_unused_lifetimes)]
            fn body<$lt>($($arg: <$ty as $crate::cabi::Arg<$lt>>::Safe),*) -> $ret $body
            body($(<$ty as $crate::cabi::Arg<$lt>>::take($arg)),*)
        }
    };
}
