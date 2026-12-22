// SPDX-License-Identifier: LGPL-2.1-or-later
//! The C boundary: every raw pointer of the crate is read, written,
//! allocated or freed here and nowhere else.
//!
//! This is the one module of sd-oxide that allows `unsafe`. Each unsafe
//! operation sits in a small safe function whose types and run-time checks
//! leave no way to call it wrongly from safe Rust; the shims in the other
//! modules are compositions of those functions and hold no pointer logic
//! (the `shim!` macro forbids `unsafe` in their bodies).
//!
//! # The one assumption
//!
//! Pointers that C passes in are what the C prototype says: a `const char *`
//! is NULL or points to a NUL-terminated string that stays valid and
//! unchanged for the call; a `char **` out-parameter is NULL or points to
//! writable storage for one pointer; a `const char **` cursor is NULL or
//! points to a pointer that is NULL or a string as above. The argument
//! types ([`Str`], [`OptStr`], [`Out`], [`OptOut`], [`CursorArg`]) stand for
//! exactly that. Their fields are private and Rust code can only make them
//! from references to things that are what the prototype asks for
//! (`from_cstr` of a `CStr`, `from_slot` of a [`RetSlot`] or
//! [`CursorSlot`]), so the only values that rest on the assumption are
//! those C passes to an `extern "C"` function.
//! Nothing checks it, and nothing can.
//!
//! # Trusted and proved
//!
//! The primitives are trusted: their bodies are `external_body`, Verus
//! takes their contracts as given (`docs/properties/cmem.md` lists them
//! with status `trusted`):
//!
//! - [`block_alloc`] (`malloc()`), [`block_push`] (one byte written into a
//!   block this value owns, bounds checked at run time too),
//!   [`block_seal`] (the full block becomes a C string) and the `Drop` of
//!   [`Block`] and [`MallocStr`] (`free()`);
//! - [`str_bytes`] (`strlen()` and the view of a C string as a slice);
//! - [`out_put`], [`out_put_null`] (one pointer written through an
//!   out-parameter), [`val_put`] (one plain value written through an
//!   out-parameter), [`malloc_str_into_raw`];
//! - [`cursor_load`], [`cursor_bytes`], [`cursor_move`] (a `const char **`
//!   read once, and set to NULL or to a position inside the string it
//!   pointed to, bounds checked at run time).
//!
//! Built on them and checked by [Verus], for all inputs:
//!
//! - nothing panics;
//! - [`dup`]: the string returned is NUL-terminated and holds exactly the
//!   bytes given (`block_seal()` is only reached with every byte of the
//!   block written, the last one NUL and none before it); bytes that
//!   contain a NUL give `EINVAL`, never a truncated string; a failed
//!   `malloc()` gives `ENOMEM`;
//! - [`ret_str`], [`ret_code`], [`ret_val`]: a failure returns the
//!   negative of its errno value, which is below zero, and leaves the
//!   out-parameter as it was; only a success writes it, with exactly the
//!   result's bytes (or the value), and returns the non-negative code asked
//!   for;
//! - [`ret_ptr`]: NULL on failure, the string otherwise.
//!
//! Not proved by Verus, true by construction: every path frees what it
//! allocated. A [`Block`] or [`MallocStr`] that is not handed to C is
//! dropped, and its `Drop` calls `free()`; the only ways out of Rust's
//! ownership are [`out_put`] and [`malloc_str_into_raw`]. Miri runs the
//! shims' tests with its leak checker to check that.
//!
//! No panic crosses into C: the verified code cannot panic, and for the
//! rest the workspace builds with `panic = "abort"`, so a panic ends the
//! process the way upstream's `assert()` does and never unwinds into C.
//! Where upstream asserts that a pointer is not NULL, the shims call
//! `abort()` ([`Arg::take`] of [`Str`], [`Out`] and [`CursorArg`]).
//!
//! `vstd::raw_ptr` (`PointsTo`, `allocate()`) is not used: its allocator is
//! Rust's, and these blocks must be `malloc()`'s so that upstream's
//! `free()` and `_cleanup_free_` release them. The model here is smaller:
//! an owned block with the bytes written so far as its ghost view.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]
// Verus proves the indexing in bounds.
#![allow(clippy::indexing_slicing, clippy::question_mark, clippy::len_zero)]

use core::ffi::{c_char, c_int, c_uint, c_void, CStr};
use core::marker::PhantomData;
use core::ptr::NonNull;
use vstd::prelude::*;

extern "C" {
    fn malloc(size: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}

verus! {

pub const ENOMEM: i32 = 12;

pub const EINVAL: i32 = 22;

pub const ENAMETOOLONG: i32 = 36;

pub const EMSGSIZE: i32 = 90;

/// A positive errno value: what `-ERRNO_MAX..-1` covers upstream.
pub open spec fn is_errno(e: i32) -> bool {
    0 < e < 4096
}

/// There is a NUL byte in `s`.
pub open spec fn has_nul(s: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < s.len() && s[i] == 0
}

// ---------------------------------------------------------------------------
// Trusted primitives: memory from malloc().
// ---------------------------------------------------------------------------

/// A block from `malloc()` that this value owns, filled from the front.
/// Dropping it frees it.
#[verifier::external_body]
pub struct Block {
    ptr: NonNull<u8>,
    /// Bytes allocated.
    cap: usize,
    /// Bytes written, `ptr[..len]`.
    len: usize,
}

impl Block {
    /// The bytes written so far.
    pub uninterp spec fn view(&self) -> Seq<u8>;

    /// The size of the block.
    pub uninterp spec fn cap(&self) -> nat;
}

/// `malloc(cap)`. `None` when it returns NULL.
#[verifier::external_body]
pub fn block_alloc(cap: usize) -> (r: Option<Block>)
    requires
        cap > 0,
    ensures
        r matches Some(b) ==> b@.len() == 0 && b.cap() == cap,
{
    if cap == 0 {
        return None;
    }
    // SAFETY: malloc() may be called with any size; the result is checked
    // for NULL before it is used.
    let p = unsafe { malloc(cap) };
    NonNull::new(p.cast::<u8>()).map(|ptr| Block { ptr, cap, len: 0 })
}

/// Writes the next byte of the block.
#[verifier::external_body]
pub fn block_push(b: &mut Block, v: u8)
    requires
        old(b)@.len() < old(b).cap(),
    ensures
        final(b)@ == old(b)@.push(v),
        final(b).cap() == old(b).cap(),
{
    if b.len >= b.cap {
        // Never reached from verified code (the precondition); for any
        // other caller, stopping is the only safe answer.
        std::process::abort();
    }
    // SAFETY: `ptr` is a live block of `cap` bytes from malloc() that this
    // value owns and nothing else points into; `len < cap` was checked, so
    // the address written is inside the block.
    unsafe { b.ptr.as_ptr().add(b.len).write(v) };
    b.len += 1;
}

/// A C string from `malloc()` that this value owns: its bytes and one NUL.
/// Dropping it frees it; upstream's `free()` does the same once it is
/// handed over.
#[verifier::external_body]
pub struct MallocStr {
    ptr: NonNull<c_char>,
}

impl MallocStr {
    /// The bytes of the string, without the NUL that ends it.
    pub uninterp spec fn view(&self) -> Seq<u8>;
}

/// A block that is full, ends in NUL and has no NUL before, as a C string.
#[verifier::external_body]
pub fn block_seal(b: Block) -> (s: MallocStr)
    requires
        b@.len() == b.cap(),
        b@.len() > 0,
        b@.last() == 0,
        !has_nul(b@.drop_last()),
    ensures
        s@ == b@.drop_last(),
{
    // SAFETY: when `len == cap` and `cap > 0`, every byte of the block has
    // been written by block_push(), so the last one may be read.
    if b.len != b.cap || b.cap == 0 || unsafe { b.ptr.as_ptr().add(b.cap - 1).read() } != 0 {
        // Never reached from verified code. A block that is not
        // NUL-terminated must not leave as a C string.
        std::process::abort();
    }
    let ptr = b.ptr.cast::<c_char>();
    // The block now belongs to the MallocStr; its own Drop must not free it.
    core::mem::forget(b);
    MallocStr { ptr }
}

// ---------------------------------------------------------------------------
// Trusted primitives: what C passes in.
// ---------------------------------------------------------------------------

/// The bytes of the C string at `ptr`, without the NUL: `strlen()`.
#[verifier::external_body]
fn str_bytes(ptr: NonNull<c_char>, life: PhantomData<&u8>) -> (r: &[u8])
    ensures
        !has_nul(r@),
{
    let _ = life;
    // SAFETY: the one assumption of this module. `ptr` comes from a Str,
    // OptStr or CursorArg, which only C (bound by the prototype: a
    // NUL-terminated string, valid and unchanged for the call) and
    // references to Rust `CStr`s can make; the lifetime is that of the
    // borrow of the argument, which ends with the call.
    unsafe { CStr::from_ptr(ptr.as_ptr()) }.to_bytes()
}

/// A `char **ret` out-parameter, not NULL. What has been written through it
/// in this call is its ghost view: nothing, NULL or a string.
#[verifier::external_body]
pub struct OutStr<'a> {
    slot: NonNull<*mut c_char>,
    life: PhantomData<&'a mut *mut c_char>,
}

impl<'a> OutStr<'a> {
    pub uninterp spec fn view(&self) -> Option<Option<Seq<u8>>>;
}

/// `*ret = s`, and C owns the string from here on.
#[verifier::external_body]
pub fn out_put(o: &mut OutStr<'_>, s: MallocStr)
    ensures
        final(o)@ == Some(Some(s@)),
{
    let p = malloc_str_into_raw(s);
    // SAFETY: `slot` comes from an Out or OptOut that was not NULL, which
    // only C (bound by the prototype: writable storage for one pointer) and
    // `&mut *mut c_char` references can make; this OutStr borrows it
    // exclusively for the call.
    unsafe { o.slot.as_ptr().write(p) };
}

/// `*ret = NULL`.
#[verifier::external_body]
pub fn out_put_null(o: &mut OutStr<'_>)
    ensures
        final(o)@ == Some(None::<Seq<u8>>),
{
    // SAFETY: as in out_put().
    unsafe { o.slot.as_ptr().write(core::ptr::null_mut()) };
}

/// A `const char **p` cursor, read once: where it pointed, as a string.
#[verifier::external_body]
pub struct Cursor<'a> {
    slot: NonNull<*const c_char>,
    base: Option<NonNull<c_char>>,
    len: usize,
    life: PhantomData<&'a mut &'a u8>,
}

impl<'a> Cursor<'a> {
    /// The string `*p` pointed to when the cursor was read, if any.
    pub uninterp spec fn input(&self) -> Option<Seq<u8>>;
}

/// A `const char **p` argument.
#[verifier::external_body]
#[repr(transparent)]
pub struct CursorArg<'a> {
    slot: Option<NonNull<*const c_char>>,
    life: PhantomData<&'a mut &'a u8>,
}

/// Reads `*p` and measures the string there. Upstream asserts that `p` is
/// not NULL; this stops the process if it is.
#[verifier::external_body]
pub fn cursor_load<'a>(arg: CursorArg<'a>) -> (c: Cursor<'a>)
    ensures
        c.input() matches Some(s) ==> !has_nul(s),
{
    let Some(slot) = arg.slot else {
        std::process::abort();
    };
    // SAFETY: the one assumption of this module: a CursorArg that is not
    // NULL points to storage for one pointer, which is NULL or a
    // NUL-terminated string (C's prototype, or `&mut` to a Rust `CStr`
    // pointer).
    let base = NonNull::new(unsafe { slot.as_ptr().read() }.cast_mut());
    let len = base.map_or(0, |b| str_bytes(b, PhantomData).len());
    Cursor { slot, base, len, life: PhantomData }
}

/// `*p`: the rest of the input, or `None` for NULL.
#[verifier::external_body]
pub fn cursor_bytes<'a>(c: &Cursor<'a>) -> (r: Option<&'a [u8]>)
    ensures
        match r {
            Some(s) => c.input() == Some(s@) && !has_nul(s@),
            None => c.input().is_none(),
        },
{
    c.base.map(|b| str_bytes(b, PhantomData))
}

/// `*p = NULL`, or `*p += to` for a position inside the string or at its
/// end.
#[verifier::external_body]
pub fn cursor_move(c: Cursor<'_>, to: Option<usize>)
    requires
        to matches Some(j) ==> c.input() matches Some(s) && j <= s.len(),
{
    let p: *const c_char = match (to, c.base) {
        (None, _) => core::ptr::null(),
        (Some(j), Some(base)) if j <= c.len => {
            // SAFETY: `base` points to a string of `len` bytes and its NUL
            // (cursor_load() measured it), and `j <= len`, so the result
            // is inside that string or at its NUL.
            unsafe { base.as_ptr().add(j) }
        },
        // Never reached from verified code.
        _ => std::process::abort(),
    };
    // SAFETY: `slot` comes from a CursorArg that was not NULL, which only C
    // (bound by the prototype: storage for one pointer) and `&mut`
    // references can make; this Cursor borrows it exclusively.
    unsafe { c.slot.as_ptr().write(p) };
}

// ---------------------------------------------------------------------------
// Verified: strings out, errors, out-parameters.
// ---------------------------------------------------------------------------

/// `-e`, for a positive errno value.
pub fn neg(e: i32) -> (c: i32)
    requires
        is_errno(e),
    ensures
        c == -e,
        c < 0,
{
    -e
}

/// Whether there is a NUL byte in `s`.
pub fn contains_nul(s: &[u8]) -> (r: bool)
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

/// A copy of `bytes` as a C string from `malloc()`, for C to `free()`.
pub fn dup(bytes: &[u8]) -> (r: Result<MallocStr, i32>)
    ensures
        match r {
            Ok(s) => s@ == bytes@ && !has_nul(bytes@),
            Err(e) => (e == EINVAL && has_nul(bytes@)) || (e == ENOMEM && !has_nul(bytes@)),
        },
{
    // A C string ends at its first NUL: such a result cannot be returned.
    if contains_nul(bytes) {
        return Err(EINVAL);
    }
    if bytes.len() == usize::MAX {
        return Err(ENOMEM);
    }
    let mut b = match block_alloc(bytes.len() + 1) {
        Some(b) => b,
        None => return Err(ENOMEM),
    };
    let mut i = 0;
    while i < bytes.len()
        invariant
            i <= bytes.len(),
            b.cap() == bytes.len() + 1,
            b@ == bytes@.subrange(0, i as int),
        decreases bytes.len() - i,
    {
        block_push(&mut b, bytes[i]);
        i += 1;
        assert(b@ =~= bytes@.subrange(0, i as int));
    }
    block_push(&mut b, 0);
    assert(b@.drop_last() =~= bytes@);
    Ok(block_seal(b))
}

/// The end of a function that returns `code` and a string through `ret`,
/// or a negative errno value and nothing.
pub fn ret_str(code: i32, r: Result<Vec<u8>, i32>, out: &mut OutStr<'_>) -> (c: i32)
    requires
        code >= 0,
        r matches Err(e) ==> is_errno(e),
    ensures
        match r {
            Ok(v) => {
                ||| c == code && final(out)@ == Some(Some(v@)) && !has_nul(v@)
                ||| c == -EINVAL && has_nul(v@) && final(out)@ == old(out)@
                ||| c == -ENOMEM && final(out)@ == old(out)@
            },
            Err(e) => c == -e && final(out)@ == old(out)@,
        },
        c < 0 || c == code,
        c < 0 ==> final(out)@ == old(out)@,
{
    match r {
        Ok(v) => match dup(v.as_slice()) {
            Ok(s) => {
                out_put(out, s);
                code
            },
            Err(e) => neg(e),
        },
        Err(e) => neg(e),
    }
}

/// The end of a function that only returns `code` or a negative errno
/// value.
pub fn ret_code(code: i32, r: &Result<Vec<u8>, i32>) -> (c: i32)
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
        Err(e) => neg(*e),
    }
}

/// The end of a function that returns a string, or NULL when it cannot.
pub fn ret_ptr(bytes: &[u8]) -> (r: Option<MallocStr>)
    ensures
        match r {
            Some(s) => s@ == bytes@,
            None => true,
        },
{
    dup(bytes).ok()
}

// ---------------------------------------------------------------------------
// Trusted primitives: a plain value out, for `T *ret` out-parameters.
// ---------------------------------------------------------------------------

/// A `T *ret` out-parameter, not NULL (`T` a plain value: an integer, a
/// `mode_t`, ...). What this call has written through it is its ghost view:
/// nothing, or one value.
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
pub fn val_put<T>(o: &mut OutVal<'_, T>, v: T)
    ensures
        final(o)@ == Some(v),
{
    // SAFETY: `slot` comes from an OutVal that was not NULL, which only C
    // (bound by the prototype: writable storage for one T) and `&mut T`
    // references can make; this OutVal borrows it exclusively for the call.
    // The write does not drop the old value, which C may have left
    // uninitialized.
    unsafe { o.slot.as_ptr().write(v) };
}

/// The end of a function that returns `code` and a value through `ret`, or a
/// negative errno value and nothing.
pub fn ret_val<T>(code: i32, r: Result<T, i32>, out: &mut OutVal<'_, T>) -> (c: i32)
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
            val_put(out, v);
            code
        },
        Err(e) => neg(e),
    }
}

} // verus!

/// Gives the string up: the caller, in the end C, owns it and frees it with
/// `free()`. Safe code, and no contract for Verus to trust: a leak at worst.
pub fn malloc_str_into_raw(s: MallocStr) -> *mut c_char {
    let p = s.ptr.as_ptr();
    core::mem::forget(s);
    p
}

impl Drop for Block {
    fn drop(&mut self) {
        // SAFETY: `ptr` came from malloc() in block_alloc() and this value
        // is its only owner; block_seal() forgets the Block it takes over.
        unsafe { free(self.ptr.as_ptr().cast::<c_void>()) };
    }
}

impl Drop for MallocStr {
    fn drop(&mut self) {
        // SAFETY: `ptr` came from malloc() by way of block_seal() and this
        // value is its only owner; malloc_str_into_raw() and out_put()
        // forget the MallocStr they give away.
        unsafe { free(self.ptr.as_ptr().cast::<c_void>()) };
    }
}

// ---------------------------------------------------------------------------
// The argument types of the entry points, and what the shims get for them.
// None of this needs `unsafe`: the pointers are only carried.
// ---------------------------------------------------------------------------

/// A `const char *` argument that upstream asserts not to be NULL.
#[repr(transparent)]
pub struct Str<'a> {
    ptr: Option<NonNull<c_char>>,
    life: PhantomData<&'a CStr>,
}

/// A `const char *` argument that may be NULL.
#[repr(transparent)]
pub struct OptStr<'a> {
    ptr: Option<NonNull<c_char>>,
    life: PhantomData<&'a CStr>,
}

/// A `char **ret` argument that upstream asserts not to be NULL.
#[repr(transparent)]
pub struct Out<'a> {
    slot: Option<NonNull<*mut c_char>>,
    life: PhantomData<&'a mut *mut c_char>,
}

/// A `char **ret` argument that may be NULL.
#[repr(transparent)]
pub struct OptOut<'a> {
    slot: Option<NonNull<*mut c_char>>,
    life: PhantomData<&'a mut *mut c_char>,
}

impl<'a> Str<'a> {
    pub fn from_cstr(s: &'a CStr) -> Str<'a> {
        Str { ptr: NonNull::new(s.as_ptr().cast_mut()), life: PhantomData }
    }

    pub fn null() -> Str<'a> {
        Str { ptr: None, life: PhantomData }
    }
}

impl<'a> OptStr<'a> {
    pub fn from_cstr(s: Option<&'a CStr>) -> OptStr<'a> {
        OptStr { ptr: s.and_then(|s| NonNull::new(s.as_ptr().cast_mut())), life: PhantomData }
    }
}

/// A `char *` variable for an out-parameter to point to, for Rust callers
/// (the tests). It starts out NULL, only [`out_put`] and [`out_put_null`]
/// write it, and so it holds NULL or a string it owns.
pub struct RetSlot {
    ptr: *mut c_char,
}

impl RetSlot {
    #[allow(clippy::new_without_default)]
    pub fn new() -> RetSlot {
        RetSlot { ptr: core::ptr::null_mut() }
    }

    /// Whether NULL is in the slot.
    pub fn is_null(&self) -> bool {
        self.ptr.is_null()
    }

    /// The bytes of the string in the slot, which is freed and the slot set
    /// to NULL again; `None` if the slot holds NULL.
    pub fn take(&mut self) -> Option<Vec<u8>> {
        let ptr = NonNull::new(core::mem::replace(&mut self.ptr, core::ptr::null_mut()))?;
        // What out_put() gave away comes back into Rust's ownership.
        let owned = MallocStr { ptr };
        let bytes = str_bytes(ptr, PhantomData).to_vec();
        drop(owned);
        Some(bytes)
    }
}

impl Drop for RetSlot {
    fn drop(&mut self) {
        self.take();
    }
}

impl<'a> Out<'a> {
    pub fn from_slot(slot: &'a mut RetSlot) -> Out<'a> {
        Out { slot: Some(NonNull::from(&mut slot.ptr)), life: PhantomData }
    }

    pub fn null() -> Out<'a> {
        Out { slot: None, life: PhantomData }
    }
}

impl<'a> OptOut<'a> {
    pub fn from_slot(slot: Option<&'a mut RetSlot>) -> OptOut<'a> {
        OptOut { slot: slot.map(|s| NonNull::from(&mut s.ptr)), life: PhantomData }
    }
}

/// A `T *ret` out-parameter that upstream asserts not to be NULL (`T` a
/// plain value: an integer, a `mode_t`, ...).
#[repr(transparent)]
pub struct OutV<'a, T> {
    slot: Option<NonNull<T>>,
    life: PhantomData<&'a mut T>,
}

/// A `T *ret` out-parameter that may be NULL.
#[repr(transparent)]
pub struct OptOutV<'a, T> {
    slot: Option<NonNull<T>>,
    life: PhantomData<&'a mut T>,
}

impl<'a, T> OutV<'a, T> {
    /// For Rust callers (the tests): an out-parameter over `v`.
    pub fn from_mut(v: &'a mut T) -> OutV<'a, T> {
        OutV { slot: Some(NonNull::from(v)), life: PhantomData }
    }

    pub fn null() -> OutV<'a, T> {
        OutV { slot: None, life: PhantomData }
    }
}

impl<'a, T> OptOutV<'a, T> {
    /// For Rust callers (the tests): an out-parameter over `v`, or NULL.
    pub fn from_mut(v: Option<&'a mut T>) -> OptOutV<'a, T> {
        OptOutV { slot: v.map(NonNull::from), life: PhantomData }
    }

    pub fn null() -> OptOutV<'a, T> {
        OptOutV { slot: None, life: PhantomData }
    }
}

impl<'a> CursorArg<'a> {
    /// A cursor over the pointer in `slot`.
    pub fn from_slot<'i>(slot: &'a mut CursorSlot<'i>) -> CursorArg<'a> {
        CursorArg { slot: Some(NonNull::from(&mut slot.ptr)), life: PhantomData }
    }
}

/// The `const char *` variable a test's cursor points to.
pub struct CursorSlot<'a> {
    ptr: *const c_char,
    start: *const c_char,
    life: PhantomData<&'a CStr>,
}

impl<'a> CursorSlot<'a> {
    pub fn new(input: Option<&'a CStr>) -> CursorSlot<'a> {
        let ptr = input.map_or(core::ptr::null(), CStr::as_ptr);
        CursorSlot { ptr, start: ptr, life: PhantomData }
    }

    /// Where the cursor is now: `None` for NULL, else the offset from where
    /// it started.
    pub fn offset(&self) -> Option<usize> {
        if self.ptr.is_null() {
            None
        } else {
            Some((self.ptr as usize).wrapping_sub(self.start as usize))
        }
    }
}

/// How an argument of an entry point becomes what the shim's body works
/// with. The conversions are safe functions; where upstream asserts that a
/// pointer is not NULL, they stop the process.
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

impl<'a> Arg<'a> for bool {
    type Safe = bool;
    fn take(self) -> bool {
        self
    }
}

impl<'a> Arg<'a> for c_uint {
    type Safe = c_uint;
    fn take(self) -> c_uint {
        self
    }
}

impl<'a> Arg<'a> for u64 {
    type Safe = u64;
    fn take(self) -> u64 {
        self
    }
}

impl<'a> Arg<'a> for Str<'a> {
    type Safe = &'a [u8];
    fn take(self) -> &'a [u8] {
        match self.ptr {
            Some(p) => str_bytes(p, PhantomData),
            // assert(s) upstream.
            None => std::process::abort(),
        }
    }
}

impl<'a> Arg<'a> for OptStr<'a> {
    type Safe = Option<&'a [u8]>;
    fn take(self) -> Option<&'a [u8]> {
        self.ptr.map(|p| str_bytes(p, PhantomData))
    }
}

impl<'a> Arg<'a> for Out<'a> {
    type Safe = OutStr<'a>;
    fn take(self) -> OutStr<'a> {
        match self.slot {
            Some(slot) => OutStr { slot, life: PhantomData },
            // assert(ret) upstream.
            None => std::process::abort(),
        }
    }
}

impl<'a> Arg<'a> for OptOut<'a> {
    type Safe = Option<OutStr<'a>>;
    fn take(self) -> Option<OutStr<'a>> {
        self.slot.map(|slot| OutStr { slot, life: PhantomData })
    }
}

impl<'a, T> Arg<'a> for OutV<'a, T> {
    type Safe = OutVal<'a, T>;
    fn take(self) -> OutVal<'a, T> {
        match self.slot {
            Some(slot) => OutVal { slot, life: PhantomData },
            // assert(ret) upstream.
            None => std::process::abort(),
        }
    }
}

impl<'a, T> Arg<'a> for OptOutV<'a, T> {
    type Safe = Option<OutVal<'a, T>>;
    fn take(self) -> Option<OutVal<'a, T>> {
        self.slot.map(|slot| OutVal { slot, life: PhantomData })
    }
}

impl<'a> Arg<'a> for CursorArg<'a> {
    type Safe = Cursor<'a>;
    fn take(self) -> Cursor<'a> {
        cursor_load(self)
    }
}

/// [`ret_str`] for a `ret` that may be NULL: then the result is worked out
/// and dropped, as upstream does.
pub fn ret_opt_str(code: c_int, r: Result<Vec<u8>, i32>, out: Option<OutStr<'_>>) -> c_int {
    match out {
        Some(mut o) => ret_str(code, r, &mut o),
        None => ret_code(code, &r),
    }
}

/// The success value a [`ret_two_opt_str`] function produces: two strings,
/// each optional.
pub type TwoOptStr = Result<(Option<Vec<u8>>, Option<Vec<u8>>), i32>;

/// [`ret_str`] for two independent `char **` out-parameters, each of which
/// may be NULL and each carrying an optional string (as `cg_split_spec()`
/// and `cg_path_get_unit_full()` return). On success both strings are
/// duplicated before either is written, so a duplication that fails leaves
/// both `*ret`s as they were; a present value is written, an absent one
/// writes NULL. On error neither is touched.
pub fn ret_two_opt_str(
    code: c_int,
    r: TwoOptStr,
    out1: Option<OutStr<'_>>,
    out2: Option<OutStr<'_>>,
) -> c_int {
    let (v1, v2) = match r {
        Ok(v) => v,
        Err(e) => return -e,
    };
    let s1 = match v1 {
        Some(b) => match dup(&b) {
            Ok(s) => Some(s),
            Err(e) => return -e,
        },
        None => None,
    };
    let s2 = match v2 {
        Some(b) => match dup(&b) {
            Ok(s) => Some(s),
            Err(e) => return -e,
        },
        None => None,
    };
    if let Some(mut o) = out1 {
        match s1 {
            Some(s) => out_put(&mut o, s),
            None => out_put_null(&mut o),
        }
    }
    if let Some(mut o) = out2 {
        match s2 {
            Some(s) => out_put(&mut o, s),
            None => out_put_null(&mut o),
        }
    }
    code
}

/// [`ret_val`] for a `ret` that may be NULL (`if (ret) *ret = ...` upstream):
/// `code` or the negative errno value, writing the value only when `ret` is
/// there.
pub fn ret_opt_val<T>(code: c_int, r: Result<T, i32>, out: Option<OutVal<'_, T>>) -> c_int {
    match out {
        Some(mut o) => ret_val(code, r, &mut o),
        None => match r {
            Ok(_) => code,
            Err(e) => -e,
        },
    }
}

/// The string, given up to C, or NULL.
pub fn into_ptr(s: Option<MallocStr>) -> *mut c_char {
    s.map_or(core::ptr::null_mut(), malloc_str_into_raw)
}

/// Defines one entry point: an `extern "C"` function under upstream's name,
/// with upstream's prototype spelled in the argument types of this module
/// ([`Str`] for `const char *`, [`Out`] for `char **`, ...). The body is an
/// ordinary function that gets the safe counterpart of each argument (a
/// slice for a string, an [`OutStr`] for an out-parameter) and may not use
/// `unsafe`.
///
/// The entry points are not `unsafe fn`: their argument types carry the
/// promise instead (see the module documentation), and Rust code can only
/// build those from references.
#[macro_export]
macro_rules! shim {
    ($(#[$meta:meta])* fn $name:ident<$lt:lifetime>($($arg:ident: $ty:ty),* $(,)?) -> $ret:ty $body:block) => {
        $(#[$meta])*
        // `no_mangle` is what the `unsafe_code` lint objects to here: the
        // symbol takes the place of upstream's C function of that name.
        #[allow(unsafe_code)]
        #[no_mangle]
        pub extern "C" fn $name<$lt>($($arg: $ty),*) -> $ret {
            #[forbid(unsafe_code)]
            fn body<$lt>($($arg: <$ty as $crate::cmem::Arg<$lt>>::Safe),*) -> $ret $body
            body($(<$ty as $crate::cmem::Arg<$lt>>::take($arg)),*)
        }
    };
}
