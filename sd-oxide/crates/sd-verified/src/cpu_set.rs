// SPDX-License-Identifier: LGPL-2.1-or-later
//! Sets of CPU or NUMA node numbers, as systemd v263's
//! `src/shared/cpu-set-util.c` keeps them: a bit for every number below
//! what is allocated, and what is allocated grows in steps of 64 bits and
//! never shrinks. The allocated size is part of the value: it is the
//! length of the property on D-Bus, and a set with nothing allocated is
//! "not set".
//!
//! The whole module is checked by [Verus]. Proved, for all inputs: nothing
//! panics; what is allocated is always a multiple of 64 bits and at most
//! [`MAX_NCPU`]; adding a range sets every number of the range and clears
//! none; the ranges [`CpuSet::ranges`] returns are within the set, each
//! with its start at or before its end.
//!
//! To check: `tools/verus.sh`.
//!
//! [Verus]: https://github.com/verus-lang/verus
#![allow(
    clippy::indexing_slicing,
    clippy::needless_range_loop,
    clippy::manual_div_ceil,
    clippy::len_without_is_empty,
    clippy::new_without_default,
    clippy::len_zero,
    clippy::assign_op_pattern
)]

use vstd::prelude::*;

verus! {

/// `CPU_SET_MAX_NCPU`
pub const MAX_NCPU: usize = 8192;

/// `ERANGE`
pub const ERANGE: i32 = 34;

/// `CPUSet`. `bits[i]` says whether `i` is in the set; the length is what
/// is allocated, in bits.
pub struct CpuSet {
    pub bits: Vec<bool>,
}

impl CpuSet {
    /// What every set keeps: `CPU_ALLOC_SIZE()` rounds to whole words.
    pub open spec fn wf(&self) -> bool {
        self.bits.len() % 64 == 0 && self.bits.len() <= MAX_NCPU
    }

    /// A set with nothing allocated: `(CPUSet) {}`.
    pub fn new() -> (c: CpuSet)
        ensures
            c.wf(),
            c.bits.len() == 0,
    {
        CpuSet { bits: Vec::new() }
    }

    /// `c->set != NULL`
    pub fn is_allocated(&self) -> (r: bool)
        ensures
            r == (self.bits.len() > 0),
    {
        self.bits.len() > 0
    }

    /// `cpu_set_realloc()`: room for `n` numbers. What is there stays.
    // port: src/shared/cpu-set-util.c cpu_set_realloc tested=settings_differential
    pub fn realloc(&mut self, n: usize) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).bits.len() >= old(self).bits.len(),
            forall|i: int| 0 <= i < old(self).bits.len() ==> final(self).bits[i] == old(self).bits[i],
            forall|i: int| old(self).bits.len() <= i < final(self).bits.len() ==> !final(self).bits[i],
            r is Ok ==> final(self).bits.len() >= n,
            r is Err ==> final(self).bits.len() == old(self).bits.len() && n > MAX_NCPU,
            r is Ok <==> n <= MAX_NCPU,
    {
        if n > MAX_NCPU {
            return Err(ERANGE);
        }
        // CPU_ALLOC_SIZE(), in bits
        let want = ((n + 63) / 64) * 64;
        while self.bits.len() < want
            invariant
                want % 64 == 0,
                want <= MAX_NCPU,
                self.bits.len() >= old(self).bits.len(),
                self.bits.len() <= want || self.bits.len() == old(self).bits.len(),
                old(self).wf(),
                forall|i: int| 0 <= i < old(self).bits.len() ==> self.bits[i] == old(self).bits[i],
                forall|i: int| old(self).bits.len() <= i < self.bits.len() ==> !self.bits[i],
            decreases want - self.bits.len(),
        {
            self.bits.push(false);
        }
        Ok(())
    }

    /// `cpu_set_add_range()`: every number from `start` to `end`.
    // port: src/shared/cpu-set-util.c cpu_set_add_range tested=settings_differential
    // port: src/shared/cpu-set-util.c cpu_set_add tested=settings_differential
    pub fn add_range(&mut self, start: usize, end: usize) -> (r: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).bits.len() >= old(self).bits.len(),
            r is Ok <==> end < MAX_NCPU,
            r is Err ==> final(self).bits@ == old(self).bits@,
            r is Ok ==> final(self).bits.len() > end,
            r is Ok ==> forall|i: int| start <= i <= end ==> final(self).bits[i],
            forall|i: int| 0 <= i < old(self).bits.len() && old(self).bits[i] ==> final(self).bits[i],
            forall|i: int| 0 <= i < final(self).bits.len() && #[trigger] final(self).bits[i] ==> (start <= i <= end) || (i < old(self).bits.len() && old(self).bits[i]),
    {
        if end >= MAX_NCPU {
            return Err(ERANGE);
        }
        match self.realloc(end + 1) {
            Ok(()) => {},
            Err(e) => return Err(e),
        }
        let ghost mid = self.bits@;
        let mut i = start;
        while i <= end
            invariant
                self.wf(),
                self.bits.len() == mid.len(),
                end < self.bits.len(),
                start <= i,
                forall|k: int| start <= k < i && k <= end ==> self.bits[k],
                forall|k: int| 0 <= k < mid.len() && mid[k] ==> self.bits[k],
                forall|k: int| 0 <= k < self.bits.len() && #[trigger] self.bits[k] ==> (start <= k <= end) || mid[k],
                forall|k: int| 0 <= k < mid.len() && #[trigger] mid[k] ==> k < old(self).bits.len() && old(self).bits[k],
                forall|k: int| 0 <= k < old(self).bits.len() && #[trigger] old(self).bits[k] ==> k < mid.len() && mid[k],
            decreases end + 1 - i,
        {
            self.bits.set(i, true);
            i += 1;
        }
        Ok(())
    }

    /// `cpu_set_add_set()`: everything in `src`, too.
    // port: src/shared/cpu-set-util.c cpu_set_add_set tested=settings_differential
    pub fn add_set(&mut self, src: &CpuSet)
        requires
            old(self).wf(),
            src.wf(),
        ensures
            final(self).wf(),
            final(self).bits.len() >= old(self).bits.len(),
            final(self).bits.len() >= src.bits.len(),
            forall|i: int| 0 <= i < src.bits.len() && src.bits[i] ==> final(self).bits[i],
            forall|i: int| 0 <= i < old(self).bits.len() && old(self).bits[i] ==> final(self).bits[i],
    {
        let n = src.bits.len();
        match self.realloc(n) {
            Ok(()) => {},
            Err(_) => return ,
        }
        let ghost mid = self.bits@;
        let mut i = 0;
        while i < n
            invariant
                self.wf(),
                n == src.bits.len(),
                self.bits.len() == mid.len(),
                n <= self.bits.len(),
                i <= n,
                forall|k: int| 0 <= k < i && src.bits[k] ==> self.bits[k],
                forall|k: int| 0 <= k < mid.len() && mid[k] ==> self.bits[k],
            decreases n - i,
        {
            if src.bits[i] {
                self.bits.set(i, true);
            }
            i += 1;
        }
    }

    /// The runs of numbers in the set, lowest first: what
    /// `cpu_set_to_range_string()` writes as `a` or `a-b`.
    // port: src/shared/cpu-set-util.c cpu_set_to_range_string tested=settings_differential
    pub fn ranges(&self) -> (r: Vec<(usize, usize)>)
        ensures
            forall|k: int| 0 <= k < r.len() ==> (#[trigger] r[k]).0 <= r[k].1 < self.bits.len(),
    {
        let mut out: Vec<(usize, usize)> = Vec::new();
        let mut start = 0;
        let mut in_range = false;
        let mut i = 0;
        while i < self.bits.len()
            invariant
                i <= self.bits.len(),
                in_range ==> start < i,
                forall|k: int| 0 <= k < out.len() ==> (#[trigger] out[k]).0 <= out[k].1 < self.bits.len(),
            decreases self.bits.len() - i,
        {
            if self.bits[i] {
                if !in_range {
                    start = i;
                    in_range = true;
                }
            } else {
                if in_range {
                    out.push((start, i - 1));
                }
                in_range = false;
            }
            i += 1;
        }
        if in_range {
            out.push((start, i - 1));
        }
        out
    }

    /// `cpu_set_to_dbus()`: the set as bytes, bit `i % 8` of byte `i / 8`
    /// for the number `i`, as long as what is allocated.
    // port: src/shared/cpu-set-util.c cpu_set_to_dbus tested=settings_differential
    pub fn to_bytes(&self) -> (r: Vec<u8>)
        requires
            self.wf(),
        ensures
            r.len() * 8 == self.bits.len(),
    {
        let mut out: Vec<u8> = Vec::new();
        let n = self.bits.len() / 8;
        let mut i = 0;
        while i < n
            invariant
                n * 8 == self.bits.len(),
                i <= n,
                out.len() == i,
            decreases n - i,
        {
            let mut b: u8 = 0;
            if self.bits[8 * i] {
                b = b + 1;
            }
            if self.bits[8 * i + 1] {
                b = b + 2;
            }
            if self.bits[8 * i + 2] {
                b = b + 4;
            }
            if self.bits[8 * i + 3] {
                b = b + 8;
            }
            if self.bits[8 * i + 4] {
                b = b + 16;
            }
            if self.bits[8 * i + 5] {
                b = b + 32;
            }
            if self.bits[8 * i + 6] {
                b = b + 64;
            }
            if self.bits[8 * i + 7] {
                b = b + 128;
            }
            out.push(b);
            i += 1;
        }
        out
    }
}

} // verus!

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]
    use super::*;

    #[test]
    fn ranges_and_bytes() {
        let mut c = CpuSet::new();
        assert!(!c.is_allocated());
        c.add_range(1, 1).unwrap();
        c.add_range(3, 4).unwrap();
        c.add_range(9, 9).unwrap();
        assert_eq!(c.ranges(), vec![(1, 1), (3, 4), (9, 9)]);
        assert_eq!(c.to_bytes(), vec![0x1a, 0x02, 0, 0, 0, 0, 0, 0]);
        assert_eq!(c.add_range(0, 8192), Err(ERANGE));
        c.add_range(8191, 8191).unwrap();
        assert_eq!(c.to_bytes().len(), 1024);
        let mut d = CpuSet::new();
        d.add_range(70, 70).unwrap();
        let mut e = CpuSet::new();
        e.add_range(0, 0).unwrap();
        e.add_set(&d);
        assert_eq!(e.ranges(), vec![(0, 0), (70, 70)]);
        assert_eq!(e.to_bytes().len(), 16);
    }
}
