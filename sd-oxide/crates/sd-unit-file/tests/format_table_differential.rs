// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for the table renderer: random simple tables are
//! rendered both by upstream's `src/shared/format-table.c`, linked from a
//! systemd v263 build (`tools/oracle/table-oracle.c`), and by
//! `sd_unit_file::format_table`, and the two renderings must be identical
//! byte for byte.
//!
//! Cases cover both the width-unconstrained path (target width 0, "as wide as
//! necessary") and a set **target width**: comfortably wide (room to spare,
//! columns expand), exactly the natural width, moderately narrow (columns
//! shrink without extreme truncation) and very narrow (columns forced down to
//! their minimum, so content is ellipsized). Cells are ASCII strings, header
//! cells, the plain integer types, empty (NULL-data) cells, and — now that
//! display width is a true UTF-8 console width — content with multibyte and
//! wide characters (`µ`, `é`, `中`, `あ`, a tab), to exercise console-width
//! sizing and UTF-8-safe ellipsization. Each cell either keeps its
//! default/inherited alignment or is given an explicit `align_percent` from
//! {0, 25, 50, 75, 100}, across every column including the last.
//!
//! `planted_bugs_are_noticed` renders an independent reference with one
//! deliberate change at a time and fails unless each change shows up as a
//! difference from the oracle, so the comparison cannot be silently vacuous.
//! The reference is first checked (bug-free) against the oracle, so the
//! per-bug differences are attributable to the planted bug alone.
//!
//! Environment:
//! - `SD_ORACLE_TABLE`: the oracle binary, built with
//!   `tools/oracle/build-table-oracle.sh`. When unset the test builds one
//!   from the v263 build `SD_ORACLE_LIBSYSTEMD` names, and is skipped when
//!   that is unset too.
//! - `SD_ORACLE_CASES`: cases (default 20000).
//! - `SD_ORACLE_SEED`: PRNG seed.
//! - `SD_ORACLE_SKIP=1`: skip.
#![forbid(unsafe_code)]
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

mod common;

use common::{built_oracle, report, Rng};
use sd_unit_file::format_table::{Cell, Table};
use std::ffi::OsString;
use std::io::Write as _;
use std::process::{Command, Stdio};

/// A bug to plant in the reference rendering, to prove the comparison has
/// teeth.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Bug {
    /// Do not uppercase header cells.
    NoHeaderUppercase,
    /// Use two spaces between columns instead of one.
    DoubleSeparator,
    /// Keep trailing padding on the last column.
    PadLastColumn,
    /// Pad short cells on the left (right-align) instead of the right.
    RightAlign,
    /// Off-by-one column width (one space too few).
    NarrowColumns,
    /// Emit a carriage return instead of a newline at end of row.
    CrLineEnd,
    /// Ignore `align_percent` entirely and always left-align.
    IgnoreAlign,
    /// Mis-split the padding: round the left share up instead of down
    /// (`ceil` instead of `floor`), so centre/odd splits land wrong.
    MisSplitCenter,
    /// Ignore the target width entirely: always size as if unconstrained.
    IgnoreWidth,
    /// When compressing, misdistribute the surplus — dump it all on the last
    /// column and starve the rest to their minimum.
    WrongShrink,
    /// Ellipsize at the wrong position (start instead of end).
    EllipsisWrongPos,
    /// Ellipsize by truncating raw bytes (splitting multibyte characters and
    /// counting bytes, not console cells) instead of UTF-8/width-safe.
    ByteSplit,
}

const BUGS: &[Bug] = &[
    Bug::NoHeaderUppercase,
    Bug::DoubleSeparator,
    Bug::PadLastColumn,
    Bug::RightAlign,
    Bug::NarrowColumns,
    Bug::CrLineEnd,
    Bug::IgnoreAlign,
    Bug::MisSplitCenter,
    Bug::IgnoreWidth,
    Bug::WrongShrink,
    Bug::EllipsisWrongPos,
    Bug::ByteSplit,
];

/// One cell, remembered with enough to emit both the oracle wire form and
/// the Rust `Cell`.
#[derive(Clone, Debug)]
enum GenCell {
    Nul,
    Str(Vec<u8>),
    Header(Vec<u8>),
    Int(i32),
    Uint(u32),
    U32(u32),
    U64(u64),
    I64(i64),
}

impl GenCell {
    fn wire(&self, out: &mut Vec<u8>, align: Option<u32>) {
        let (tag, payload): (&str, Vec<u8>) = match self {
            GenCell::Nul => ("nul", Vec::new()),
            GenCell::Str(s) => ("str", s.clone()),
            GenCell::Header(s) => ("hdr", s.clone()),
            GenCell::Int(v) => ("int", v.to_string().into_bytes()),
            GenCell::Uint(v) => ("uint", v.to_string().into_bytes()),
            GenCell::U32(v) => ("u32", v.to_string().into_bytes()),
            GenCell::U64(v) => ("u64", v.to_string().into_bytes()),
            GenCell::I64(v) => ("i64", v.to_string().into_bytes()),
        };
        match align {
            // Third field present => oracle applies table_set_align_percent.
            Some(p) => {
                out.extend_from_slice(format!("cell {tag} {} {p}\n", payload.len()).as_bytes());
            }
            // Omitted => oracle leaves the default/inherited alignment.
            None => out.extend_from_slice(format!("cell {tag} {}\n", payload.len()).as_bytes()),
        }
        out.extend_from_slice(&payload);
        out.push(b'\n');
    }

    fn to_cell(&self) -> Cell {
        match self {
            GenCell::Nul => Cell::Empty,
            GenCell::Str(s) => Cell::Str(s.clone()),
            GenCell::Header(s) => Cell::Header(s.clone()),
            GenCell::Int(v) => Cell::Int(*v),
            GenCell::Uint(v) => Cell::Uint(*v),
            GenCell::U32(v) => Cell::U32(*v),
            GenCell::U64(v) => Cell::U64(*v),
            GenCell::I64(v) => Cell::I64(*v),
        }
    }

    /// The formatted bytes, as the renderer would format the cell (header
    /// cells uppercased).
    fn formatted(&self, no_header_uppercase: bool) -> Vec<u8> {
        match self {
            GenCell::Nul => Vec::new(),
            GenCell::Str(s) => s.clone(),
            GenCell::Header(s) => {
                if no_header_uppercase {
                    s.clone()
                } else {
                    s.iter().map(u8::to_ascii_uppercase).collect()
                }
            }
            GenCell::Int(v) => v.to_string().into_bytes(),
            GenCell::Uint(v) => v.to_string().into_bytes(),
            GenCell::U32(v) => v.to_string().into_bytes(),
            GenCell::U64(v) => v.to_string().into_bytes(),
            GenCell::I64(v) => v.to_string().into_bytes(),
        }
    }
}

/// One generated table.
#[derive(Clone, Debug)]
struct Case {
    n_columns: usize,
    header: bool,
    /// Row-major cells, `n_rows * n_columns` of them; the first row is the
    /// header row.
    cells: Vec<GenCell>,
    /// Parallel to `cells`: `Some(p)` when that cell's `align_percent` is set
    /// explicitly (to `p`), `None` when it keeps the default/inherited one.
    aligns: Vec<Option<u32>>,
    /// The target width passed to `table_set_width()`; 0 is unconstrained.
    width: usize,
}

/// Printable ASCII, excluding whitespace and backslash. Mixed case exercises
/// header uppercasing.
const CHARSET: &[u8] = b"ABCXYZabcxyz0189.:-_/@=";

/// Append one token to `out`: usually a single ASCII byte, but when
/// `multibyte` is set, occasionally a multibyte or wide character, or a tab
/// (console width 8), so that display width differs from byte length.
fn push_token(rng: &mut Rng, out: &mut Vec<u8>, multibyte: bool) {
    if multibyte && rng.below(4) == 0 {
        match rng.below(6) {
            0 => out.extend_from_slice("µ".as_bytes()),  // U+00B5, width 1
            1 => out.extend_from_slice("é".as_bytes()),  // U+00E9, width 1
            2 => out.extend_from_slice("中".as_bytes()), // U+4E2D, wide (2)
            3 => out.extend_from_slice("あ".as_bytes()), // U+3042, wide (2)
            4 => out.push(b'\t'),                        // tab, width 8
            _ => out.extend_from_slice("Ω".as_bytes()),  // U+03A9, width 1
        }
    } else {
        out.push(CHARSET[rng.below(CHARSET.len())]);
    }
}

fn gen_string(rng: &mut Rng, max_len: usize, multibyte: bool) -> Vec<u8> {
    let len = rng.below(max_len + 1);
    let mut out = Vec::new();
    for _ in 0..len {
        push_token(rng, &mut out, multibyte);
    }
    out
}

fn gen_cell(rng: &mut Rng, header_row: bool, multibyte: bool) -> GenCell {
    if header_row {
        // The header row is normally made of header cells; sometimes a
        // plain string, to exercise the non-uppercased path too.
        return if rng.below(5) == 0 {
            GenCell::Str(gen_string(rng, 8, multibyte))
        } else {
            GenCell::Header(gen_string(rng, 8, multibyte))
        };
    }
    match rng.below(9) {
        0 => GenCell::Nul,
        1 => GenCell::Str(gen_string(rng, 10, multibyte)),
        2 => GenCell::Str(gen_string(rng, 10, multibyte)),
        3 => GenCell::Int(rng.next() as i32),
        4 => GenCell::Uint(rng.next() as u32),
        5 => GenCell::U32(rng.next() as u32),
        6 => GenCell::U64(rng.next()),
        7 => GenCell::I64(rng.next() as i64),
        _ => {
            // Small numbers, to get short cells that need padding.
            GenCell::Uint((rng.next() % 1000) as u32)
        }
    }
}

/// An explicit `align_percent` for roughly one cell in three, drawn from the
/// percentages upstream's split rounds differently; the rest keep the
/// default/inherited alignment (`None`).
fn gen_align(rng: &mut Rng) -> Option<u32> {
    if rng.below(3) == 0 {
        const PERCENTS: &[u32] = &[0, 25, 50, 75, 100];
        Some(PERCENTS[rng.below(PERCENTS.len())])
    } else {
        None
    }
}

fn gen_case(rng: &mut Rng) -> Case {
    let n_columns = 1 + rng.below(5); // 1..=5
    let data_rows = rng.below(6); // 0..=5 data rows, plus the header row
    let n_rows = 1 + data_rows;
    let header = rng.below(4) != 0; // header shown 3/4 of the time
    // Multibyte content in roughly half the tables.
    let multibyte = rng.below(2) == 0;
    let mut cells = Vec::with_capacity(n_rows * n_columns);
    let mut aligns = Vec::with_capacity(n_rows * n_columns);
    for row in 0..n_rows {
        for _ in 0..n_columns {
            cells.push(gen_cell(rng, row == 0, multibyte));
            // Every column, header row included, may carry an explicit align.
            aligns.push(gen_align(rng));
        }
    }
    let mut case = Case { n_columns, header, cells, aligns, width: 0 };
    case.width = case.pick_width(rng);
    case
}

impl Case {
    /// The console width of each column's widest considered cell (minimum 1),
    /// matching upstream's per-column requested width.
    fn natural_columns(&self) -> Vec<usize> {
        let n = self.n_columns;
        let start = usize::from(!self.header);
        let mut req = vec![1usize; n];
        for (ri, c) in self.cells.iter().enumerate() {
            if ri / n < start {
                continue;
            }
            let j = ri % n;
            let w = tw_console_width(&c.formatted(false)).max(1);
            if req[j] < w {
                req[j] = w;
            }
        }
        req
    }

    /// Pick a target width across the useful range, from the table's natural
    /// (requested) and minimum totals.
    fn pick_width(&self, rng: &mut Rng) -> usize {
        let n = self.n_columns;
        let sep = n - 1;
        let natural: usize = self.natural_columns().iter().sum::<usize>() + sep;
        let minimum: usize = sep + n; // (n-1) separators + n * minimum(1)
        match rng.below(10) {
            0 | 1 => 0,                       // unconstrained (keep coverage)
            2 | 3 => natural + rng.below(16), // comfortably wide: columns expand
            4 => natural,                     // exactly natural
            5..=7 => {
                // moderate shrink: somewhere in [minimum, natural)
                if natural > minimum {
                    minimum + rng.below(natural - minimum)
                } else {
                    natural
                }
            }
            _ => 1 + rng.below(minimum.max(1)), // very narrow: down to minimums
        }
    }

    fn wire(&self, out: &mut Vec<u8>) {
        let n_rows = self.cells.len() / self.n_columns;
        out.extend_from_slice(
            format!("case {} {} {} {}\n", self.n_columns, self.width, u8::from(self.header), n_rows)
                .as_bytes(),
        );
        for (c, a) in self.cells.iter().zip(&self.aligns) {
            c.wire(out, *a);
        }
    }

    fn table(&self) -> Table {
        let mut t = Table::new(self.n_columns);
        t.set_header(self.header);
        t.set_width(self.width);
        for (c, a) in self.cells.iter().zip(&self.aligns) {
            let idx = t.add_cell(c.to_cell());
            if let Some(p) = a {
                t.set_align_percent(idx, *p);
            }
        }
        t
    }

    /// The resolved `align_percent` of every cell, mirroring upstream's rule:
    /// an explicit value wins; otherwise the cell copies the resolved value
    /// of the cell one row up in the same column (set explicitly or itself
    /// inherited), else `0`. Used only by `render_ref`.
    fn resolved_aligns(&self) -> Vec<u32> {
        let n = self.n_columns;
        let mut out = vec![0u32; self.cells.len()];
        for i in 0..self.cells.len() {
            out[i] = match self.aligns[i] {
                Some(p) => p,
                None => i.checked_sub(n).map(|above| out[above]).unwrap_or(0),
            };
        }
        out
    }

    /// Our production rendering, or a reference rendering with a planted bug.
    fn ours(&self, bug: Option<Bug>) -> Vec<u8> {
        match bug {
            None => self.table().render(),
            Some(b) => self.render_ref(Some(b)),
        }
    }

    /// An independent reference renderer (a faithful reimplementation of
    /// `table_print_full`), optionally with one planted fault. With `None` it
    /// must match the oracle byte for byte; each `Some(bug)` must make at
    /// least one case differ from the oracle.
    fn render_ref(&self, bug: Option<Bug>) -> Vec<u8> {
        let n = self.n_columns;
        let mut out = Vec::new();
        if n == 0 {
            return out;
        }
        let start = usize::from(!self.header);
        let no_upper = bug == Some(Bug::NoHeaderUppercase);
        let rows: Vec<Vec<Vec<u8>>> = self
            .cells
            .chunks_exact(n)
            .map(|r| r.iter().map(|c| c.formatted(no_upper)).collect())
            .collect();
        if start >= rows.len() {
            return out;
        }

        let width = self.ref_widths(&rows, start, bug);
        let aligns = self.resolved_aligns();

        for (ri, frow) in rows.iter().enumerate().skip(start) {
            for (j, f) in frow.iter().enumerate() {
                let mut colw = width[j];
                if bug == Some(Bug::NarrowColumns) && colw > 0 {
                    colw -= 1;
                }
                let l = tw_console_width(f);
                let last = j + 1 == n;

                if j > 0 {
                    out.push(b' ');
                    if bug == Some(Bug::DoubleSeparator) {
                        out.push(b' ');
                    }
                }

                if l > colw {
                    out.extend_from_slice(&ref_ellipsize(f, colw, bug));
                } else if l < colw {
                    let space = colw - l;
                    let mut percent = aligns[ri * n + j];
                    if bug == Some(Bug::IgnoreAlign) {
                        percent = 0;
                    }
                    if bug == Some(Bug::RightAlign) {
                        percent = 100;
                    }
                    let lspace = if bug == Some(Bug::MisSplitCenter) {
                        (space * percent as usize).div_ceil(100)
                    } else {
                        space * percent as usize / 100
                    };
                    let lspace = lspace.min(space);
                    let rspace = space - lspace;
                    let mut aligned = Vec::with_capacity(colw);
                    aligned.resize(lspace, b' ');
                    aligned.extend_from_slice(f);
                    aligned.resize(aligned.len() + rspace, b' ');
                    if last && bug != Some(Bug::PadLastColumn) {
                        while aligned
                            .last()
                            .is_some_and(|b| matches!(b, b' ' | b'\t' | b'\n' | b'\r'))
                        {
                            aligned.pop();
                        }
                    }
                    out.extend_from_slice(&aligned);
                } else {
                    out.extend_from_slice(f);
                }
            }
            out.push(if bug == Some(Bug::CrLineEnd) { b'\r' } else { b'\n' });
        }
        out
    }

    /// The reference per-column widths (a copy of `compute_widths`), with the
    /// width-related planted faults.
    fn ref_widths(&self, rows: &[Vec<Vec<u8>>], start: usize, bug: Option<Bug>) -> Vec<usize> {
        let n = self.n_columns;
        let considered = (rows.len() - start) as u64;
        let mut requested = vec![1usize; n];
        for frow in rows.iter().skip(start) {
            for (j, f) in frow.iter().enumerate() {
                let w = tw_console_width(f).max(1);
                if requested[j] < w {
                    requested[j] = w;
                }
            }
        }
        let weight_each: u64 = 100u64 * considered;
        let sep = n - 1;
        let table_requested: usize = requested.iter().sum::<usize>() + sep;
        let table_minimum: usize = sep + n;
        let weight_sum_total: u64 = weight_each * n as u64;

        // The planted IgnoreWidth fault sizes as if unconstrained.
        let target = if bug == Some(Bug::IgnoreWidth) { 0 } else { self.width };
        let mut effective =
            if target != 0 && target != usize::MAX { target } else { table_requested };
        if effective < table_minimum {
            effective = table_minimum;
        }

        let mut width = vec![0usize; n];
        if effective >= table_requested {
            let mut extra = effective - table_requested;
            let mut weight_sum = weight_sum_total;
            for j in 0..n {
                let reqj = requested[j];
                let wj = if weight_sum == 0 {
                    reqj + extra / (n - j)
                } else {
                    reqj + ((extra as u128) * (weight_each as u128) / (weight_sum as u128)) as usize
                };
                width[j] = wj;
                let delta = wj.saturating_sub(reqj);
                extra = extra.saturating_sub(delta);
                weight_sum = weight_sum.saturating_sub(weight_each);
            }
        } else if bug == Some(Bug::WrongShrink) {
            // Misdistribute: starve every column to its minimum and dump all
            // the surplus on the last column (capped at its request).
            let extra = effective - table_minimum;
            width.iter_mut().for_each(|w| *w = 1);
            let last = n - 1;
            width[last] = (1 + extra).min(requested[last]);
        } else {
            let mut extra = effective - table_minimum;
            let mut weight_sum = weight_sum_total;
            let mut assigned = vec![false; n];
            let mut finalize = false;
            loop {
                let mut restart = false;
                for j in 0..n {
                    if assigned[j] {
                        continue;
                    }
                    let reqj = requested[j];
                    let minj = 1usize;
                    let mut wj = if weight_sum == 0 {
                        minj + extra / (n - j)
                    } else {
                        minj + ((extra as u128) * (weight_each as u128) / (weight_sum as u128))
                            as usize
                    };
                    if wj >= reqj {
                        wj = reqj;
                        restart = true;
                    } else if !finalize {
                        continue;
                    }
                    width[j] = wj;
                    assigned[j] = true;
                    extra = extra.saturating_sub(wj - minj);
                    weight_sum = weight_sum.saturating_sub(weight_each);
                    if restart && !finalize {
                        break;
                    }
                }
                if finalize {
                    break;
                }
                if !restart {
                    finalize = true;
                }
            }
        }
        width
    }
}

// ---------------------------------------------------------------------------
// Test-local console width and ellipsization, an independent mirror of the
// production helpers. Generated content is always valid UTF-8, so these may
// decode with the standard library.

const WIDE_INTERVALS: &[(u32, u32)] = &[
    (0x1100, 0x115F),
    (0x2329, 0x232A),
    (0x2E80, 0x2E99),
    (0x2E9B, 0x2EF3),
    (0x2F00, 0x2FD5),
    (0x2FF0, 0x2FFB),
    (0x3000, 0x303E),
    (0x3041, 0x3096),
    (0x3099, 0x30FF),
    (0x3105, 0x312D),
    (0x3131, 0x318E),
    (0x3190, 0x31BA),
    (0x31C0, 0x31E3),
    (0x31F0, 0x321E),
    (0x3220, 0x3247),
    (0x3250, 0x32FE),
    (0x3300, 0x4DBF),
    (0x4E00, 0xA48C),
    (0xA490, 0xA4C6),
    (0xA960, 0xA97C),
    (0xAC00, 0xD7A3),
    (0xF900, 0xFAFF),
    (0xFE10, 0xFE19),
    (0xFE30, 0xFE52),
    (0xFE54, 0xFE66),
    (0xFE68, 0xFE6B),
    (0xFF01, 0xFF60),
    (0xFFE0, 0xFFE6),
    (0x1B000, 0x1B001),
    (0x1F200, 0x1F202),
    (0x1F210, 0x1F23A),
    (0x1F240, 0x1F248),
    (0x1F250, 0x1F251),
    (0x1F300, 0x1F567),
    (0x20000, 0x2FFFD),
    (0x30000, 0x3FFFD),
];

fn tw_iswide(c: u32) -> bool {
    WIDE_INTERVALS.iter().any(|&(lo, hi)| c >= lo && c <= hi)
}

fn tw_char_width(c: char) -> usize {
    if c == '\t' {
        8
    } else if tw_iswide(c as u32) {
        2
    } else {
        1
    }
}

fn tw_console_width(s: &[u8]) -> usize {
    std::str::from_utf8(s).expect("valid utf8 in test").chars().map(tw_char_width).sum()
}

const ELLIPSIS_UTF8: &[u8] = "…".as_bytes();

/// Ellipsize `f` to `width` cells, with the default position (100) unless a
/// position/byte-split fault is planted.
fn ref_ellipsize(f: &[u8], width: usize, bug: Option<Bug>) -> Vec<u8> {
    match bug {
        Some(Bug::ByteSplit) => {
            // Count bytes, not cells, and cut at a raw byte boundary.
            let cut = width.min(f.len());
            let mut v = f.get(..cut).unwrap_or(f).to_vec();
            v.extend_from_slice(ELLIPSIS_UTF8);
            v
        }
        Some(Bug::EllipsisWrongPos) => ellipsize_mem(f, width, 0),
        _ => ellipsize_mem(f, width, 100),
    }
}

fn ellipsize_mem(s: &[u8], new_length: usize, percent: u32) -> Vec<u8> {
    if new_length == 0 {
        return Vec::new();
    }
    let ascii_no_tab = s.iter().all(|&b| (1..0x80).contains(&b)) && !s.contains(&b'\t');
    if ascii_no_tab {
        return ascii_ellipsize_mem(s, new_length, percent);
    }

    let old_length = s.len();
    let x = (new_length - 1) * percent as usize / 100;

    let mut k = 0usize;
    let mut i = 0usize;
    while i < old_length {
        let (c, r) = tw_next(s.get(i..).unwrap_or(&[])).expect("valid utf8");
        let w = tw_char_width(c);
        if k + w > x {
            break;
        }
        k += w;
        i += r;
    }

    let mut j = old_length;
    let mut t = old_length;
    while t > i && k < new_length {
        let (tt, c) = tw_prev(s, i, t).expect("valid utf8");
        let w = tw_char_width(c);
        if k + w > new_length {
            break;
        }
        k += w;
        j = tt;
        t = tt;
    }

    if i >= j {
        return s.to_vec();
    }

    if k >= new_length {
        if j < old_length {
            let (_c, r) = tw_next(s.get(j..).unwrap_or(&[])).expect("valid utf8");
            j += r;
        } else if i > 0 {
            let (tt, _c) = tw_prev(s, 0, i).expect("valid utf8");
            i = tt;
        }
    }

    let mut out = Vec::new();
    out.extend_from_slice(s.get(..i).unwrap_or(&[]));
    out.extend_from_slice(ELLIPSIS_UTF8);
    out.extend_from_slice(s.get(j..).unwrap_or(&[]));
    out
}

fn ascii_ellipsize_mem(s: &[u8], new_length: usize, percent: u32) -> Vec<u8> {
    let old_length = s.len();
    if old_length <= new_length {
        return s.to_vec();
    }
    match new_length {
        0 => return Vec::new(),
        1 => return ELLIPSIS_UTF8.to_vec(),
        _ => {}
    }
    let need_space = 1usize;
    let x = (((new_length - need_space) * percent as usize + 50) / 100).min(new_length - need_space);
    let suffix_len = new_length - x - need_space;
    let mut out = Vec::new();
    out.extend_from_slice(s.get(..x).unwrap_or(s));
    out.extend_from_slice(ELLIPSIS_UTF8);
    out.extend_from_slice(s.get(old_length - suffix_len..).unwrap_or(&[]));
    out
}

fn tw_next(bytes: &[u8]) -> Option<(char, usize)> {
    let b0 = *bytes.first()?;
    let len = if b0 < 0x80 {
        1
    } else if b0 >> 5 == 0b110 {
        2
    } else if b0 >> 4 == 0b1110 {
        3
    } else if b0 >> 3 == 0b11110 {
        4
    } else {
        return None;
    };
    let s = std::str::from_utf8(bytes.get(..len)?).ok()?;
    let c = s.chars().next()?;
    Some((c, len))
}

fn tw_prev(s: &[u8], start: usize, end: usize) -> Option<(usize, char)> {
    let mut p = end;
    while p > start {
        p -= 1;
        if s.get(p).is_some_and(|&b| b & 0xc0 != 0x80) {
            break;
        }
    }
    let (c, r) = tw_next(s.get(p..end)?)?;
    if p + r != end {
        return None;
    }
    Some((p, c))
}

fn oracle() -> Option<OsString> {
    built_oracle("table-oracle", "SD_ORACLE_TABLE")
}

fn seed() -> u64 {
    std::env::var("SD_ORACLE_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(0x7ab1_e5ee)
}

/// Build the cases, ask the oracle, and return the cases paired with the
/// per-case rendered bytes upstream produced.
fn ask(bin: &OsString, cases: usize, seed: u64) -> (Vec<Case>, Vec<Vec<u8>>) {
    let mut rng = Rng(seed | 1);
    let work: Vec<Case> = (0..cases).map(|_| gen_case(&mut rng)).collect();
    let mut input = Vec::new();
    for c in &work {
        c.wire(&mut input);
    }

    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("cannot run oracle {}: {e}", bin.to_string_lossy()));
    let mut stdin = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || stdin.write_all(&input));
    let out = child.wait_with_output().unwrap();
    let _ = writer.join().unwrap();
    if !out.status.success() {
        panic!("oracle failed ({:?}): {}", out.status, String::from_utf8_lossy(&out.stderr));
    }

    let theirs = parse_frames(&out.stdout, work.len());
    (work, theirs)
}

/// Split the oracle's framed stdout into one byte buffer per case.
fn parse_frames(buf: &[u8], expected: usize) -> Vec<Vec<u8>> {
    let mut frames = Vec::with_capacity(expected);
    let mut pos = 0usize;
    while pos < buf.len() {
        // Read the "#out <len>\n" header line.
        let nl = buf[pos..]
            .iter()
            .position(|&b| b == b'\n')
            .unwrap_or_else(|| panic!("oracle frame header without newline at byte {pos}"));
        let header = std::str::from_utf8(&buf[pos..pos + nl]).expect("non-utf8 frame header");
        let len: usize = header
            .strip_prefix("#out ")
            .unwrap_or_else(|| panic!("bad frame header {header:?}"))
            .parse()
            .unwrap_or_else(|_| panic!("bad frame length in {header:?}"));
        pos += nl + 1;
        assert!(pos + len <= buf.len(), "frame payload runs past end of output");
        frames.push(buf[pos..pos + len].to_vec());
        pos += len;
    }
    assert_eq!(
        frames.len(),
        expected,
        "oracle produced {} frames, expected {expected}",
        frames.len()
    );
    frames
}

#[test]
fn matches_upstream_format_table() {
    let Some(bin) = oracle() else {
        return;
    };
    let cases: usize =
        std::env::var("SD_ORACLE_CASES").ok().and_then(|s| s.parse().ok()).unwrap_or(20_000);
    eprintln!("oracle: {}", bin.to_string_lossy());
    let (work, theirs) = ask(&bin, cases, seed());

    let failures = common::parallel(&work.iter().zip(&theirs).collect::<Vec<_>>(), |(case, theirs)| {
        let ours = case.ours(None);
        if &ours == *theirs {
            None
        } else {
            Some(format!(
                "case cols={} width={} header={} rows={}\n    upstream: {:?}\n    ours:     {:?}",
                case.n_columns,
                case.width,
                case.header,
                case.cells.len() / case.n_columns,
                String::from_utf8_lossy(theirs),
                String::from_utf8_lossy(&ours),
            ))
        }
    });

    report("cases", work.len(), &failures, "upstream format-table.c");
}

#[test]
fn planted_bugs_are_noticed() {
    let Some(bin) = oracle() else {
        return;
    };
    let (work, theirs) = ask(&bin, 5_000, seed() ^ 0x9E37_79B9);

    // The bug-free reference must itself match the oracle, so that each
    // planted bug's differences are attributable to the bug alone.
    let ref_failures = common::parallel(
        &work.iter().zip(&theirs).collect::<Vec<_>>(),
        |(case, theirs)| {
            if &case.render_ref(None) == *theirs {
                None
            } else {
                Some(format!(
                    "reference disagrees with oracle: cols={} width={}\n    upstream: {:?}\n    ref:      {:?}",
                    case.n_columns,
                    case.width,
                    String::from_utf8_lossy(theirs),
                    String::from_utf8_lossy(&case.render_ref(None)),
                ))
            }
        },
    );
    assert!(
        ref_failures.is_empty(),
        "the reference renderer is not faithful ({} cases):\n{}",
        ref_failures.len(),
        ref_failures.iter().take(3).cloned().collect::<Vec<_>>().join("\n")
    );

    for &bug in BUGS {
        let n = work
            .iter()
            .zip(&theirs)
            .filter(|(case, theirs)| &case.ours(Some(bug)) != *theirs)
            .count();
        eprintln!("planted bug {bug:?}: {n} differences");
        assert!(n > 0, "the comparison does not notice the planted bug {bug:?}");
    }
}
