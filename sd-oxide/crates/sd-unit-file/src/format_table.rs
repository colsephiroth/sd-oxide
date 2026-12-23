// SPDX-License-Identifier: LGPL-2.1-or-later
//! A port of the `Table` of upstream `src/shared/format-table.c`: the
//! tabular output that `systemctl` and `systemd-analyze` print.
//!
//! This covers rendering a table both at **unconstrained width** (upstream's
//! `width == 0` case, formatted as wide as it wants to be) and at a **target
//! width** set with [`Table::set_width`]. In the width-constrained case the
//! column sizes are computed exactly as `table_print_full()` does: each
//! column's minimum and natural (requested) width is found, and if the
//! natural total does not fit the target the shortfall is distributed across
//! columns by their weight — respecting each column's minimum — with the same
//! iterative redistribution loop upstream uses; cells whose content then
//! exceeds their column are ellipsized with [`ellipsize`]. Display width is a
//! true UTF-8 console width (tab counts as 8 cells, East-Asian wide code
//! points as 2), ported from `utf8_console_width()`. For every case the
//! output matches systemd v263 byte for byte (see
//! `tests/format_table_differential.rs`).
//!
//! Implemented cell types: [`Cell::Empty`], [`Cell::Str`], [`Cell::Header`]
//! and the plain integer types ([`Cell::Int`], [`Cell::Uint`],
//! [`Cell::U32`], [`Cell::U64`], [`Cell::I64`]), each formatted in decimal
//! exactly as upstream does. Cells are padded within their column according
//! to each cell's `align_percent` (0 = left, 100 = right, 50 = centre; see
//! [`Table::set_align_percent`]), separated by a single space, and the header
//! row is uppercased on display (upstream sets `uppercase` on `TABLE_HEADER`
//! cells). The last column's trailing padding is stripped, as upstream does
//! when no colour, underline or URL is set.
//!
//! Alignment default: upstream v263 has **no** per-type alignment default —
//! `table_add_cell_full()` resolves an unspecified `align_percent` to the
//! value of the cell one row up in the same column, or `0` (left) when there
//! is none. So every cell is left-aligned unless a cell above it in the same
//! column was given another alignment (which it then inherits) or its own
//! alignment is set explicitly. This matches the oracle byte for byte,
//! including for the integer types, which are **not** right-aligned by
//! default in v263. (Verified against the running v263 oracle, not just the
//! source; see `tests/format_table_differential.rs`.)
//!
//! Deferred (not implemented here; see the crate's progress notes):
//!   - per-cell minimum/maximum width overrides (`table_set_minimum_width`,
//!     `table_set_maximum_width`) and per-cell weight
//!     (`table_set_weight`): every column uses the implicit minimum of 1,
//!     no maximum, and the default weight. The width algorithm itself is
//!     the full one, so adding these is a matter of plumbing the overrides
//!     through.
//!   - per-cell ellipsize position (`table_set_ellipsize_percent`): the
//!     default of 100 (truncate at the end) is used for every cell.
//!   - "soft" (reflowable) cells (`TABLE_STRV_WRAPPED`), multi-line cells
//!     and the cell-height limit, hence the second sizing pass: no cell
//!     type here is soft, so a single sizing pass is always exact.
//!   - colour, underline and clickable-URL cosmetics (and so the ANSI-aware
//!     branches of `ellipsize_mem`).
//!   - sorting, hiding/reversing/remapping columns, the uppercase/lowercase
//!     toggles beyond the header default, and vertical (field-name) tables.
//!   - the richer cell types (booleans, timestamps, sizes, percent, …) and
//!     the JSON output form (`table_print_json`).

/// Cells carry raw bytes to match upstream's `char*` cells exactly (no
/// UTF-8 assumption is made).
type ByteString = Vec<u8>;

/// A single typed cell. Only the subset this increment renders is present;
/// the richer upstream `TableDataType` variants are deferred.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cell {
    /// An empty cell. Rendered as the ersatz string, which for the default
    /// (and only) ersatz style here is the empty string.
    Empty,
    /// A plain string (`TABLE_STRING`).
    Str(ByteString),
    /// A header cell (`TABLE_HEADER`): uppercased on display.
    Header(ByteString),
    /// A signed C `int` (`TABLE_INT`), formatted as `%i`.
    Int(i32),
    /// An unsigned C `unsigned` (`TABLE_UINT`), formatted as `%u`.
    Uint(u32),
    /// `TABLE_UINT32`, formatted as `%u`.
    U32(u32),
    /// `TABLE_UINT64`, formatted as `%u` (64-bit).
    U64(u64),
    /// `TABLE_INT64`, formatted as `%i` (64-bit).
    I64(i64),
}

impl Cell {
    /// A string cell from anything byte-like.
    pub fn str(s: impl Into<ByteString>) -> Cell {
        Cell::Str(s.into())
    }

    /// A header cell from anything byte-like.
    pub fn header(s: impl Into<ByteString>) -> Cell {
        Cell::Header(s.into())
    }
}

/// The table model: a fixed number of columns and a flat, row-major list of
/// cells. A complete table has a whole number of rows; the first row is the
/// header row.
///
// port: src/shared/format-table.c table_new_raw partial
// port: src/shared/format-table.c table_new_internal partial
#[derive(Clone, Debug)]
pub struct Table {
    n_columns: usize,
    header: bool,
    width: usize,
    cells: Vec<Cell>,
    /// One `align_percent` per cell, parallel to `cells`. Resolved when the
    /// cell is added (see [`Table::add_cell`]) and overridable afterwards
    /// with [`Table::set_align_percent`]. Mirrors `TableData.align_percent`.
    aligns: Vec<u32>,
}

impl Table {
    /// A new table with `n_columns` columns and no rows yet. The header row
    /// is shown by default, and the width is unconstrained (`0`), matching
    /// `table_new_raw()`.
    ///
    /// `n_columns` must be at least 1; a value of 0 yields a table that
    /// renders to nothing.
    #[must_use]
    pub fn new(n_columns: usize) -> Table {
        Table { n_columns, header: true, width: 0, cells: Vec::new(), aligns: Vec::new() }
    }

    /// The number of columns.
    #[must_use]
    pub fn columns(&self) -> usize {
        self.n_columns
    }

    /// Whether the header row is shown. Mirrors `table_set_header()`.
    ///
    // port: src/shared/format-table.c table_set_header tested=format_table_differential
    pub fn set_header(&mut self, show: bool) {
        self.header = show;
    }

    /// Set the target width. Mirrors `table_set_width()`, which simply stores
    /// the value. A width of `0` (and, as upstream treats it on a
    /// non-interactive output, `usize::MAX`) means "format as wide as
    /// necessary"; any other value is the console width the table is sized to,
    /// shrinking or expanding columns to fit (see [`Table::render`]).
    ///
    // port: src/shared/format-table.c table_set_width tested=format_table_differential
    pub fn set_width(&mut self, width: usize) {
        self.width = width;
    }

    /// Append one cell, in row-major order, and return its index (usable as
    /// the `cell` argument to [`Table::set_align_percent`]). Mirrors the
    /// common `table_add_cell()` path (the variant that takes no explicit
    /// formatting parameters), restricted to the cell types above.
    ///
    /// The cell's `align_percent` is resolved exactly as
    /// `table_add_cell_full()` does when none is given: it copies the
    /// `align_percent` of the cell one row up in the same column, or `0`
    /// (left) when there is no such cell. The header-row flag plays no part
    /// in this (upstream inherits regardless of whether the header is shown).
    ///
    // port: src/shared/format-table.c table_add_cell_full partial
    pub fn add_cell(&mut self, cell: Cell) -> usize {
        let idx = self.cells.len();
        // Inherit the alignment of the cell one row up in the same column,
        // else default to 0 (left). `idx - n_columns` is that cell's index.
        let align = idx
            .checked_sub(self.n_columns)
            .and_then(|above| self.aligns.get(above).copied())
            .unwrap_or(0);
        self.cells.push(cell);
        self.aligns.push(align);
        idx
    }

    /// Append a whole row at once. A convenience over [`Table::add_cell`].
    pub fn add_row(&mut self, row: impl IntoIterator<Item = Cell>) {
        for c in row {
            self.add_cell(c);
        }
    }

    /// Override a cell's `align_percent` (0 = left, 100 = right, 50 = centre;
    /// the padding is split `space * percent / 100` on the left, the
    /// remainder on the right). Mirrors `table_set_align_percent()`. Values
    /// above 100 are clamped to 100 (upstream asserts `percent <= 100`; this
    /// crate must not panic). An out-of-range `cell` index is ignored.
    ///
    /// Setting a cell's alignment affects the default inherited by a cell
    /// added *later* one row below it in the same column, just as upstream's
    /// add-then-set ordering does.
    ///
    // port: src/shared/format-table.c table_set_align_percent tested=format_table_differential
    pub fn set_align_percent(&mut self, cell: usize, percent: u32) {
        if let Some(a) = self.aligns.get_mut(cell) {
            *a = percent.min(100);
        }
    }

    /// Format one cell to its textual form before any alignment, mirroring
    /// the relevant branches of `table_data_format()`. Header cells are
    /// uppercased (upstream's `ascii_toupper`, i.e. `a`–`z` only). Integers
    /// are rendered in decimal.
    ///
    // port: src/shared/format-table.c table_data_format partial
    fn format_cell(cell: &Cell) -> ByteString {
        match cell {
            // Default ersatz style (TABLE_ERSATZ_EMPTY) is the empty string.
            Cell::Empty => Vec::new(),
            Cell::Str(s) => s.clone(),
            Cell::Header(s) => s.iter().map(u8::to_ascii_uppercase).collect(),
            Cell::Int(v) => int_bytes(i64::from(*v)),
            Cell::I64(v) => int_bytes(*v),
            Cell::Uint(v) => uint_bytes(u64::from(*v)),
            Cell::U32(v) => uint_bytes(u64::from(*v)),
            Cell::U64(v) => uint_bytes(*v),
        }
    }

    /// Render the table to bytes, mirroring `table_print_full()` (with
    /// colour/underline/URL off, so equivalent to upstream's `table_format()`
    /// rendering to a memory stream). Honours a target width set with
    /// [`Table::set_width`]: columns are sized with upstream's weight-based
    /// shrink/expand algorithm and over-long cells are ellipsized.
    ///
    // port: src/shared/format-table.c table_print_full partial
    // port: src/shared/format-table.c table_format partial
    #[must_use]
    pub fn render(&self) -> ByteString {
        let mut out: ByteString = Vec::new();
        let n = self.n_columns;
        if n == 0 {
            return out;
        }

        // Group the flat cell list into complete rows. An incomplete
        // trailing row (which upstream forbids with an assert) is dropped.
        let rows: Vec<&[Cell]> = self.cells.chunks_exact(n).collect();

        // When the header is hidden, upstream skips row 0 both when sizing
        // columns and when printing.
        let start = usize::from(!self.header);

        // Format every cell once.
        let formatted: Vec<Vec<ByteString>> =
            rows.iter().map(|r| r.iter().map(Self::format_cell).collect()).collect();

        // With no rows to consider (header hidden and only the header row
        // present) upstream prints nothing; its width maths would also run on
        // uninitialised sizes, so bail out here.
        if start >= formatted.len() {
            return out;
        }

        // The per-column computed width, following `table_print_full()`.
        let width = self.compute_widths(&formatted, start);

        // Emit each row.
        for (ri, frow) in formatted.iter().enumerate().skip(start) {
            for (j, f) in frow.iter().enumerate() {
                let colw = width.get(j).copied().unwrap_or(0);
                let l = utf8_console_width(f);
                let last = j + 1 == n;

                if j > 0 {
                    out.push(b' '); // column separator left of the cell
                }

                if l > colw {
                    // The cell is wider than its column: ellipsize it. The
                    // default ellipsize_percent (100: truncate at the end) is
                    // used for every cell, and no line truncation applies, so
                    // this mirrors `ellipsize(field, width[j], 100)`.
                    out.extend_from_slice(&ellipsize(f, colw, 100));
                } else if l < colw {
                    // Field shorter than its column: pad per this cell's
                    // align_percent, exactly as upstream's `align_string_mem()`:
                    //   space  = colw - l
                    //   lspace = space * percent / 100   (integer floor)
                    // lspace spaces on the left, the content, the rest on the
                    // right. For the last column the trailing whitespace is
                    // then stripped (the "no cosmetics" path) — which never
                    // touches left padding sitting before the content.
                    let space = colw - l;
                    let percent = self.cell_align(ri, j);
                    let lspace = space * (percent as usize) / 100;
                    let rspace = space - lspace;

                    let mut aligned = Vec::with_capacity(colw);
                    aligned.resize(lspace, b' ');
                    aligned.extend_from_slice(f);
                    aligned.resize(aligned.len() + rspace, b' ');

                    if last {
                        while aligned.last().is_some_and(|b| is_whitespace(*b)) {
                            aligned.pop();
                        }
                    }
                    out.extend_from_slice(&aligned);
                } else {
                    // Exactly at the column width: write verbatim.
                    out.extend_from_slice(f);
                }
            }
            out.push(b'\n');
        }

        out
    }

    /// Compute each column's display width, mirroring the first (and, since no
    /// cell type here is "soft", only) sizing pass of `table_print_full()`.
    /// `formatted` holds every row's formatted cells; `start` is the first row
    /// to consider (1 when the header is hidden). There is at least one row to
    /// consider (the caller returns early otherwise).
    ///
    /// Every column uses the default per-cell minimum width of 1, no maximum,
    /// and the default weight (`DEFAULT_WEIGHT` = 100 per cell), so a column's
    /// weight is `100 * considered_rows`; the per-cell overrides are deferred.
    fn compute_widths(&self, formatted: &[Vec<ByteString>], start: usize) -> Vec<usize> {
        let n = self.n_columns;
        let considered = formatted.len().saturating_sub(start) as u64;

        // requested[j]: the widest any cell in the column wants to be, each
        // cell's request being its console width clamped up to the minimum 1
        // (`table_data_requested_width_height`). minimum[j] is 1 throughout.
        let mut requested = vec![1usize; n];
        for frow in formatted.iter().skip(start) {
            for (j, f) in frow.iter().enumerate() {
                if let Some(r) = requested.get_mut(j) {
                    let w = utf8_console_width(f).max(1);
                    if *r < w {
                        *r = w;
                    }
                }
            }
        }
        // Every column has the same weight here (all cells default to 100).
        let weight_each: u64 = 100u64.saturating_mul(considered);

        // One space between each of the n columns; plus the per-column sizes.
        let sep = n - 1;
        let table_requested: usize =
            requested.iter().fold(sep, |a, &x| a.saturating_add(x));
        let table_minimum: usize = sep.saturating_add(n); // sep + n * minimum(1)
        let weight_sum_total: u64 = weight_each.saturating_mul(n as u64);

        // The effective table width. `maximum` is unbounded here, so the only
        // clamp is up to the minimum. A target of 0 (or usize::MAX, which is
        // how upstream treats a non-interactive sink) means "as requested".
        let w = self.width;
        let mut effective = if w != 0 && w != usize::MAX { w } else { table_requested };
        if effective < table_minimum {
            effective = table_minimum;
        }

        let mut width = vec![0usize; n];
        if effective >= table_requested {
            // Extra room: give each column what it asked for, then distribute
            // the surplus by weight, left to right.
            let mut extra = effective - table_requested;
            let mut weight_sum = weight_sum_total;
            for j in 0..n {
                let reqj = requested.get(j).copied().unwrap_or(1);
                let wj = if weight_sum == 0 {
                    reqj.saturating_add(extra / (n - j))
                } else {
                    let add = (u128::from(extra as u64) * u128::from(weight_each)
                        / u128::from(weight_sum)) as usize;
                    reqj.saturating_add(add)
                };
                // No maximum clamp; minimum is 1 and reqj >= 1, so wj >= 1.
                if let Some(slot) = width.get_mut(j) {
                    *slot = wj;
                }
                let delta = wj.saturating_sub(reqj);
                // Mirrors upstream's `if (extra > delta) extra -= delta; else extra = 0;`.
                extra = extra.saturating_sub(delta);
                weight_sum = weight_sum.saturating_sub(weight_each);
            }
        } else {
            // Not enough room: give each column its minimum, then distribute
            // what is left by weight, never exceeding what a column requested.
            // A column that would get at least its request is pinned to the
            // request and the pass is restarted, so the freed space reaches
            // the others; once no column is over its request the remaining
            // ones are finalised with their computed share.
            let mut extra = effective - table_minimum;
            let mut weight_sum = weight_sum_total;
            let mut assigned = vec![false; n];
            let mut finalize = false;
            loop {
                let mut restart = false;
                for j in 0..n {
                    if assigned.get(j).copied().unwrap_or(true) {
                        continue;
                    }
                    let reqj = requested.get(j).copied().unwrap_or(1);
                    let minj = 1usize;
                    let mut wj = if weight_sum == 0 {
                        minj.saturating_add(extra / (n - j))
                    } else {
                        let add = (u128::from(extra as u64) * u128::from(weight_each)
                            / u128::from(weight_sum)) as usize;
                        minj.saturating_add(add)
                    };
                    if wj >= reqj {
                        wj = reqj;
                        restart = true;
                    } else if !finalize {
                        continue;
                    }
                    if let Some(slot) = width.get_mut(j) {
                        *slot = wj;
                    }
                    if let Some(a) = assigned.get_mut(j) {
                        *a = true;
                    }
                    extra = extra.saturating_sub(wj.saturating_sub(minj));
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

    /// The resolved `align_percent` of the cell at row `ri`, column `j`
    /// (0 when out of range, which cannot happen for a cell we emit).
    fn cell_align(&self, ri: usize, j: usize) -> u32 {
        ri.checked_mul(self.n_columns)
            .and_then(|base| base.checked_add(j))
            .and_then(|idx| self.aligns.get(idx).copied())
            .unwrap_or(0)
    }
}

/// Decimal text of a signed integer (`%i`).
fn int_bytes(v: i64) -> ByteString {
    let mut s = Vec::new();
    // itoa without a dependency: format into a stack of digits.
    let negative = v < 0;
    // Use the unsigned magnitude to handle i64::MIN safely.
    let mut mag = v.unsigned_abs();
    if mag == 0 {
        s.push(b'0');
    } else {
        let mut digits = [0u8; 20];
        let mut i = digits.len();
        while mag > 0 {
            i -= 1;
            if let Some(d) = digits.get_mut(i) {
                *d = b'0' + (mag % 10) as u8;
            }
            mag /= 10;
        }
        if negative {
            s.push(b'-');
        }
        s.extend_from_slice(digits.get(i..).unwrap_or(&[]));
    }
    s
}

/// Decimal text of an unsigned integer (`%u`).
fn uint_bytes(mut v: u64) -> ByteString {
    let mut s = Vec::new();
    if v == 0 {
        s.push(b'0');
        return s;
    }
    let mut digits = [0u8; 20];
    let mut i = digits.len();
    while v > 0 {
        i -= 1;
        if let Some(d) = digits.get_mut(i) {
            *d = b'0' + (v % 10) as u8;
        }
        v /= 10;
    }
    s.extend_from_slice(digits.get(i..).unwrap_or(&[]));
    s
}

/// Upstream `WHITESPACE` is `" \t\n\r"`.
fn is_whitespace(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r')
}

// ---------------------------------------------------------------------------
// Console display width (ported from src/basic/utf8.c and src/basic/gunicode.c)

/// East-Asian wide code-point ranges, from `unichar_iswide()`'s table (which
/// upstream generates from the Unicode Character Database, last updated for
/// Unicode 6.0). A code point in any of these takes two console cells.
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

/// Whether a code point is typically rendered double width.
///
// port: src/basic/gunicode.c unichar_iswide tested=format_table_differential
fn unichar_iswide(c: u32) -> bool {
    WIDE_INTERVALS.iter().any(|&(lo, hi)| c >= lo && c <= hi)
}

/// The number of console cells a code point occupies. A tab is assumed to be
/// 8 cells; wide code points are 2; everything else (combining characters
/// included, which upstream does not special-case) is 1.
///
// port: src/basic/utf8.c unichar_console_width tested=format_table_differential
fn unichar_console_width(c: u32) -> usize {
    if c == u32::from(b'\t') {
        return 8;
    }
    if unichar_iswide(c) {
        2
    } else {
        1
    }
}

/// Decode and validate the UTF-8 character at the start of `bytes`, returning
/// its code point and byte length, or `None` if `bytes` does not begin with a
/// valid character. Validity (length, overlong forms, surrogates,
/// noncharacters and the obsolete 5/6-byte forms) is decided by the verified
/// `sd_verified::utf8::char_len`, which mirrors `utf8_encoded_valid_unichar`;
/// the code point is then decoded from the bytes it accepted.
///
// port: src/basic/utf8.c utf8_encoded_to_unichar partial
fn next_char(bytes: &[u8]) -> Option<(u32, usize)> {
    let b0 = *bytes.first()?;
    let n = sd_verified::utf8::char_len(bytes, 0);
    let cp = match n {
        1 => u32::from(b0),
        2 => (u32::from(b0 & 0x1f) << 6) | cont(bytes, 1)?,
        3 => (u32::from(b0 & 0x0f) << 12) | (cont(bytes, 1)? << 6) | cont(bytes, 2)?,
        4 => {
            (u32::from(b0 & 0x07) << 18)
                | (cont(bytes, 1)? << 12)
                | (cont(bytes, 2)? << 6)
                | cont(bytes, 3)?
        }
        // char_len only ever accepts 1..=4 bytes; 0 means invalid.
        _ => return None,
    };
    Some((cp, n))
}

/// The low six bits of the continuation byte at `i`, as a `u32`.
fn cont(bytes: &[u8], i: usize) -> Option<u32> {
    bytes.get(i).map(|&b| u32::from(b & 0x3f))
}

/// The approximate width a string takes on a character-cell console, summing
/// each character's [`unichar_console_width`]. Returns [`usize::MAX`] when the
/// string is not valid UTF-8, exactly as `utf8_console_width()` returns
/// `SIZE_MAX` (the differential oracle rejects such a table outright, so this
/// sentinel is never actually formatted).
///
// port: src/basic/utf8.c utf8_console_width tested=format_table_differential
// port: src/basic/utf8.c utf8_char_console_width partial
fn utf8_console_width(s: &[u8]) -> usize {
    let mut n: usize = 0;
    let mut i = 0usize;
    while i < s.len() {
        match next_char(s.get(i..).unwrap_or(&[])) {
            Some((c, len)) => {
                n = n.saturating_add(unichar_console_width(c));
                i += len;
            }
            None => return usize::MAX,
        }
    }
    n
}

// ---------------------------------------------------------------------------
// Ellipsization (ported from src/basic/string-util.c, for a UTF-8 locale and
// with no ANSI sequences, which colour support would add).

/// The Unicode horizontal ellipsis "…" (`GLYPH_ELLIPSIS`), three bytes and one
/// console cell. Upstream's `write_ellipsis()` goes through
/// `glyph_full(GLYPH_ELLIPSIS, force_utf)`, which returns this whenever
/// `force_utf || is_locale_utf8()` holds; the differential oracle pins
/// `SYSTEMD_UTF8=1`, so the ellipsis is always the Unicode one (the ASCII
/// "..." fallback is only reached in a non-UTF-8 locale, which is not a case
/// this renderer targets).
const ELLIPSIS_UTF8: &[u8] = &[0xE2, 0x80, 0xA6];

/// Ellipsize `s` to at most `new_length` console cells, placing the ellipsis
/// at `percent` of the way through. Mirrors `ellipsize()` →
/// `ellipsize_mem(s, strlen(s), new_length, percent)` in a UTF-8 locale.
///
// port: src/basic/string-util.h ellipsize tested=format_table_differential
// port: src/basic/string-util.c ellipsize_mem partial
fn ellipsize(s: &[u8], new_length: usize, percent: u32) -> ByteString {
    if new_length == 0 {
        return Vec::new();
    }
    // Fast path for plain ASCII with no tab (and, implicitly, no ANSI, which
    // this port does not produce). `ascii_is_valid_n` requires bytes in
    // 1..=127; a tab forces the general path (it is 8 cells wide).
    let ascii_no_tab = s.iter().all(|&b| (1..0x80).contains(&b)) && !s.contains(&b'\t');
    if ascii_no_tab {
        return ascii_ellipsize_mem(s, new_length, percent);
    }

    // General (multibyte) path. old_length is s.len() bytes; new_length is in
    // console cells.
    let old_length = s.len();
    let x = (new_length - 1) * percent as usize / 100;

    // Walk forward, keeping a prefix of up to x cells.
    let mut k: usize = 0;
    let mut i: usize = 0;
    while i < old_length {
        let Some((c, r)) = next_char(s.get(i..).unwrap_or(&[])) else {
            return s.to_vec();
        };
        let w = unichar_console_width(c);
        if k + w > x {
            break;
        }
        k += w;
        i += r;
    }

    // Walk backward from the end, keeping a suffix, while the total stays
    // under new_length.
    let mut j: usize = old_length;
    let mut t: usize = old_length;
    while t > i && k < new_length {
        let Some((tt, c)) = find_previous_unichar(s, i, t) else {
            return s.to_vec();
        };
        let w = unichar_console_width(c);
        if k + w > new_length {
            break;
        }
        k += w;
        j = tt;
        t = tt;
    }

    // Nothing to drop in the middle.
    if i >= j {
        return s.to_vec();
    }

    // Make room for the ellipsis: drop one more character from whichever side
    // we have one, so prefix + "…" + suffix fits.
    if k >= new_length {
        if j < old_length {
            if let Some((_c, r)) = next_char(s.get(j..).unwrap_or(&[])) {
                j += r;
            } else {
                return s.to_vec();
            }
        } else if i > 0 {
            if let Some((tt, _c)) = find_previous_unichar(s, 0, i) {
                i = tt;
            } else {
                return s.to_vec();
            }
        }
    }

    let mut out = Vec::with_capacity(i + ELLIPSIS_UTF8.len() + old_length.saturating_sub(j));
    out.extend_from_slice(s.get(..i).unwrap_or(&[]));
    out.extend_from_slice(ELLIPSIS_UTF8);
    out.extend_from_slice(s.get(j..).unwrap_or(&[]));
    out
}

/// The ASCII-fast-path ellipsization (`ascii_ellipsize_mem`) for a UTF-8
/// locale, where bytes and console cells coincide. `new_length` is in cells;
/// the ellipsis "…" is one cell (three bytes), so `need_space` is 1. Prefix
/// of `x` bytes, the three-byte ellipsis, then the suffix — `x + 1 + suffix`
/// cells, exactly `new_length`.
///
// port: src/basic/string-util.c ascii_ellipsize_mem tested=format_table_differential
fn ascii_ellipsize_mem(s: &[u8], new_length: usize, percent: u32) -> ByteString {
    let old_length = s.len();
    if old_length <= new_length {
        return s.to_vec();
    }
    match new_length {
        0 => return Vec::new(),
        1 => return ELLIPSIS_UTF8.to_vec(),
        _ => {}
    }
    let need_space = 1usize; // one cell for "…" in a UTF-8 locale
    let x = (((new_length - need_space) * percent as usize + 50) / 100).min(new_length - need_space);
    let suffix_len = new_length - x - need_space;
    let mut out = Vec::with_capacity(x + ELLIPSIS_UTF8.len() + suffix_len);
    out.extend_from_slice(s.get(..x).unwrap_or(s));
    out.extend_from_slice(ELLIPSIS_UTF8);
    out.extend_from_slice(s.get(old_length - suffix_len..).unwrap_or(&[]));
    out
}

/// Walk back from `end` (exclusive) to the start of the last complete UTF-8
/// character, not below `start`, validate it, and return its start offset and
/// code point — or `None` on a truncated or malformed sequence. `end > start`
/// is required.
///
// port: src/basic/string-util.c find_previous_unichar tested=format_table_differential
fn find_previous_unichar(s: &[u8], start: usize, end: usize) -> Option<(usize, u32)> {
    let mut p = end;
    while p > start {
        p -= 1;
        // A non-continuation byte starts a character.
        if s.get(p).is_some_and(|&b| b & 0xc0 != 0x80) {
            break;
        }
    }
    let (c, r) = next_char(s.get(p..end).unwrap_or(&[]))?;
    if p + r != end {
        return None;
    }
    Some((p, c))
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

    use super::*;

    fn render_str(t: &Table) -> String {
        String::from_utf8(t.render()).expect("ascii output")
    }

    #[test]
    fn example_three_columns() {
        // The same table used to validate the oracle by hand.
        let mut t = Table::new(3);
        t.add_row([Cell::header("name"), Cell::header("age"), Cell::header("city")]);
        t.add_row([Cell::str("Alice"), Cell::U32(30), Cell::str("NY")]);
        t.add_row([Cell::str("Bob"), Cell::Int(100), Cell::str("Boston")]);
        // Headers uppercased; columns padded to their max width; the last
        // column carries no trailing padding.
        assert_eq!(render_str(&t), "NAME  AGE CITY\nAlice 30  NY\nBob   100 Boston\n");
    }

    #[test]
    fn empty_cells_and_hidden_header() {
        let mut t = Table::new(2);
        t.add_row([Cell::header("key"), Cell::header("val")]);
        t.add_row([Cell::str("a"), Cell::Empty]);
        t.add_row([Cell::Empty, Cell::str("z")]);
        assert_eq!(render_str(&t), "KEY VAL\na   \n    z\n");

        // With the header hidden, the first row is skipped from both sizing
        // and output.
        t.set_header(false);
        assert_eq!(render_str(&t), "a \n  z\n");
    }

    #[test]
    fn alignment_and_inheritance() {
        // Default alignment is left (0) for every type, integers included.
        let mut t = Table::new(2);
        t.add_row([Cell::header("AAAAA"), Cell::header("H")]);
        t.add_row([Cell::U32(5), Cell::str("z")]);
        // col0 width 5, "5" width 1 -> left-aligned: "5    ".
        assert_eq!(render_str(&t), "AAAAA H\n5     z\n");

        // Explicit right/centre alignment and the floor split, and that a
        // later default cell inherits the alignment of the cell above it.
        let mut t = Table::new(2);
        t.add_row([Cell::header("AAAAA"), Cell::header("H")]);
        let c = t.add_cell(Cell::str("ab")); // col0, space=3
        t.set_align_percent(c, 50); // lspace = 3*50/100 = 1 -> " ab  "
        t.add_cell(Cell::str("z"));
        t.add_cell(Cell::str("cd")); // col0 default: inherits 50 from above
        t.add_cell(Cell::str("z"));
        assert_eq!(render_str(&t), "AAAAA H\n ab   z\n cd   z\n");

        // Right alignment in the last column keeps its left padding (it is
        // not trailing), while a left-aligned last column is stripped bare.
        // The header row supplies the column width (4).
        let mut t = Table::new(1);
        t.add_cell(Cell::header("wide"));
        let c = t.add_cell(Cell::str("x"));
        t.set_align_percent(c, 100); // "   x", left padding survives the strip
        assert_eq!(render_str(&t), "WIDE\n   x\n");
    }

    #[test]
    fn integer_formatting() {
        assert_eq!(Table::format_cell(&Cell::Int(-42)), b"-42");
        assert_eq!(Table::format_cell(&Cell::Int(0)), b"0");
        assert_eq!(Table::format_cell(&Cell::Int(i32::MIN)), b"-2147483648");
        assert_eq!(Table::format_cell(&Cell::I64(i64::MIN)), b"-9223372036854775808");
        assert_eq!(Table::format_cell(&Cell::U64(u64::MAX)), b"18446744073709551615");
        assert_eq!(Table::format_cell(&Cell::Header(b"Mixed_Case".to_vec())), b"MIXED_CASE");
    }
}
