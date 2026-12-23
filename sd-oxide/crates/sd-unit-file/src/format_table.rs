// SPDX-License-Identifier: LGPL-2.1-or-later
//! A port of the `Table` of upstream `src/shared/format-table.c`: the
//! tabular output that `systemctl` and `systemd-analyze` print.
//!
//! This is a first increment. It covers only what is needed to render a
//! table at **unconstrained width** — i.e. when the table is formatted as
//! wide as it wants to be (upstream's `width == 0` case), so no shrinking,
//! weighting or ellipsization ever happens. For that case the output
//! matches systemd v263 byte for byte (see `tests/format_table_differential.rs`).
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
//!   - honouring a target width: width weighting, shrinking/expanding to a
//!     set width, and ellipsization. [`Table::set_width`] stores the value
//!     but only width `0` (unconstrained) renders correctly.
//!   - minimum/maximum per-column widths beyond the implicit minimum of 1.
//!   - combining-character display width: a cell's display width is
//!     upstream's `utf8_console_width()` (tab 8, East-Asian-wide 2, every
//!     other character 1; see [`display_width`]), which, like upstream,
//!     does not yet give combining characters a width of 0.
//!   - colour, underline and clickable-URL cosmetics.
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

    /// Set the target width. Mirrors `table_set_width()`. Only width `0`
    /// (format as wide as necessary) is honoured in this increment; any
    /// other value is stored but not yet acted on (shrinking/expanding is
    /// deferred).
    ///
    // port: src/shared/format-table.c table_set_width partial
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

    /// Render the table to bytes, mirroring `table_print_full()` for the
    /// unconstrained-width case. Equivalent to upstream's `table_format()`
    /// (which renders to a memory stream) with colour/underline/URL off.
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

        // Per-column width: the widest cell, with an implicit minimum of 1
        // (upstream's default per-cell `minimum_width`).
        let mut width = vec![1usize; n];
        for frow in formatted.iter().skip(start) {
            for (j, f) in frow.iter().enumerate() {
                let w = display_width(f).max(1);
                if let Some(cw) = width.get_mut(j) {
                    if *cw < w {
                        *cw = w;
                    }
                }
            }
        }

        // Emit each row.
        for (ri, frow) in formatted.iter().enumerate().skip(start) {
            for (j, f) in frow.iter().enumerate() {
                let colw = width.get(j).copied().unwrap_or(0);
                let l = display_width(f);
                let last = j + 1 == n;

                if j > 0 {
                    out.push(b' '); // column separator left of the cell
                }

                if l < colw {
                    // Pad to the column width per this cell's align_percent,
                    // exactly as upstream's `align_string_mem()`:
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
                    // Already at (or over) the column width: write verbatim.
                    out.extend_from_slice(f);
                }
            }
            out.push(b'\n');
        }

        out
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

/// The display width of a formatted cell, mirroring upstream's
/// `utf8_console_width()` (`src/basic/utf8.c`): the sum of each character's
/// console width, where a tab is 8, a character in the East-Asian-wide
/// ranges ([`unichar_iswide`]) is 2, and every other is 1. Combining
/// characters are not detected (upstream's own TODO), so their width is 1
/// too. For ASCII this is the byte length, as before. Bytes that are not
/// valid UTF-8 are counted one column each; upstream instead gives the whole
/// string the width `SIZE_MAX`, but these tables are only ever built from
/// valid UTF-8, so that path is not reproduced.
///
// port: src/basic/utf8.c utf8_console_width partial
// port: src/basic/utf8.c unichar_console_width partial
fn display_width(s: &[u8]) -> usize {
    let mut n = 0usize;
    let mut rest = s;
    while let Some(&b) = rest.first() {
        // Decode one UTF-8 scalar value. A valid byte sequence of length
        // 1..=4 at the front is one character; anything else counts as a
        // single column and advances one byte.
        let len = utf8_len(b);
        if let Ok(text) = core::str::from_utf8(rest.get(..len).unwrap_or(&[])) {
            if let Some(c) = text.chars().next() {
                n = n.saturating_add(char_console_width(c));
                rest = rest.get(len..).unwrap_or(&[]);
                continue;
            }
        }
        n = n.saturating_add(1);
        rest = rest.get(1..).unwrap_or(&[]);
    }
    n
}

/// The length in bytes of the UTF-8 sequence that a leading byte begins, per
/// `utf8_skip_data` in `src/basic/gunicode.c` (`1` for a continuation or
/// invalid byte, so a malformed sequence advances one byte at a time).
fn utf8_len(b: u8) -> usize {
    match b {
        0x00..=0x7f => 1,
        0xc0..=0xdf => 2,
        0xe0..=0xef => 3,
        0xf0..=0xf7 => 4,
        _ => 1,
    }
}

/// `unichar_console_width()`: a tab is 8 columns, a wide character 2, every
/// other character 1.
fn char_console_width(c: char) -> usize {
    if c == '\t' {
        8
    } else if unichar_iswide(c as u32) {
        2
    } else {
        1
    }
}

/// `unichar_iswide()` of `src/basic/gunicode.c`: whether a character is
/// typically drawn in a double-width cell. The ranges are copied verbatim
/// from upstream (generated from the Unicode Character Database, last
/// updated there for Unicode 6.0).
///
// port: src/basic/gunicode.c unichar_iswide
fn unichar_iswide(c: u32) -> bool {
    /// The East-Asian-wide ranges, inclusive, in ascending order.
    const WIDE: &[(u32, u32)] = &[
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
    WIDE.iter().any(|&(start, end)| start <= c && c <= end)
}

/// Upstream `WHITESPACE` is `" \t\n\r"`.
fn is_whitespace(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r')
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
    fn console_width_counts_characters_not_bytes() {
        // The μ (GREEK SMALL LETTER MU, 2 bytes) is one console column, so a
        // right-aligned vertical table pads "μs:" to the same visible width
        // as the ASCII field names. This is the timespan-verb case.
        assert_eq!(display_width("μs:".as_bytes()), 3);
        assert_eq!(display_width(b"Original:"), 9);
        let mut t = Table::new(2);
        t.add_cell(Cell::header("key"));
        let k = t.cells.len() - 1;
        t.set_align_percent(k, 100);
        t.add_cell(Cell::header("value"));
        t.set_header(false);
        t.add_row([Cell::str("Original:"), Cell::str("1h")]);
        t.add_row([Cell::str("μs:".as_bytes()), Cell::str("3600000000")]);
        assert_eq!(render_str(&t), "Original: 1h\n      μs: 3600000000\n");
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
