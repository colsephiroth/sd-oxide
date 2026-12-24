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
//! exactly as upstream does. Columns are left-aligned (upstream's default
//! `align_percent == 0`), separated by a single space, and the header row
//! is uppercased on display (upstream sets `uppercase` on `TABLE_HEADER`
//! cells). The last column's trailing padding is stripped, as upstream
//! does when no colour, underline or URL is set.
//!
//! Deferred (not implemented here; see the crate's progress notes):
//!   - honouring a target width: width weighting, shrinking/expanding to a
//!     set width, and ellipsization. [`Table::set_width`] stores the value
//!     but only width `0` (unconstrained) renders correctly.
//!   - minimum/maximum per-column widths beyond the implicit minimum of 1.
//!   - true character/grapheme display width: here a cell's display width
//!     is its byte length, which is correct only for printable ASCII.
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
        Table { n_columns, header: true, width: 0, cells: Vec::new() }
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

    /// Append one cell, in row-major order. Mirrors the common
    /// `table_add_cell()` path (the variant that takes no explicit
    /// formatting parameters), restricted to the cell types above.
    ///
    // port: src/shared/format-table.c table_add_cell_full partial
    pub fn add_cell(&mut self, cell: Cell) {
        self.cells.push(cell);
    }

    /// Append a whole row at once. A convenience over [`Table::add_cell`].
    pub fn add_row(&mut self, row: impl IntoIterator<Item = Cell>) {
        for c in row {
            self.cells.push(c);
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
        for frow in formatted.iter().skip(start) {
            for (j, f) in frow.iter().enumerate() {
                let colw = width.get(j).copied().unwrap_or(0);
                let l = display_width(f);
                let last = j + 1 == n;

                if j > 0 {
                    out.push(b' '); // column separator left of the cell
                }

                if last {
                    // Last column: left-align then strip trailing
                    // whitespace (the "no cosmetics" path). When the cell is
                    // already the full width upstream writes it verbatim.
                    if l < colw {
                        let mut aligned = f.clone();
                        aligned.resize(colw, b' ');
                        while aligned.last().is_some_and(|b| is_whitespace(*b)) {
                            aligned.pop();
                        }
                        out.extend_from_slice(&aligned);
                    } else {
                        out.extend_from_slice(f);
                    }
                } else if l < colw {
                    // Left-align: the content, then right-padding to width.
                    out.extend_from_slice(f);
                    out.resize(out.len() + (colw - l), b' ');
                } else {
                    out.extend_from_slice(f);
                }
            }
            out.push(b'\n');
        }

        out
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

/// The display width of a formatted cell. For printable ASCII this is the
/// byte length; true character/grapheme width is deferred.
fn display_width(s: &[u8]) -> usize {
    s.len()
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
    fn integer_formatting() {
        assert_eq!(Table::format_cell(&Cell::Int(-42)), b"-42");
        assert_eq!(Table::format_cell(&Cell::Int(0)), b"0");
        assert_eq!(Table::format_cell(&Cell::Int(i32::MIN)), b"-2147483648");
        assert_eq!(Table::format_cell(&Cell::I64(i64::MIN)), b"-9223372036854775808");
        assert_eq!(Table::format_cell(&Cell::U64(u64::MAX)), b"18446744073709551615");
        assert_eq!(Table::format_cell(&Cell::Header(b"Mixed_Case".to_vec())), b"MIXED_CASE");
    }
}
