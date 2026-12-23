// SPDX-License-Identifier: LGPL-2.1-or-later
//! Differential test for the table renderer: random simple tables are
//! rendered both by upstream's `src/shared/format-table.c`, linked from a
//! systemd v263 build (`tools/oracle/table-oracle.c`), and by
//! `sd_unit_file::format_table`, and the two renderings must be identical
//! byte for byte.
//!
//! This increment exercises only the width-unconstrained case: every table
//! is printed with width 0 ("as wide as necessary"), so no shrinking,
//! weighting or ellipsization happens. Cells are ASCII strings, header
//! cells, the plain integer types, and empty (NULL-data) cells. ASCII keeps
//! display width equal to byte length; wider display semantics are deferred.
//! Each cell either keeps its default/inherited alignment or is given an
//! explicit `align_percent` from {0, 25, 50, 75, 100}, across every column
//! including the last, so both the default-resolution path (including a
//! column inheriting an alignment set one row up) and the explicit
//! `table_set_align_percent()` override are compared against the oracle.
//!
//! `planted_bugs_are_noticed` renders our side with one deliberate change
//! at a time and fails unless each change shows up as a difference, so the
//! comparison cannot be silently vacuous.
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

/// A bug to plant in our rendering, to prove the comparison has teeth.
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
}

/// Printable ASCII, excluding whitespace and backslash, so that a cell's
/// display width equals its byte length and nothing is stripped as
/// trailing whitespace. Mixed case exercises header uppercasing.
const CHARSET: &[u8] = b"ABCXYZabcxyz0189.:-_/@=";

fn gen_string(rng: &mut Rng, max_len: usize) -> Vec<u8> {
    let len = rng.below(max_len + 1);
    (0..len).map(|_| CHARSET[rng.below(CHARSET.len())]).collect()
}

fn gen_cell(rng: &mut Rng, header_row: bool) -> GenCell {
    if header_row {
        // The header row is normally made of header cells; sometimes a
        // plain string, to exercise the non-uppercased path too.
        return if rng.below(5) == 0 {
            GenCell::Str(gen_string(rng, 8))
        } else {
            GenCell::Header(gen_string(rng, 8))
        };
    }
    match rng.below(9) {
        0 => GenCell::Nul,
        1 => GenCell::Str(gen_string(rng, 10)),
        2 => GenCell::Str(gen_string(rng, 10)),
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
    let mut cells = Vec::with_capacity(n_rows * n_columns);
    let mut aligns = Vec::with_capacity(n_rows * n_columns);
    for row in 0..n_rows {
        for _ in 0..n_columns {
            cells.push(gen_cell(rng, row == 0));
            // Every column, header row included, may carry an explicit align.
            aligns.push(gen_align(rng));
        }
    }
    Case { n_columns, header, cells, aligns }
}

impl Case {
    fn wire(&self, out: &mut Vec<u8>) {
        let n_rows = self.cells.len() / self.n_columns;
        out.extend_from_slice(
            format!("case {} 0 {} {}\n", self.n_columns, u8::from(self.header), n_rows).as_bytes(),
        );
        for (c, a) in self.cells.iter().zip(&self.aligns) {
            c.wire(out, *a);
        }
    }

    fn table(&self) -> Table {
        let mut t = Table::new(self.n_columns);
        t.set_header(self.header);
        t.set_width(0);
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
    /// inherited), else `0`. Used only by `render_buggy`.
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

    /// Our rendering, optionally with a planted bug.
    fn ours(&self, bug: Option<Bug>) -> Vec<u8> {
        match bug {
            None => self.table().render(),
            Some(b) => self.render_buggy(b),
        }
    }

    /// A deliberately wrong reimplementation used only to prove the planted
    /// bugs are caught. Mirrors the real renderer but injects one fault.
    fn render_buggy(&self, bug: Bug) -> Vec<u8> {
        let n = self.n_columns;
        let mut out = Vec::new();
        if n == 0 {
            return out;
        }
        let rows: Vec<&[GenCell]> = self.cells.chunks_exact(n).collect();
        let start = usize::from(!self.header);

        let fmt = |c: &GenCell| -> Vec<u8> {
            match c {
                GenCell::Nul => Vec::new(),
                GenCell::Str(s) => s.clone(),
                GenCell::Header(s) => {
                    if bug == Bug::NoHeaderUppercase {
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
        };

        let aligns = self.resolved_aligns();
        let formatted: Vec<Vec<Vec<u8>>> =
            rows.iter().map(|r| r.iter().map(&fmt).collect()).collect();
        let mut width = vec![1usize; n];
        for frow in formatted.iter().skip(start) {
            for (j, f) in frow.iter().enumerate() {
                let w = f.len().max(1);
                if width[j] < w {
                    width[j] = w;
                }
            }
        }
        for (ri, frow) in formatted.iter().enumerate().skip(start) {
            for (j, f) in frow.iter().enumerate() {
                let mut colw = width[j];
                if bug == Bug::NarrowColumns && colw > 0 {
                    colw -= 1;
                }
                let l = f.len();
                if j > 0 {
                    out.push(b' ');
                    if bug == Bug::DoubleSeparator {
                        out.push(b' ');
                    }
                }
                let last = j + 1 == n;
                if l < colw {
                    let space = colw - l;
                    // Resolved alignment for this cell, with the align-faults
                    // injected here.
                    let mut percent = aligns[ri * n + j];
                    if bug == Bug::IgnoreAlign {
                        percent = 0; // always left
                    }
                    if bug == Bug::RightAlign {
                        percent = 100; // always right
                    }
                    let lspace = if bug == Bug::MisSplitCenter {
                        // ceil instead of floor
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
                    if last && bug != Bug::PadLastColumn {
                        while aligned.last().is_some_and(|b| matches!(b, b' ' | b'\t' | b'\n' | b'\r')) {
                            aligned.pop();
                        }
                    }
                    out.extend_from_slice(&aligned);
                } else {
                    out.extend_from_slice(f);
                }
            }
            out.push(if bug == Bug::CrLineEnd { b'\r' } else { b'\n' });
        }
        out
    }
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
        panic!(
            "oracle failed ({:?}): {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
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
        let nl = buf[pos..].iter().position(|&b| b == b'\n').unwrap_or_else(|| {
            panic!("oracle frame header without newline at byte {pos}")
        });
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
    assert_eq!(frames.len(), expected, "oracle produced {} frames, expected {expected}", frames.len());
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

    let failures = common::parallel(
        &work.iter().zip(&theirs).collect::<Vec<_>>(),
        |(case, theirs)| {
            let ours = case.ours(None);
            if &ours == *theirs {
                None
            } else {
                Some(format!(
                    "case cols={} header={} rows={}\n    upstream: {:?}\n    ours:     {:?}",
                    case.n_columns,
                    case.header,
                    case.cells.len() / case.n_columns,
                    String::from_utf8_lossy(theirs),
                    String::from_utf8_lossy(&ours),
                ))
            }
        },
    );

    report("cases", work.len(), &failures, "upstream format-table.c");
}

#[test]
fn planted_bugs_are_noticed() {
    let Some(bin) = oracle() else {
        return;
    };
    let (work, theirs) = ask(&bin, 5_000, seed() ^ 0x9E37_79B9);
    for &bug in BUGS {
        let n = work.iter().zip(&theirs).filter(|(case, theirs)| &case.ours(Some(bug)) != *theirs).count();
        eprintln!("planted bug {bug:?}: {n} differences");
        assert!(n > 0, "the comparison does not notice the planted bug {bug:?}");
    }
}
