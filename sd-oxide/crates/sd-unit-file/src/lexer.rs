// SPDX-License-Identifier: LGPL-2.1-or-later
//! Unit file lexer.
//!
//! A port of `config_parse()` and `parse_line()` from systemd v263's
//! `src/shared/conf-parser.c`, plus `read_line_full()` from
//! `src/basic/fileio.c`. Where the two disagree with the documentation, this
//! follows the code. Comments name the upstream behavior being reproduced.

use std::fmt;

/// `LONG_LINE_MAX` in `src/basic/fileio.h`.
pub const LONG_LINE_MAX: usize = 1024 * 1024;

const UTF8_BOM: &[u8] = b"\xef\xbb\xbf";

/// Which section names the lexer accepts.
#[derive(Debug, Clone, Copy)]
pub enum Sections<'a> {
    /// Accept every section. Upstream passes `sections == NULL` for this; an
    /// assignment before the first section header is then kept, with an empty
    /// section name.
    Any,
    /// Accept only these sections, as upstream does for unit files. A list
    /// item starting with `-` names a section that is ignored without a
    /// warning.
    Known(&'a [&'a str]),
}

/// One `key=value` assignment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    pub section: String,
    pub key: String,
    pub value: String,
    /// Line upstream reports for this assignment. For a continued line this
    /// is the *last* physical line, not the first.
    pub line: u32,
    /// Line of the section header this assignment belongs to, 0 if none.
    pub section_line: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Level {
    Error,
    Warning,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DiagnosticKind {
    /// A logical line is not valid UTF-8 by upstream's rules. Fatal.
    InvalidUtf8,
    /// Line starts with `[` but does not end with `]`. Fatal.
    InvalidSectionHeader(String),
    /// Section name is empty or has control characters, quotes, backslashes
    /// or glob characters. Fatal.
    UnsafeSectionName(String),
    /// Section is not in the known list. Its assignments are dropped.
    UnknownSection(String),
    AssignmentOutsideSection,
    MissingEquals,
    MissingKey,
    /// A physical line reached `LONG_LINE_MAX`. Fatal.
    LineTooLong,
    /// A continued line grew past `LONG_LINE_MAX`. Fatal.
    ContinuationTooLong,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub line: u32,
    pub level: Level,
    pub kind: DiagnosticKind,
}

impl fmt::Display for Diagnostic {
    /// Upstream's message text for the same condition.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            DiagnosticKind::InvalidUtf8 => {
                write!(f, "String is not UTF-8 clean, ignoring assignment")
            }
            DiagnosticKind::InvalidSectionHeader(l) => write!(f, "Invalid section header '{l}'"),
            DiagnosticKind::UnsafeSectionName(l) => write!(f, "Section header invalid '{l}'"),
            DiagnosticKind::UnknownSection(n) => write!(f, "Unknown section '{n}'. Ignoring."),
            DiagnosticKind::AssignmentOutsideSection => {
                write!(f, "Assignment outside of section. Ignoring.")
            }
            DiagnosticKind::MissingEquals => write!(f, "Missing '=', ignoring line."),
            DiagnosticKind::MissingKey => {
                write!(f, "Missing key name before '=', ignoring line.")
            }
            DiagnosticKind::LineTooLong => write!(f, "Line too long"),
            DiagnosticKind::ContinuationTooLong => write!(f, "Continuation line too long"),
        }
    }
}

/// Result of lexing one file.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Lexed {
    pub entries: Vec<Entry>,
    /// Non-fatal diagnostics, in file order.
    pub diagnostics: Vec<Diagnostic>,
    /// Set when upstream would abort parsing the file. Entries seen before
    /// this point stand, because upstream has already applied them.
    pub fatal: Option<Diagnostic>,
}

/// Lex the contents of one unit file or drop-in.
pub fn lex(input: &[u8], sections: Sections<'_>) -> Lexed {
    let mut st = State {
        sections,
        out: Lexed::default(),
        section: None,
        section_line: 0,
        section_ignored: false,
    };
    if let Err(fatal) = st.run(input) {
        st.out.fatal = Some(fatal);
    }
    st.out
}

struct State<'a> {
    sections: Sections<'a>,
    out: Lexed,
    section: Option<String>,
    section_line: u32,
    section_ignored: bool,
}

fn fatal(line: u32, level: Level, kind: DiagnosticKind) -> Diagnostic {
    Diagnostic { line, level, kind }
}

impl State<'_> {
    /// `config_parse()`.
    fn run(&mut self, input: &[u8]) -> Result<(), Diagnostic> {
        let mut reader = LineReader { input, pos: 0 };
        let mut line: u32 = 0;
        let mut bom_seen = false;
        let mut continuation: Option<Vec<u8>> = None;

        loop {
            let buf = match reader.read_line(LONG_LINE_MAX) {
                Ok(Some(buf)) => buf,
                Ok(None) => break,
                Err(()) => return Err(fatal(line, Level::Error, DiagnosticKind::LineTooLong)),
            };
            line = line.saturating_add(1);

            // A comment line is dropped before anything else looks at it, so
            // it neither ends nor joins a continuation.
            if let Some(first) = skip_leading(&buf, WHITESPACE).first() {
                if COMMENTS.contains(first) {
                    continue;
                }
            }

            // The BOM is stripped from the first line that starts with one,
            // which is not necessarily the first line of the file.
            let mut l: &[u8] = &buf;
            if !bom_seen {
                if let Some(rest) = l.strip_prefix(UTF8_BOM) {
                    l = rest;
                    bom_seen = true;
                }
            }

            let mut p = match continuation.take() {
                Some(mut c) => {
                    if c.len().saturating_add(l.len()) > LONG_LINE_MAX {
                        return Err(fatal(
                            line,
                            Level::Error,
                            DiagnosticKind::ContinuationTooLong,
                        ));
                    }
                    c.extend_from_slice(l);
                    c
                }
                None => l.to_vec(),
            };

            // A line continues when it ends in an unescaped backslash. The
            // backslash becomes a space; the newline is dropped.
            let mut escaped = false;
            for &b in &p {
                if escaped {
                    escaped = false;
                } else if b == b'\\' {
                    escaped = true;
                }
            }
            if escaped {
                if let Some(last) = p.last_mut() {
                    *last = b' ';
                }
                continuation = Some(p);
                continue;
            }

            self.parse_line(line, &p)?;
        }

        // File ended inside a continuation. Upstream parses what it has and
        // bumps the line number once more.
        if let Some(c) = continuation {
            self.parse_line(line.saturating_add(1), &c)?;
        }
        Ok(())
    }

    /// `parse_line()`: one logical line.
    fn parse_line(&mut self, line: u32, raw: &[u8]) -> Result<(), Diagnostic> {
        let l = strstrip(raw);
        if l.is_empty() {
            return Ok(());
        }

        // log_syntax_invalid_utf8() returns -EINVAL, which config_parse()
        // treats as fatal even though the message says "ignoring".
        let Some(l) = utf8_is_valid(l) else {
            return Err(fatal(line, Level::Warning, DiagnosticKind::InvalidUtf8));
        };

        if let Some(rest) = l.strip_prefix('[') {
            let Some(name) = rest.strip_suffix(']') else {
                return Err(fatal(
                    line,
                    Level::Error,
                    DiagnosticKind::InvalidSectionHeader(l.to_owned()),
                ));
            };
            if !string_is_safe(name) {
                return Err(fatal(
                    line,
                    Level::Error,
                    DiagnosticKind::UnsafeSectionName(l.to_owned()),
                ));
            }

            let known = match self.sections {
                Sections::Any => true,
                Sections::Known(list) => list.contains(&name),
            };
            if known {
                self.section = Some(name.to_owned());
                self.section_line = line;
                self.section_ignored = false;
            } else {
                let silent = name.starts_with("X-")
                    || match self.sections {
                        Sections::Any => false,
                        Sections::Known(list) => {
                            list.iter().any(|t| t.strip_prefix('-') == Some(name))
                        }
                    };
                if !silent {
                    self.out.diagnostics.push(Diagnostic {
                        line,
                        level: Level::Warning,
                        kind: DiagnosticKind::UnknownSection(name.to_owned()),
                    });
                }
                self.section = None;
                self.section_line = 0;
                self.section_ignored = true;
            }
            return Ok(());
        }

        if matches!(self.sections, Sections::Known(_)) && self.section.is_none() {
            if !self.section_ignored {
                self.warn(line, DiagnosticKind::AssignmentOutsideSection);
            }
            return Ok(());
        }

        let Some((key, value)) = l.split_once('=') else {
            self.warn(line, DiagnosticKind::MissingEquals);
            return Ok(());
        };
        if key.is_empty() {
            self.warn(line, DiagnosticKind::MissingKey);
            return Ok(());
        }

        self.out.entries.push(Entry {
            section: self.section.clone().unwrap_or_default(),
            key: strstrip_str(key).to_owned(),
            value: strstrip_str(value).to_owned(),
            line,
            section_line: self.section_line,
        });
        Ok(())
    }

    fn warn(&mut self, line: u32, kind: DiagnosticKind) {
        self.out.diagnostics.push(Diagnostic {
            line,
            level: Level::Warning,
            kind,
        });
    }
}

/// `WHITESPACE` in `src/fundamental/string-util.h`.
const WHITESPACE: &[u8] = b" \t\n\r";
/// `COMMENTS`.
const COMMENTS: &[u8] = b"#;";

fn skip_leading<'a>(mut s: &'a [u8], set: &[u8]) -> &'a [u8] {
    while let Some((first, rest)) = s.split_first() {
        if !set.contains(first) {
            break;
        }
        s = rest;
    }
    s
}

fn strstrip(s: &[u8]) -> &[u8] {
    let mut s = skip_leading(s, WHITESPACE);
    while let Some((last, rest)) = s.split_last() {
        if !WHITESPACE.contains(last) {
            break;
        }
        s = rest;
    }
    s
}

fn strstrip_str(s: &str) -> &str {
    s.trim_matches(|c| matches!(c, ' ' | '\t' | '\n' | '\r'))
}

/// `utf8_is_valid()`. Stricter than Rust's `str`: upstream also rejects the
/// Unicode noncharacters U+FDD0..U+FDEF and every U+xxFFFE / U+xxFFFF.
/// Everything else upstream rejects (surrogates, overlong forms, 5 and 6 byte
/// forms, values past U+10FFFF) is already invalid for `str`.
pub(crate) fn utf8_is_valid(s: &[u8]) -> Option<&str> {
    let s = std::str::from_utf8(s).ok()?;
    let bad = s.chars().any(|c| {
        let c = c as u32;
        (0xFDD0..=0xFDEF).contains(&c) || (c & 0xFFFE) == 0xFFFE
    });
    if bad {
        None
    } else {
        Some(s)
    }
}

/// `string_is_safe(p, 0)`: non-empty, no control characters, no backslash,
/// no quotes, no glob characters.
fn string_is_safe(s: &str) -> bool {
    !s.is_empty()
        && !s
            .bytes()
            .any(|b| b < b' ' || b == 0x7f || matches!(b, b'\\' | b'"' | b'\'' | b'*' | b'?' | b'['))
}

/// `read_line_full()`: `\n`, `\r` and NUL all end a line, alone or in the
/// combinations `\r\n`, `\n\r`, and any of those followed by one NUL.
struct LineReader<'a> {
    input: &'a [u8],
    pos: usize,
}

const EOL_ZERO: u8 = 1;
const EOL_TEN: u8 = 2;
const EOL_THIRTEEN: u8 = 4;

impl LineReader<'_> {
    /// `Ok(None)` at end of input, `Err(())` when the line is too long.
    fn read_line(&mut self, limit: usize) -> Result<Option<Vec<u8>>, ()> {
        let mut buf = Vec::new();
        let mut count = 0usize;
        let mut previous_eol = 0u8;

        loop {
            // Checked before each read, so a line of exactly `limit` bytes
            // is already too long.
            if buf.len() >= limit {
                return Err(());
            }
            let Some(&c) = self.input.get(self.pos) else {
                break;
            };
            let eol = match c {
                b'\n' => EOL_TEN,
                b'\r' => EOL_THIRTEEN,
                0 => EOL_ZERO,
                _ => 0,
            };
            if previous_eol & EOL_ZERO != 0
                || (eol == 0 && previous_eol != 0)
                || (eol != 0 && previous_eol & eol != 0)
            {
                break;
            }
            self.pos += 1;
            count += 1;
            if eol != 0 {
                previous_eol |= eol;
            } else {
                buf.push(c);
            }
        }

        Ok(if count == 0 { None } else { Some(buf) })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const UNIT: Sections<'static> = Sections::Known(&["Unit", "Service", "Install"]);

    fn kv(l: &Lexed) -> Vec<(&str, &str, &str, u32)> {
        l.entries
            .iter()
            .map(|e| (e.section.as_str(), e.key.as_str(), e.value.as_str(), e.line))
            .collect()
    }

    #[test]
    fn basic() {
        let l = lex(b"[Unit]\nDescription = hello  \n\n[Service]\nExecStart=/bin/true\n", UNIT);
        assert_eq!(
            kv(&l),
            vec![("Unit", "Description", "hello", 2), ("Service", "ExecStart", "/bin/true", 5)]
        );
        assert!(l.diagnostics.is_empty() && l.fatal.is_none());
    }

    #[test]
    fn continuation_reports_last_line_and_joins_with_space() {
        let l = lex(b"[Service]\nExecStart=/bin/a \\\n  b \\\n# comment\n  c\n", UNIT);
        assert_eq!(kv(&l), vec![("Service", "ExecStart", "/bin/a    b    c", 5)]);
    }

    #[test]
    fn blank_line_ends_continuation() {
        let l = lex(b"[Service]\nA=1 \\\n\nB=2\n", UNIT);
        assert_eq!(kv(&l), vec![("Service", "A", "1", 3), ("Service", "B", "2", 4)]);
    }

    #[test]
    fn double_backslash_is_not_a_continuation() {
        let l = lex(b"[Service]\nA=1\\\\\nB=2\n", UNIT);
        assert_eq!(kv(&l), vec![("Service", "A", "1\\\\", 2), ("Service", "B", "2", 3)]);
    }

    #[test]
    fn continuation_at_eof_bumps_line() {
        let l = lex(b"[Service]\nA=1\\", UNIT);
        assert_eq!(kv(&l), vec![("Service", "A", "1", 3)]);
    }

    #[test]
    fn comment_after_value_is_not_a_comment() {
        let l = lex(b"[Unit]\nA=1 # x\n  ; real comment\n", UNIT);
        assert_eq!(kv(&l), vec![("Unit", "A", "1 # x", 2)]);
    }

    #[test]
    fn line_endings() {
        let l = lex(b"[Unit]\r\nA=1\rB=2\0C=3\n\rD=4", UNIT);
        assert_eq!(
            kv(&l),
            vec![("Unit", "A", "1", 2), ("Unit", "B", "2", 3), ("Unit", "C", "3", 4), ("Unit", "D", "4", 5)]
        );
    }

    #[test]
    fn unknown_and_extension_sections() {
        let l = lex(b"A=1\n[Bogus]\nB=2\n[X-Mine]\nC=3\n[Unit]\nD=4\n", UNIT);
        assert_eq!(kv(&l), vec![("Unit", "D", "4", 7)]);
        let kinds: Vec<_> = l.diagnostics.iter().map(|d| (d.line, d.kind.clone())).collect();
        assert_eq!(
            kinds,
            vec![
                (1, DiagnosticKind::AssignmentOutsideSection),
                (2, DiagnosticKind::UnknownSection("Bogus".into())),
            ]
        );
    }

    #[test]
    fn bad_lines() {
        let l = lex(b"[Unit]\nnoequals\n=novalue\nkey with space = v\n", UNIT);
        assert_eq!(kv(&l), vec![("Unit", "key with space", "v", 4)]);
        assert_eq!(l.diagnostics.len(), 2);
    }

    #[test]
    fn fatal_cases_keep_earlier_entries() {
        let l = lex(b"[Unit]\nA=1\n[Unit\nB=2\n", UNIT);
        assert_eq!(kv(&l), vec![("Unit", "A", "1", 2)]);
        assert_eq!(l.fatal.as_ref().map(|d| d.line), Some(3));

        let l = lex(b"[Unit]\nA=\xff\nB=2\n", UNIT);
        assert!(l.entries.is_empty());
        assert_eq!(l.fatal.map(|d| d.kind), Some(DiagnosticKind::InvalidUtf8));

        let l = lex(b"[]\n", UNIT);
        assert!(matches!(l.fatal.map(|d| d.kind), Some(DiagnosticKind::UnsafeSectionName(_))));
    }

    #[test]
    fn bom_on_a_later_line_is_stripped_once() {
        let l = lex(b"[Unit]\n\xef\xbb\xbfA=1\n\xef\xbb\xbfB=2\n", UNIT);
        assert_eq!(kv(&l), vec![("Unit", "A", "1", 2), ("Unit", "\u{feff}B", "2", 3)]);
    }

    #[test]
    fn noncharacters_are_invalid() {
        assert!(utf8_is_valid("a\u{fffe}".as_bytes()).is_none());
        assert!(utf8_is_valid("a\u{fdd0}".as_bytes()).is_none());
        assert!(utf8_is_valid("a\u{feff}\u{10fffd}".as_bytes()).is_some());
    }
}
