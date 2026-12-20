// SPDX-License-Identifier: LGPL-2.1-or-later
//! The merged view of a unit: every assignment with the file and line it
//! came from. For now a view is built from a single file; search paths,
//! drop-ins, aliases and masking arrive with file resolution.

use crate::lexer::{lex, Diagnostic, Sections};
use std::io;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourcedEntry {
    pub section: String,
    pub key: String,
    pub value: String,
    pub file: PathBuf,
    pub line: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourcedDiagnostic {
    pub file: PathBuf,
    pub diagnostic: Diagnostic,
    /// Upstream stops reading the file at this diagnostic.
    pub fatal: bool,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct UnitView {
    pub entries: Vec<SourcedEntry>,
    pub diagnostics: Vec<SourcedDiagnostic>,
}

/// Sections upstream accepts for a unit type, from each type's
/// `UnitVTable.sections` in `src/core/`. `suffix` is the type without the
/// dot, for example `service`. `None` for an unknown type.
pub fn sections_for_unit_type(suffix: &str) -> Option<&'static [&'static str]> {
    Some(match suffix {
        "service" => &["Unit", "Service", "Install"],
        "socket" => &["Unit", "Socket", "Install"],
        "target" => &["Unit", "Target", "Install"],
        "device" => &["Unit", "Device", "Install"],
        "mount" => &["Unit", "Mount", "Install"],
        "automount" => &["Unit", "Automount", "Install"],
        "swap" => &["Unit", "Swap", "Install"],
        "timer" => &["Unit", "Timer", "Install"],
        "path" => &["Unit", "Path", "Install"],
        "slice" => &["Unit", "Slice", "Install"],
        "scope" => &["Unit", "Scope", "Install"],
        _ => return None,
    })
}

/// Load one unit file or drop-in. The unit type is taken from the file name;
/// a drop-in under `foo.service.d/` takes it from that directory. When no
/// type can be found, every section is accepted.
pub fn load_file(path: &Path) -> io::Result<UnitView> {
    let data = std::fs::read(path)?;
    let sections = sections_for_path(path);
    let lexed = lex(&data, sections.map_or(Sections::Any, Sections::Known));

    let mut view = UnitView::default();
    view.entries.extend(lexed.entries.into_iter().map(|e| SourcedEntry {
        section: e.section,
        key: e.key,
        value: e.value,
        file: path.to_path_buf(),
        line: e.line,
    }));
    view.diagnostics.extend(lexed.diagnostics.into_iter().map(|d| SourcedDiagnostic {
        file: path.to_path_buf(),
        diagnostic: d,
        fatal: false,
    }));
    if let Some(d) = lexed.fatal {
        view.diagnostics.push(SourcedDiagnostic {
            file: path.to_path_buf(),
            diagnostic: d,
            fatal: true,
        });
    }
    Ok(view)
}

fn sections_for_path(path: &Path) -> Option<&'static [&'static str]> {
    let by_name = |p: &Path| {
        let ext = p.extension()?.to_str()?;
        sections_for_unit_type(ext)
    };
    by_name(path).or_else(|| {
        let dir = path.parent()?;
        let stem = dir.file_name()?.to_str()?.strip_suffix(".d")?;
        by_name(Path::new(stem))
    })
}
