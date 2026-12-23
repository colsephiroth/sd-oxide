// SPDX-License-Identifier: LGPL-2.1-or-later
//! Syntax layer for systemd unit files.
//!
//! Compatibility reference: systemd v263. Each module names the upstream
//! source file it follows.
#![forbid(unsafe_code)]

pub mod analyze;
pub mod architecture;
pub mod calendar;
pub mod capability;
pub mod cgroup;
pub mod command;
pub mod condition;
pub mod context;
pub mod cpu_set;
mod dir_fd;
pub mod dropin;
pub mod env;
pub mod env_file;
pub mod escape;
pub mod exit_status;
pub mod format_table;
pub mod facts;
pub mod install;
pub mod install_rules;
pub mod lexer;
pub mod localtime;
pub mod lookup;
pub mod resolve;
mod rm_rf;
pub mod settings;
pub mod settings_table;
pub mod builtin_units;
pub mod specifier;
pub mod timestamp;
pub mod name;
pub mod parse;
pub mod percent;
pub mod path;
mod siphash;
pub mod unit;
pub mod unit_type;
pub mod words;

pub use lookup::{LookupError, LookupPaths, ResolvedUnit, UnitFiles};
pub use lexer::{lex, Diagnostic, DiagnosticKind, Entry, Level, Lexed, Sections};
pub use name::{escape, path_escape, path_unescape, unescape, NameError, NameFlags, NameKind, UnitName};
pub use path::hidden_or_backup_file;
pub use unit_type::UnitType;
pub use unit::{load_file, sections_for_unit_type, SourcedDiagnostic, SourcedEntry, UnitView};
