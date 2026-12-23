// SPDX-License-Identifier: LGPL-2.1-or-later
//! The `systemctl` binary. It parses the command line and carries out the
//! file-based verbs that `--root=` runs offline (`enable`, `disable`,
//! `is-enabled`, `set-default`, …); a command line that would reach the
//! service manager, or a compatibility command (halt/poweroff/reboot/
//! shutdown), is reported as not yet implemented rather than carried out.
#![forbid(unsafe_code)]

use sd_systemctl::systemctl::{self, Outcome};
use std::io::Write;
use std::process::ExitCode;

fn main() -> ExitCode {
    let argv: Vec<std::ffi::OsString> = std::env::args_os().collect();
    let Outcome { stdout, stderr, exit, reached_bus, deferred_compat } = systemctl::parse(&argv);

    let _ = std::io::stdout().write_all(&stdout);
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().write_all(&stderr);

    if deferred_compat {
        let _ = writeln!(
            std::io::stderr(),
            "sd-oxide systemctl: the halt/poweroff/reboot/shutdown compatibility commands are not implemented yet."
        );
        return ExitCode::FAILURE;
    }
    if reached_bus {
        let _ = writeln!(
            std::io::stderr(),
            "sd-oxide systemctl: this command would contact the service manager, which is not implemented yet."
        );
        return ExitCode::FAILURE;
    }

    match u8::try_from(exit) {
        Ok(code) => ExitCode::from(code),
        Err(_) => ExitCode::FAILURE,
    }
}
