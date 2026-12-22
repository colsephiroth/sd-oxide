// SPDX-License-Identifier: LGPL-2.1-or-later
//! The unit files systemd v263 carries in the manager itself:
//! `builtin-units.inc`, converted by `tools/convert-builtin-units.py`.
//! Do not edit.

/// Name and contents, in upstream's order. The escapes of a C string
/// literal that occur (backslash, double quote and `n` after a
/// backslash) mean the same in Rust.
pub const UNITS: &[(&str, &str)] = &[
    ("basic.target", "[Unit]\nDescription=Basic System\nDocumentation=man:systemd.special(7)\nRequires=sysinit.target\nWants=sockets.target timers.target paths.target slices.target\nAfter=sysinit.target sockets.target paths.target slices.target tmp.mount\nRequiresMountsFor=/var /var/tmp\nWants=tmp.mount\n"),
    ("exit.target", "[Unit]\nDescription=Exit the Container\nDocumentation=man:systemd.special(7)\nDefaultDependencies=no\nRequires=systemd-exit.service\nAfter=systemd-exit.service\nAllowIsolate=yes\nJobTimeoutSec=30min\nJobTimeoutAction=exit-force\n[Install]\nAlias=ctrl-alt-del.target\n"),
    ("final.target", "[Unit]\nDescription=Late Shutdown Services\nDocumentation=man:systemd.special(7)\nDefaultDependencies=no\nRefuseManualStart=yes\nAfter=shutdown.target umount.target\n"),
    ("graphical.target", "[Unit]\nDescription=Graphical Interface\nDocumentation=man:systemd.special(7)\nRequires=multi-user.target\nWants=display-manager.service\nConflicts=rescue.service rescue.target\nAfter=multi-user.target rescue.service rescue.target display-manager.service\nAllowIsolate=yes\n"),
    ("halt.target", "[Unit]\nDescription=System Halt\nDocumentation=man:systemd.special(7)\nDefaultDependencies=no\nRequires=systemd-halt.service\nAfter=systemd-halt.service\nAllowIsolate=yes\nJobTimeoutSec=30min\nJobTimeoutAction=halt-force\n[Install]\nAlias=ctrl-alt-del.target\n"),
    ("kexec.target", "[Unit]\nDescription=Reboot via kexec\nDocumentation=man:systemd.special(7)\nDefaultDependencies=no\nRequires=systemd-kexec.service\nAfter=systemd-kexec.service\nAllowIsolate=yes\nJobTimeoutSec=30min\nJobTimeoutAction=kexec-force\n[Install]\nAlias=ctrl-alt-del.target\n"),
    ("multi-user.target", "[Unit]\nDescription=Multi-User System\nDocumentation=man:systemd.special(7)\nRequires=basic.target\nConflicts=rescue.service rescue.target\nAfter=basic.target rescue.service rescue.target\nAllowIsolate=yes\n"),
    ("poweroff.target", "[Unit]\nDescription=System Power Off\nDocumentation=man:systemd.special(7)\nDefaultDependencies=no\nRequires=systemd-poweroff.service\nAfter=systemd-poweroff.service\nAllowIsolate=yes\nJobTimeoutSec=30min\nJobTimeoutAction=poweroff-force\n[Install]\nAlias=ctrl-alt-del.target\n"),
    ("reboot.target", "[Unit]\nDescription=System Reboot\nDocumentation=man:systemd.special(7)\nDefaultDependencies=no\nRequires=systemd-reboot.service\nAfter=systemd-reboot.service\nAllowIsolate=yes\nJobTimeoutSec=30min\nJobTimeoutAction=reboot-force\n[Install]\nAlias=ctrl-alt-del.target\n"),
    ("shutdown.target", "[Unit]\nDescription=System Shutdown\nDocumentation=man:systemd.special(7)\nDefaultDependencies=no\nRefuseManualStart=yes\n"),
    ("sigpwr.target", "[Unit]\nDescription=Power Failure\nDocumentation=man:systemd.special(7)\n"),
    ("soft-reboot.target", "[Unit]\nDescription=Reboot System Userspace\nDocumentation=man:systemd.special(7)\nDefaultDependencies=no\nRequires=systemd-soft-reboot.service\nAfter=systemd-soft-reboot.service\nAllowIsolate=yes\nJobTimeoutSec=30min\nJobTimeoutAction=soft-reboot-force\n"),
    ("sysinit.target", "[Unit]\nDescription=System Initialization\nDocumentation=man:systemd.special(7)\nWants=local-fs.target swap.target\nAfter=local-fs.target swap.target\nConflicts=emergency.service emergency.target\nBefore=emergency.service emergency.target\n"),
    ("systemd-exit.service", "[Unit]\nDescription=Exit the Container\nDocumentation=man:systemd.special(7)\nDefaultDependencies=no\nRequires=shutdown.target umount.target final.target\nAfter=shutdown.target umount.target final.target\nSuccessAction=exit-force\n"),
    ("systemd-halt.service", "[Unit]\nDescription=System Halt\nDocumentation=man:systemd-halt.service(8)\nDefaultDependencies=no\nRequires=shutdown.target umount.target final.target\nAfter=shutdown.target umount.target final.target\nSuccessAction=halt-force\n"),
    ("systemd-kexec.service", "[Unit]\nDescription=Reboot via kexec\nDocumentation=man:systemd-kexec.service(8)\nDefaultDependencies=no\nRequires=shutdown.target umount.target final.target\nAfter=shutdown.target umount.target final.target\nSuccessAction=kexec-force\n"),
    ("systemd-poweroff.service", "[Unit]\nDescription=System Power Off\nDocumentation=man:systemd-poweroff.service(8)\nDefaultDependencies=no\nRequires=shutdown.target umount.target final.target\nAfter=shutdown.target umount.target final.target\nSuccessAction=poweroff-force\n"),
    ("systemd-reboot.service", "[Unit]\nDescription=System Reboot\nDocumentation=man:systemd-reboot.service(8)\nDefaultDependencies=no\nRequires=shutdown.target umount.target final.target\nAfter=shutdown.target umount.target final.target\nSuccessAction=reboot-force\n"),
    ("systemd-soft-reboot.service", "[Unit]\nDescription=Reboot System Userspace\nDocumentation=man:systemd-soft-reboot.service(8)\nDefaultDependencies=no\nRequires=shutdown.target umount.target final.target\nAfter=shutdown.target umount.target final.target\nSuccessAction=soft-reboot-force\n"),
    ("umount.target", "[Unit]\nDescription=Unmount All Filesystems\nDocumentation=man:systemd.special(7)\nDefaultDependencies=no\nRefuseManualStart=yes\n"),
];
