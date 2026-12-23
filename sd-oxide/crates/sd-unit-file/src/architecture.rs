// SPDX-License-Identifier: LGPL-2.1-or-later
//! The architecture name table of upstream `src/basic/architecture.c`: the
//! `architecture_table[]` names, `architecture_from_string()` and the
//! `native_architecture()`/`ARCHITECTURE_SECONDARY` compile-time choices
//! that `systemd-analyze architectures` prints.
//!
//! Architectures are identified by the `enum Architecture` value of
//! `src/basic/architecture.h`; here that is the index into [`NAMES`], listed
//! in the enum's order (the order `verb_architectures` prints them in when
//! given no argument). Verified against the v263
//! `systemd-analyze architectures` oracle.
//!
//! `native_architecture()` is resolved from the build target, exactly as
//! upstream resolves it from the compiler's target macros. Only the
//! `x86_64` target is exercised by the differential test and verified byte
//! for byte; the other targets' native/secondary choices mirror the header
//! but are not tested here.
//!
//! `uname_architecture()` (the kernel's reported machine, overridable with
//! `personality()`) is **not** ported: it needs a `uname()` system call,
//! which this unsafe-free crate cannot make without a new dependency. On
//! every build target `native_architecture() == uname_architecture()`
//! unless the process runs under a foreign personality, so the "uname"
//! support label never appears in this environment, and the differential
//! (oracle and ours on the same host, same personality) matches regardless.
#![forbid(unsafe_code)]

/// `architecture_table[]`, indexed by `enum Architecture` value.
pub const NAMES: &[&str] = &[
    "alpha",       // ARCHITECTURE_ALPHA = 0
    "arc",         // ARCHITECTURE_ARC
    "arc-be",      // ARCHITECTURE_ARC_BE
    "arm",         // ARCHITECTURE_ARM
    "arm64",       // ARCHITECTURE_ARM64
    "arm64-be",    // ARCHITECTURE_ARM64_BE
    "arm-be",      // ARCHITECTURE_ARM_BE
    "cris",        // ARCHITECTURE_CRIS
    "ia64",        // ARCHITECTURE_IA64
    "loongarch64", // ARCHITECTURE_LOONGARCH64
    "m68k",        // ARCHITECTURE_M68K
    "mips",        // ARCHITECTURE_MIPS
    "mips64",      // ARCHITECTURE_MIPS64
    "mips64-le",   // ARCHITECTURE_MIPS64_LE
    "mips-le",     // ARCHITECTURE_MIPS_LE
    "nios2",       // ARCHITECTURE_NIOS2
    "parisc",      // ARCHITECTURE_PARISC
    "parisc64",    // ARCHITECTURE_PARISC64
    "ppc",         // ARCHITECTURE_PPC
    "ppc64",       // ARCHITECTURE_PPC64
    "ppc64-le",    // ARCHITECTURE_PPC64_LE
    "ppc-le",      // ARCHITECTURE_PPC_LE
    "riscv32",     // ARCHITECTURE_RISCV32
    "riscv64",     // ARCHITECTURE_RISCV64
    "s390",        // ARCHITECTURE_S390
    "s390x",       // ARCHITECTURE_S390X
    "sh",          // ARCHITECTURE_SH
    "sh64",        // ARCHITECTURE_SH64
    "sparc",       // ARCHITECTURE_SPARC
    "sparc64",     // ARCHITECTURE_SPARC64
    "tilegx",      // ARCHITECTURE_TILEGX
    "x86",         // ARCHITECTURE_X86
    "x86-64",      // ARCHITECTURE_X86_64
];

/// `_ARCHITECTURE_MAX`: the number of known architectures.
#[must_use]
pub fn count() -> u32 {
    NAMES.len() as u32
}

/// `architecture_to_string()`: the name of architecture `a`, or `None` when
/// it is out of range.
// port: src/basic/architecture.c architecture_to_string tested=analyze_table_differential
#[must_use]
pub fn to_string(a: u32) -> Option<&'static str> {
    NAMES.get(a as usize).copied()
}

/// `architecture_from_string()`: the architecture named `s` (case-sensitive
/// exact match), or `None`.
// port: src/basic/architecture.c architecture_from_string tested=analyze_table_differential
#[must_use]
pub fn from_string(s: &[u8]) -> Option<u32> {
    NAMES.iter().position(|n| n.as_bytes() == s).map(|n| n as u32)
}

/// `native_architecture()`: the architecture this build targets. Resolved
/// from the compiler's target, mirroring the `#if defined(...)` ladder of
/// `src/basic/architecture.h`.
#[must_use]
pub const fn native() -> u32 {
    #[cfg(target_arch = "x86_64")]
    {
        32 // ARCHITECTURE_X86_64
    }
    #[cfg(target_arch = "x86")]
    {
        31 // ARCHITECTURE_X86
    }
    #[cfg(target_arch = "aarch64")]
    {
        4 // ARCHITECTURE_ARM64
    }
    #[cfg(target_arch = "arm")]
    {
        3 // ARCHITECTURE_ARM
    }
    #[cfg(all(target_arch = "powerpc64", target_endian = "big"))]
    {
        19 // ARCHITECTURE_PPC64
    }
    #[cfg(all(target_arch = "powerpc64", target_endian = "little"))]
    {
        20 // ARCHITECTURE_PPC64_LE
    }
    #[cfg(target_arch = "powerpc")]
    {
        18 // ARCHITECTURE_PPC
    }
    #[cfg(target_arch = "s390x")]
    {
        25 // ARCHITECTURE_S390X
    }
    #[cfg(target_arch = "riscv64")]
    {
        23 // ARCHITECTURE_RISCV64
    }
    #[cfg(target_arch = "sparc64")]
    {
        29 // ARCHITECTURE_SPARC64
    }
    #[cfg(not(any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc64",
        target_arch = "powerpc",
        target_arch = "s390x",
        target_arch = "riscv64",
        target_arch = "sparc64",
    )))]
    {
        32 // ARCHITECTURE_X86_64 (fallback; not reached on supported targets)
    }
}

/// `ARCHITECTURE_SECONDARY`: the 32-bit companion architecture of the build
/// target, where one is defined, mirroring the header.
#[must_use]
pub const fn secondary() -> Option<u32> {
    #[cfg(target_arch = "x86_64")]
    {
        Some(31) // ARCHITECTURE_X86
    }
    #[cfg(all(target_arch = "powerpc64", target_endian = "big"))]
    {
        Some(18) // ARCHITECTURE_PPC
    }
    #[cfg(all(target_arch = "powerpc64", target_endian = "little"))]
    {
        Some(21) // ARCHITECTURE_PPC_LE
    }
    #[cfg(target_arch = "s390x")]
    {
        Some(24) // ARCHITECTURE_S390
    }
    #[cfg(not(any(
        target_arch = "x86_64",
        all(target_arch = "powerpc64", target_endian = "big"),
        all(target_arch = "powerpc64", target_endian = "little"),
        target_arch = "s390x",
    )))]
    {
        None
    }
}
