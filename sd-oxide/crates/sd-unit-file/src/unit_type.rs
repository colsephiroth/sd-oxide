// SPDX-License-Identifier: LGPL-2.1-or-later
//! Unit types, ported from `unit_type_table` in systemd v263's
//! `src/basic/unit-def.c`.

use std::fmt;
use std::str::FromStr;

/// A unit type, in upstream's `UnitType` order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum UnitType {
    Service,
    Socket,
    Target,
    Device,
    Mount,
    Automount,
    Swap,
    Timer,
    Path,
    Slice,
    Scope,
}

impl UnitType {
    /// Every type, in upstream's order.
    pub const ALL: [UnitType; 11] = [
        UnitType::Service,
        UnitType::Socket,
        UnitType::Target,
        UnitType::Device,
        UnitType::Mount,
        UnitType::Automount,
        UnitType::Swap,
        UnitType::Timer,
        UnitType::Path,
        UnitType::Slice,
        UnitType::Scope,
    ];

    /// `unit_type_to_string()`: the type without a dot, for example
    /// `service`.
    pub fn as_str(self) -> &'static str {
        match self {
            UnitType::Service => "service",
            UnitType::Socket => "socket",
            UnitType::Target => "target",
            UnitType::Device => "device",
            UnitType::Mount => "mount",
            UnitType::Automount => "automount",
            UnitType::Swap => "swap",
            UnitType::Timer => "timer",
            UnitType::Path => "path",
            UnitType::Slice => "slice",
            UnitType::Scope => "scope",
        }
    }

    /// The type as a unit name suffix, for example `.service`.
    pub fn suffix(self) -> &'static str {
        match self {
            UnitType::Service => ".service",
            UnitType::Socket => ".socket",
            UnitType::Target => ".target",
            UnitType::Device => ".device",
            UnitType::Mount => ".mount",
            UnitType::Automount => ".automount",
            UnitType::Swap => ".swap",
            UnitType::Timer => ".timer",
            UnitType::Path => ".path",
            UnitType::Slice => ".slice",
            UnitType::Scope => ".scope",
        }
    }

    /// `unit_type_from_string()`: an exact, case-sensitive match of the type
    /// without a dot.
    pub fn from_name(s: &str) -> Option<UnitType> {
        UnitType::ALL.into_iter().find(|t| t.as_str() == s)
    }

    /// The same, for bytes that may not be UTF-8.
    pub(crate) fn from_bytes(s: &[u8]) -> Option<UnitType> {
        UnitType::ALL.into_iter().find(|t| t.as_str().as_bytes() == s)
    }
}

impl fmt::Display for UnitType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// The string is not one of the unit types.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UnknownUnitType;

impl fmt::Display for UnknownUnitType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("unknown unit type")
    }
}

impl std::error::Error for UnknownUnitType {}

impl FromStr for UnitType {
    type Err = UnknownUnitType;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        UnitType::from_name(s).ok_or(UnknownUnitType)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip() {
        for t in UnitType::ALL {
            assert_eq!(UnitType::from_name(t.as_str()), Some(t));
            assert_eq!(t.suffix().strip_prefix('.'), Some(t.as_str()));
        }
        assert_eq!(UnitType::from_name("Service"), None);
        assert_eq!(UnitType::from_name(""), None);
        assert_eq!(UnitType::from_name("service "), None);
    }
}
