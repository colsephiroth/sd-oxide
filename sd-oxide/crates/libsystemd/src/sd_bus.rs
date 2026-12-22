// SPDX-License-Identifier: LGPL-2.1-or-later
//! Functions of sd-bus under upstream's names and prototypes. So far the
//! ones that only look at a string or a type code: the four validators
//! `libsystemd.sym` exports from systemd v263's
//! `src/libsystemd/sd-bus/bus-type.c`, and the internal functions under
//! them, which upstream's own C calls in a build with `-Dsd-oxide=true`:
//! the type predicates of `bus-type.c`, the signature functions of
//! `bus-signature.c` and the name validators of `bus-internal.c`.
//!
//! The decisions are `sd_verified::bus_signature` and
//! `sd_verified::bus_names`; this module converts arguments and holds no
//! `unsafe`.
// `unsafe` is denied crate-wide; `shim!` allows it for `no_mangle` alone and
// forbids it in each body.

use crate::cabi::{OptStr, Out};
use crate::shim;
use crate::sys::EINVAL;
use core::ffi::{c_char, c_int};
use sd_verified::{bus_names, bus_signature};

shim! {
    /// `bool bus_type_is_valid(char c)`
    fn bus_type_is_valid<'a>(c: c_char) -> bool {
        bus_signature::is_valid_type(c)
    }
}

shim! {
    /// `bool bus_type_is_basic(char c)`
    fn bus_type_is_basic<'a>(c: c_char) -> bool {
        bus_signature::is_basic(c)
    }
}

shim! {
    /// `bool bus_type_is_trivial(char c)`
    fn bus_type_is_trivial<'a>(c: c_char) -> bool {
        bus_signature::is_trivial(c)
    }
}

shim! {
    /// `bool bus_type_is_container(char c)`
    fn bus_type_is_container<'a>(c: c_char) -> bool {
        bus_signature::is_container(c)
    }
}

shim! {
    /// `int bus_type_get_alignment(char c)`
    fn bus_type_get_alignment<'a>(c: c_char) -> c_int {
        match bus_signature::alignment(c) {
            Some(a) => a as c_int,
            None => -EINVAL,
        }
    }
}

shim! {
    /// `int bus_type_get_size(char c)`
    fn bus_type_get_size<'a>(c: c_char) -> c_int {
        match bus_signature::size(c) {
            Some(a) => a as c_int,
            None => -EINVAL,
        }
    }
}

shim! {
    /// `int signature_element_length(const char *s, size_t *l)`
    ///
    /// Upstream asserts that `l` is not NULL; here a result that has
    /// nowhere to go is dropped.
    fn signature_element_length<'a>(s: OptStr<'a>, l: Out<'a, usize>) -> c_int {
        let Some(s) = s else {
            return -EINVAL;
        };
        match bus_signature::element_length(s.to_bytes()) {
            Some(n) => {
                if let Some(mut l) = l {
                    crate::cabi::out_put(&mut l, n);
                }
                0
            },
            None => -EINVAL,
        }
    }
}

shim! {
    /// `bool signature_is_single(const char *s, bool allow_dict_entry)`
    fn signature_is_single<'a>(s: OptStr<'a>, allow_dict_entry: bool) -> bool {
        s.is_some_and(|s| bus_signature::is_single(s.to_bytes(), allow_dict_entry))
    }
}

shim! {
    /// `bool signature_is_pair(const char *s)`
    fn signature_is_pair<'a>(s: OptStr<'a>) -> bool {
        s.is_some_and(|s| bus_signature::is_pair(s.to_bytes()))
    }
}

shim! {
    /// `bool signature_is_valid(const char *s, bool allow_dict_entry)`
    fn signature_is_valid<'a>(s: OptStr<'a>, allow_dict_entry: bool) -> bool {
        s.is_some_and(|s| bus_signature::is_valid(s.to_bytes(), allow_dict_entry))
    }
}

shim! {
    /// `bool object_path_is_valid(const char *p)`
    fn object_path_is_valid<'a>(p: OptStr<'a>) -> bool {
        p.is_some_and(|p| bus_names::object_path_is_valid(p.to_bytes()))
    }
}

shim! {
    /// `bool interface_name_is_valid(const char *p)`
    ///
    /// Not ported: at debug log level upstream logs a name it refuses for
    /// a character outside the class.
    fn interface_name_is_valid<'a>(p: OptStr<'a>) -> bool {
        p.is_some_and(|p| bus_names::interface_name_is_valid(p.to_bytes()))
    }
}

shim! {
    /// `bool service_name_is_valid(const char *p)`
    fn service_name_is_valid<'a>(p: OptStr<'a>) -> bool {
        p.is_some_and(|p| bus_names::service_name_is_valid(p.to_bytes()))
    }
}

shim! {
    /// `bool member_name_is_valid(const char *p)`
    fn member_name_is_valid<'a>(p: OptStr<'a>) -> bool {
        p.is_some_and(|p| bus_names::member_name_is_valid(p.to_bytes()))
    }
}

/// `assert_return(p, -EINVAL)` and then the answer as 0 or 1.
fn name_check(p: Option<&core::ffi::CStr>, valid: fn(&[u8]) -> bool) -> c_int {
    match p {
        Some(p) => c_int::from(valid(p.to_bytes())),
        None => -EINVAL,
    }
}

shim! {
    /// `int sd_bus_interface_name_is_valid(const char *p)`
    // port: src/libsystemd/sd-bus/bus-type.c sd_bus_interface_name_is_valid tested=bus_names_differential
    fn sd_bus_interface_name_is_valid<'a>(p: OptStr<'a>) -> c_int {
        name_check(p, bus_names::interface_name_is_valid)
    }
}

shim! {
    /// `int sd_bus_service_name_is_valid(const char *p)`
    // port: src/libsystemd/sd-bus/bus-type.c sd_bus_service_name_is_valid tested=bus_names_differential
    fn sd_bus_service_name_is_valid<'a>(p: OptStr<'a>) -> c_int {
        name_check(p, bus_names::service_name_is_valid)
    }
}

shim! {
    /// `int sd_bus_member_name_is_valid(const char *p)`
    // port: src/libsystemd/sd-bus/bus-type.c sd_bus_member_name_is_valid tested=bus_names_differential
    fn sd_bus_member_name_is_valid<'a>(p: OptStr<'a>) -> c_int {
        name_check(p, bus_names::member_name_is_valid)
    }
}

shim! {
    /// `int sd_bus_object_path_is_valid(const char *p)`
    // port: src/libsystemd/sd-bus/bus-type.c sd_bus_object_path_is_valid tested=bus_names_differential
    fn sd_bus_object_path_is_valid<'a>(p: OptStr<'a>) -> c_int {
        name_check(p, bus_names::object_path_is_valid)
    }
}
