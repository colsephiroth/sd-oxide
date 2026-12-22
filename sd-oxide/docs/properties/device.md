# Properties of `device`

The columns and the statuses are explained in [README.md](README.md).

`device` (in `libsystemd`) is the pure part of sd-device, as far as it is
ported: what a line of a uevent file means, which values a device takes
from it, the names and numbers derived from a path under `/sys`, the
device id, and the entries of a file of udev's database. Reading `/sys` is in `libsystemd::sd_device`, outside Verus.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A device number taken from a uevent file has a major from 1 to 4095 and a minor of at most 1048575. A major written in decimal comes out as that number, and there is no device number exactly when it is 0 | code only | `device::parse_devnum` | `device::parse_devnum` | proved | not recorded |
| An interface index and a disk sequence number taken from a uevent file are positive | sd_device_get_syspath(3), Description | `device::parse_ifindex`, `device::parse_diskseq` | `device::parse_ifindex`, `device::parse_diskseq` | proved | not recorded |
| The mode of a device node has no bits above 07777 | code only | `device::parse_devmode` | `device::parse_devmode` | proved | not recorded |
| The name of a device node starts with `/dev/` and has something after it | sd_device_get_syspath(3), Description | `device::mangle_devname` | `device::mangle_devname` | proved | not recorded |
| The name of a device is not empty, and what `sd_device_get_sysnum()` counts as its number is shorter than the name | sd_device_get_syspath(3), Description | `device::sysname` | `device::sysname` | proved | not recorded |
| The lines of a uevent file are not empty, are in the order of the file and do not touch, and a byte of the file is in one of them exactly when it is no newline or carriage return | code only | `device::lines` | `device::lines` | proved | not recorded |
| A line is split at its first `=`, and is left whole only when it has none | code only | `device::split_line` | `device::split_line` | proved | not recorded |
| An attribute read as a string is all of its content in front of the first NUL, or all of its content when there is none | code only (there is no man page for the function; udev_device_has_tag(3), Return Value, advises against reading attributes with NUL bytes with that of libudev) | `device::c_str` | `device::c_str` | proved | not recorded |
| With its end stripped it does not end in a newline or carriage return, and what was taken away is only those | code only | `device::stripped` | `device::stripped` | proved | not recorded |
| A property name is valid exactly when it is not empty and has only letters, digits, `_` and `.` | code only | `device::property_name_is_valid` | `device::property_name_is_valid` | proved | not recorded |
| A property has a valid name, and a value that is empty or valid UTF-8 without control characters; every such pair is accepted | code only | `device::property_is_valid`, `device::string_is_safe` | `device::property_is_valid`, `device::string_is_safe` | proved | not recorded |
| The subsystem of a driver, taken from its path, is not empty | code only | `device::drivers_subsystem` | `device::drivers_subsystem` | proved | not recorded |
| Two names of an attribute have the same key in the cache exactly when `path_compare()` takes them for the same path (today: a key is absolute exactly when the name is; the rest is compared with 263) | code only | | `device::cache_key` | wanted | - |
| The byte range an entry gives for its value is not empty and lies inside the file: its start is before its end, and its end is at most the length of the file (the value as a string can still be empty, as `G:\0` shows) | code only | `device::db_lines` | `device::db_lines` | proved | not recorded |
| A device number read from an id is in range: major up to 4095, minor up to 1048575. Two decimals without leading zeros and with a colon between them, the first of at most 21 digits, come out as those two numbers, or as `ERANGE` when one is too large | code only | `device::parse_devnum_pair` | `device::parse_devnum_pair` | proved | not recorded |
| Replacing a character changes that character and no other, and a name without `!` comes back when its `/` are made `!` and the `!` made `/` again | code only | `device::replace_char`, `device::lemma_replaced_back` | `device::replace_char` | proved | not recorded |
| The split of `A:B` is at the first colon and leaves a `B` that is not empty; there is none exactly when no colon has anything after it | code only | `device::split_colon` | `device::split_colon` | proved | not recorded |
| A tag is not empty | code only | `device::is_valid_tag` | `device::is_valid_tag` | proved | not recorded |
| The join of no items is empty (so a device with no tags and no device links builds no `TAGS`, `CURRENT_TAGS` or `DEVLINKS` value; a device with an empty-valued `TAGS` entry still gets the property) | code only | `device::join` | `device::join` | proved | not recorded |
| A tag has only letters, digits, `-` and `_` | code only | | `device::is_valid_tag` | wanted | - |
| A property name has only letters, digits, `_` and `.`; a value is empty or a string without control characters that is valid UTF-8 | code only | | `device::property_name_is_valid`, `device::string_is_safe` | wanted | - |
| A device id names its device: `sd_device_new_from_device_id()` of it is the same device | sd_device_get_syspath(3), Description | | `device::id_of_devnum`, `device::id_of_ifindex`, `device::id_of_name` | wanted | - |
