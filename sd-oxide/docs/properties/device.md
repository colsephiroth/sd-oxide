# Properties of `device`

The columns and the statuses are explained in [README.md](README.md).

`device` (in `libsystemd`) is the pure part of sd-device, as far as it is
ported: what a line of a uevent file means, which values a device takes
from it, the names and numbers derived from a path under `/sys`, and the
device id. Reading `/sys` is in `libsystemd::sd_device`, outside Verus.

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| A device number taken from a uevent file has a major from 1 to 4095 and a minor of at most 1048575; a major of 0 means there is none | code only | `device::parse_devnum` | `device::parse_devnum` | proved |
| An interface index and a disk sequence number taken from a uevent file are positive | sd_device_get_syspath(3), Description | `device::parse_ifindex`, `device::parse_diskseq` | `device::parse_ifindex`, `device::parse_diskseq` | proved |
| The mode of a device node has no bits above 07777 | code only | `device::parse_devmode` | `device::parse_devmode` | proved |
| The name of a device node starts with `/dev/` and has something after it | sd_device_get_syspath(3), Description | `device::mangle_devname` | `device::mangle_devname` | proved |
| The name of a device is not empty, and what `sd_device_get_sysnum()` counts as its number is shorter than the name | sd_device_get_syspath(3), Description | `device::sysname` | `device::sysname` | proved |
| A line of a uevent file is not empty and lies inside the file; the `=` that splits one is inside the line | code only | `device::lines`, `device::split_line` | `device::lines`, `device::split_line` | proved |
| The value of an attribute read as a string has no NUL, and with its end stripped does not end in a newline or carriage return | sd_device_get_sysattr_value(3), Description | `device::c_str`, `device::stripped` | `device::c_str`, `device::stripped` | proved |
| A property has a name that is not empty | code only | `device::property_is_valid` | `device::property_is_valid` | proved |
| The subsystem of a driver, taken from its path, is not empty | code only | `device::drivers_subsystem` | `device::drivers_subsystem` | proved |
| A property name has only letters, digits, `_` and `.`; a value is empty or a string without control characters that is valid UTF-8 | code only | | `device::property_name_is_valid`, `device::string_is_safe` | wanted |
| A device id names its device: `sd_device_new_from_device_id()` of it is the same device | sd_device_get_syspath(3), Description | | `device::id_of_devnum`, `device::id_of_ifindex`, `device::id_of_name` | wanted |
