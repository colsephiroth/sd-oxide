# Properties of `bus_names`

The columns and the statuses are explained in [README.md](README.md).
"D-Bus" is the D-Bus Specification, version 0.43.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| An object path is accepted exactly when it begins with `/`, has only `[A-Za-z0-9_]` between the `/`, no two `/` in a row, no `/` at the end unless it is the root path, and is at most 65536 bytes long | D-Bus, Valid Object Paths | `bus_names::object_path_is_valid` | `bus_names::object_path_is_valid` | proved | not recorded |
| An interface name is accepted exactly when it has two or more elements separated by `.`, each of one or more of `[A-Za-z0-9_]` and not beginning with a digit, and is at most 255 bytes long | D-Bus, Interface names | `bus_names::interface_name_is_valid` | `bus_names::interface_name_is_valid` | proved | not recorded |
| A bus name is accepted exactly when it is, after the `:` of a unique name, two or more elements separated by `.`, each of one or more of `[A-Za-z0-9_-]`, beginning with a digit only in a unique name, and is at most 255 bytes long | D-Bus, Bus names | `bus_names::service_name_is_valid` | `bus_names::service_name_is_valid` | proved | not recorded |
| A member name is accepted exactly when it is 1 to 255 bytes of `[A-Za-z0-9_]` | D-Bus, Member names | `bus_names::member_name_is_valid` | `bus_names::member_name_is_valid` | proved | not recorded |
| An accepted name or path is ASCII and has no NUL byte | D-Bus, Valid Names | `bus_names::lemma_names_ascii` | `bus_names::object_path_is_valid`, `bus_names::interface_name_is_valid`, `bus_names::service_name_is_valid`, `bus_names::member_name_is_valid` | proved | not recorded |
| A member name "must not begin with a digit": v263 takes `1a` (`lemma_member_digit`) | D-Bus, Member names | | `bus_names::member_name_is_valid` | contradicted | not recorded |
| An object path "may be of any length": v263 refuses one of more than 65536 bytes (`lemma_path_length`) | D-Bus, Valid Object Paths | | `bus_names::object_path_is_valid` | contradicted | not recorded |
