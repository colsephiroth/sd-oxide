# Properties of `bus_signature`

The columns and the statuses are explained in [README.md](README.md).
"D-Bus" is the D-Bus Specification, version 0.43.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A signature is accepted exactly when it is a sequence of single complete types of the grammar (a basic type, `v`, `a` and a type, `(` one or more types `)`, `{` a basic type and one type `}`), with at most 32 arrays and 32 structs or dict entries around any type, and at most 255 bytes long | D-Bus, Type System; sd_bus_message_append(3), Description | `bus_signature::lemma_valid_is_grammar`, `bus_signature::lemma_all_is_top` | `bus_signature::is_valid` | proved | not recorded |
| A signature is one single complete type exactly when the grammar says so, and the length found for the first type of a signature is the length of its only prefix that is a single complete type | D-Bus, Type System | `bus_signature::lemma_single_is_grammar`, `bus_signature::lemma_sound`, `bus_signature::lemma_complete` | `bus_signature::is_single`, `bus_signature::element_length`, `bus_signature::element_length_at`, `bus_signature::is_pair` | proved | not recorded |
| The length found for a type is at least 1 and within the signature, and depends on the bytes of that type only | code only | `bus_signature::lemma_bounds`, `bus_signature::lemma_prefix` | `bus_signature::element_length_at`, `bus_signature::element_length` | proved | not recorded |
| "The maximum length of a signature is 255": no accepted signature is longer | D-Bus, Type System | `bus_signature::lemma_valid_length` | `bus_signature::is_valid` | proved | not recorded |
| A signature valid where dict entries are not allowed at the top is valid where they are | code only | `bus_signature::lemma_valid_monotone` | `bus_signature::is_valid` | proved | not recorded |
| A type's alignment is 1, 2, 4 or 8, every basic type has one, and a fixed-size type's size is its alignment | D-Bus, Marshaling (Wire Format) | `bus_signature::alignment`, `bus_signature::size` | `bus_signature::alignment`, `bus_signature::size` | proved | not recorded |
| A dict entry "must occur only as an array element type": with dict entries allowed, as for the `g` values and the signature field of a message, v263 takes `{ss}` and `i{ss}` as signatures | D-Bus, Type System | | `bus_signature::is_valid` | contradicted | not recorded |
| "The maximum depth of container type nesting is 32 array type codes and 32 open parentheses": v263 counts `{` with `(`, so 32 structs around an array of dict entries are refused | D-Bus, Type System | | `bus_signature::is_valid` | contradicted | not recorded |
