# Properties of `bus_wire`

The columns and the statuses are explained in [README.md](README.md).
"D-Bus" is the D-Bus Specification, version 0.43.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A value read at an offset starts at the next multiple of its alignment, ends inside the block it is read from, and the bytes skipped to align it are zero | D-Bus, Marshaling (Wire Format) | `bus_wire::peek` | `bus_wire::peek` | proved | not recorded |
| An integer written in either byte order and read back in the same order is the same integer | D-Bus, Marshaling (Wire Format) | `bus_wire::lemma_u16_round_trip`, `bus_wire::lemma_u32_round_trip`, `bus_wire::lemma_u64_round_trip` | `bus_wire::get_u16`, `bus_wire::get_u32`, `bus_wire::get_u64`, `bus_wire::push_u16`, `bus_wire::push_u32`, `bus_wire::push_u64` | proved | not recorded |
| Padding that is written is zero, less than the alignment, and leaves what was there untouched | D-Bus, Marshaling (Wire Format) | `bus_wire::pad_to` | `bus_wire::pad_to` | proved | not recorded |
| An accepted string lies with its NUL inside the block, has the length its length field says, has no NUL byte in it, and is valid UTF-8 or the kind of name asked for | D-Bus, Marshaling (Wire Format); Valid Names | `bus_wire::string_at` | `bus_wire::string_at` | proved | not recorded |
| An accepted signature lies with its NUL inside the block, has the length its length byte says, has no NUL byte in it and is a valid signature | D-Bus, Marshaling (Wire Format) | `bus_wire::signature_at` | `bus_wire::signature_at` | proved | not recorded |
| A signature of 255 bytes is valid, and `sd_bus_message_seal()` writes one: v263 refuses to read a signature whose length byte is 255 | D-Bus, Type System | | `bus_wire::signature_at` | contradicted | not recorded |
