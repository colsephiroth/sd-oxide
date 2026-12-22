# Properties of `bus_message`

The columns and the statuses are explained in [README.md](README.md).
"D-Bus" is the D-Bus Specification, version 0.43.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| In an accepted message the path, interface, member, error name, destination and sender are valid names of their kind, each inside the header fields and followed there by its NUL | D-Bus, Header Fields | `bus_message::parse` | `bus_message::parse` | proved | not recorded |
| An accepted method call has a path and a member, a signal a path, an interface and a member, and neither a reply serial; a method return has a reply serial, an error a reply serial and an error name; the serial is not 0 | D-Bus, Header Fields | `bus_message::parse` | `bus_message::parse` | proved | not recorded |
| The body of an accepted message begins on an 8-byte boundary less than 8 bytes after the header fields, and header, fields, padding and body add up to the bytes that came, without any of the sums overflowing | D-Bus, Message Format | `bus_message::parse` | `bus_message::parse` | proved | not recorded |
| The signature of an accepted message is a valid signature | D-Bus, Header Fields | `bus_message::parse` | `bus_message::parse` | proved | not recorded |
| A string, object path or signature that is read lies in the body together with its NUL, has no NUL in it, and is valid UTF-8, a valid object path or a valid signature | D-Bus, Marshaling (Wire Format); sd_bus_message_read_basic(3), Description | `bus_message::Message::read_basic` | `bus_message::Message::read_basic` | proved | not recorded |
| A file descriptor that is read is one of those that came with the message | D-Bus, Marshaling (Wire Format) | `bus_message::Message::read_basic` | `bus_message::Message::read_basic` | proved | not recorded |
| An array that is entered declares at most 64 MiB | D-Bus, Marshaling (Wire Format) | `bus_message::Message::enter_container` | `bus_message::Message::enter_container` | proved | not recorded |
| Whatever is read, entered, left, skipped or rewound, at most 128 containers are open, the read position stays inside the body, and the header and the bytes of the message stay what they were | code only | `bus_message::Message::read_basic`, `bus_message::Message::enter_container`, `bus_message::Message::exit_container`, `bus_message::Message::skip`, `bus_message::Message::rewind` | `bus_message::Message::read_basic`, `bus_message::Message::enter_container`, `bus_message::Message::exit_container`, `bus_message::Message::skip`, `bus_message::Message::rewind` | proved | not recorded |
| Reading a value moves the read position forward; a failed read leaves it where it was | sd_bus_message_read_basic(3), Description | `bus_message::Message::read_basic` | `bus_message::Message::read_basic` | proved | not recorded |
| Skipping leaves as many containers open as it found, when it succeeds | sd_bus_message_skip(3), Description | `bus_message::Message::skip` | `bus_message::Message::skip` | proved | not recorded |
| Every type takes at least one byte of the body, so skipping an array element always moves the read position (the code checks this at run time instead) | D-Bus, Marshaling (Wire Format) | | `bus_message::Message::skip` | wanted | - |
| Every value that is read starts at a multiple of its alignment in the body (proved for the primitive, `bus_wire::peek`, not stated for the reader) | D-Bus, Marshaling (Wire Format) | | `bus_message::Message::read_basic` | wanted | - |
| A message built from values parses to the same values, and a parsed message that is written again is the same bytes | D-Bus, Marshaling (Wire Format) | | `bus_message::parse` | wanted | - |
| "Major protocol version ... is 1": v263 takes 2 as well | D-Bus, Message Format | | `bus_message::parse` | contradicted | not recorded |
| Padding "must be zero": v263 does not look at the bytes between the header fields and the body | D-Bus, Marshaling (Wire Format) | | `bus_message::parse` | contradicted | not recorded |
| A variant holds one single complete type: in a header field that is not known v263 takes a variant of nothing or of several values | D-Bus, Header Fields | | `bus_message::parse` | contradicted | not recorded |
| Without a signature field "the body must be 0-length": v263 takes a body and no signature | D-Bus, Header Fields | | `bus_message::parse` | contradicted | not recorded |
| A boolean: "Only 0 and 1 are valid values": v263 reads any other value as true | D-Bus, Marshaling (Wire Format) | | `bus_message::Message::read_basic` | contradicted | not recorded |
| An array's length is the length of its elements: v263 reads an element that runs past it, and only leaving the array fails | D-Bus, Marshaling (Wire Format) | | `bus_message::Message::read_basic`, `bus_message::Message::exit_container` | contradicted | not recorded |
