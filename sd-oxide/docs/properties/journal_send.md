# Properties of `journal_send`

The columns and the statuses are explained in [README.md](README.md).

`journal_send` (in `libsystemd`) is the pure part of `sd_journal_sendv()`:
the pieces of memory whose bytes, joined by `sendmsg()`, are the message for
the fields given. The socket, the memfd for a message too large for it and
the program's name are in `libsystemd::sd_journal_send`, outside Verus.
`decode()`, the reader the first two rows speak of, was written from the
text of the protocol: it is not a port of journald's.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| Whoever reads the message by the rules of the protocol finds exactly the fields given, with their names and values, in order: no value, whatever its bytes, adds a field, hides one or changes another | [Journal Native Protocol](../../../docs/JOURNAL_NATIVE_PROTOCOL.md), Data Format | `journal_send::lemma_decode_message` | `journal_send::build` | proved | not recorded |
| After them comes one more field, `SYSLOG_IDENTIFIER` with the program's name, if no field given has that name and the program's may be used, and never otherwise | code only | `journal_send::lemma_decode_message` | `journal_send::build` | proved | not recorded |
| A field is taken exactly when it is a name, a `=` and a value, where the name is not empty and has no `=` and no newline; with one field that is not, nothing is sent | [Journal Native Protocol](../../../docs/JOURNAL_NATIVE_PROTOCOL.md), Data Format | `journal_send::lemma_field_ok`, `journal_send::measure` | `journal_send::check_field`, `journal_send::measure` | proved | not recorded |
| The size before a value with a newline is the number of its bytes, read as a little-endian 64-bit number | [Journal Native Protocol](../../../docs/JOURNAL_NATIVE_PROTOCOL.md), Data Format | `journal_send::lemma_le` | `journal_send::le64` | proved | not recorded |
| A message is given up only if upstream makes more pieces of it than the list holds | code only | `journal_send::build` | `journal_send::build` | proved | not recorded |
