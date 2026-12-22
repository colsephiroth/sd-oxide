# Properties of `unit_name`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| The numbers of `enum UnitType` and the port's unit types correspond one to one: the type at a position has that position, and every type has a position from 0 to 10 | code only | `unit_name::type_at`, `unit_name::type_index` | `unit_name::type_at`, `unit_name::type_index` | proved | not recorded |
| Every error of the port has a positive errno value: `ENAMETOOLONG` for a name that is too long, `EMSGSIZE` for a name that needs no hash, `EINVAL` otherwise | code only | `unit_name::errno` | `unit_name::errno` | proved | not recorded |
| Each exported function returns what the C function of the same name returns: tested against upstream's own test cases, not proved (the bodies are outside `verus!`) | code only | | | wanted | - |
