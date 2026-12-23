# Properties of `ascii`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| "Whitespace immediately before or after the `=` is ignored": a stripped string is a slice of the input, neither starts nor ends with whitespace, and what was cut off is only whitespace | systemd.syntax(7), Introduction | `ascii::lemma_strip` | `ascii::strip` | proved | not recorded |
| Stripping twice is stripping once | code only | `ascii::lemma_strip_idempotent` | `ascii::strip` | proved | not recorded |
| Lowering a byte changes the 26 capital ASCII letters to their small ones and nothing else, and doing it twice is doing it once | code only | `ascii::lemma_lower` | `ascii::lower` | proved | not recorded |
| A literal is found at a position exactly when every one of its bytes is there and the input is long enough | code only | `ascii::starts_with` | `ascii::starts_with` | proved | not recorded |
| Comparison without regard to case is an equivalence on strings of ASCII letters: symmetric and transitive when both sides are lowered | code only | `ascii::lemma_eq_nocase_equivalence` | `ascii::eq_nocase` | proved | not recorded |
