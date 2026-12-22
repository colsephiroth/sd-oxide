# Properties of `env_file`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| No key is empty or holds `=`, whitespace or a line end | os-release(5), Description | | `env_file::parse` | wanted | - |
| A file of plain `KEY=value` lines gives exactly those pairs, in order | os-release(5), Description | | `env_file::parse` | wanted | - |
