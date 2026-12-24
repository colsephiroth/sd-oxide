# Properties of `resolve`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| The search path has no directory twice | code only | `resolve::search_path` | `resolve::search_path` | proved | not recorded |
| Drop-ins "are applied in lexicographic order, regardless of which of the directories they reside in": strictly ascending by file name, each from the first directory that has its name, no listed name lost | systemd.unit(5), Description | `resolve::merge_dropins` | `resolve::merge_dropins` | proved | not recorded |
| The order used for that is a strict order: nothing is before itself, and it is transitive | code only | `resolve::compare`, `resolve::lemma_lex_irreflexive`, `resolve::lemma_lex_transitive` | `resolve::compare` | proved | not recorded |
| Looking a name up never ends on an alias entry | code only | `resolve::ids_get`, `resolve::fragment`, `resolve::find_fragment` | `resolve::ids_get`, `resolve::fragment`, `resolve::find_fragment` | proved | not recorded |
| Without `$SYSTEMD_GENERATOR_PATH` (or `$SYSTEMD_ENVIRONMENT_GENERATOR_PATH`) there is always a list of generator directories: only the value of the variable can be refused | path-lookup.c, generator_binary_paths_internal | `resolve::generator_paths` | `resolve::generator_paths` | proved | not recorded |
| Every directory of the search path is absolute | code only | | `resolve::search_path` | wanted | - |
| For a unit name with no `@` (`foo-bar-baz.service`), the drop-in names start with the name itself, and every name is a prefix of the unit's prefix kept with the type suffix, strictly decreasing in length — most specific first, none repeated. Which prefixes appear (the dash cuts `foo-bar-.service`, `foo-.service`) and an instance's template directories are fixed by `expand_spec` and checked by the differential test | systemd.unit(5), Description | `resolve::lemma_dropin_names_plain`, `resolve::lemma_expand_plain` | `resolve::dropin_names` | proved | not recorded |
| An alias has the type of its target, and an instance can only alias an instance of the same template name or a template | systemd.unit(5), Description | | `resolve::validate_alias` | wanted | - |
