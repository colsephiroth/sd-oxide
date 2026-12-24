# Properties of `name`

The columns and the statuses are explained in [README.md](README.md).

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A name is valid exactly when it is a prefix of one or more of the valid characters, then for templates and instances `@` and the instance, then a dot and one of the eleven types, and is at most 255 bytes long; its kind and parts are the grammar's | systemd.unit(5), Description | `name::lemma_grammar_plain`, `name::lemma_grammar_at`, `name::lemma_grammar_complete` | `resolve::parse`, `name::classify`, `name::is_valid_bytes` | proved | not recorded |
| An instance name may hold further `@` characters: `a@b@c.service` is the instance `b@c` of `a@.service` | code only | `name::lemma_grammar_at` | `resolve::parse` | proved | not recorded |
| Building a name from valid parts fails exactly when it would be 256 bytes or longer | systemd.unit(5), Description | `name::lemma_build` | `name::build_bytes` | proved | not recorded |
| Taking a built name apart gives back the prefix, the instance and the suffix it was built from | code only | `name::lemma_build_parts` | `name::build_bytes`, `name::prefix_end`, `name::instance_range`, `name::type_of_name` | proved | not recorded |
| Putting an instance name's own instance back into it changes nothing | code only | `name::lemma_replace_own_instance` | `name::replace_instance_bytes`, `name::instance_range` | proved | not recorded |
| "The name of the full unit is formed by inserting the instance name between `@` and the unit type suffix": the template of an instance name is a template, and with the instance put in it is the name again | systemd.unit(5), Description | `name::lemma_template_instance` | `name::template_bytes`, `name::replace_instance_bytes`, `name::instance_range` | proved | not recorded |
| Without globs, every name mangling returns is a valid unit name | code only | `name::mangle_bytes` | `name::mangle_bytes` | proved | not recorded |
| A name made from a path, and a shortened long name, is a valid plain name (a valid instance for the instance variant) | code only | `name::hash_long_bytes`, `name::from_path_bytes`, `name::from_path_instance_bytes`, `name::mangle_path` | `name::hash_long_bytes`, `name::from_path_bytes`, `name::from_path_instance_bytes`, `name::mangle_path` | proved | not recorded |
| Mangling a valid name gives it back unchanged | code only | `name::lemma_mangle_valid` | `name::mangle_bytes` | proved | not recorded |
| A shortened long name is recognised as hashed | code only | `name::lemma_hash_long_is_hashed` | `name::hash_long_with`, `name::is_hashed_bytes` | proved | not recorded |
| The parent of a slice's subslice is the slice | systemd.slice(5), Description | | `name::slice_build_subslice_bytes`, `name::slice_build_parent_bytes` | wanted | - |
| Turning a path into a name and back gives the simplified path | systemd.unit(5), String Escaping | | `name::from_path_bytes`, `name::to_path_bytes` | wanted | - |
