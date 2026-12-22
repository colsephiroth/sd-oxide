# Properties of `login`

The columns and the statuses are explained in [README.md](README.md).

`login` (in `libsystemd`) is the pure part of the sd-login functions that
read the files of logind and machined under `/run/systemd`: which file a
user, session, seat or machine has, and what the value of a key in it
amounts to. Reading the files and listing the directories is in
`libsystemd::sd_login`, outside Verus.

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| The file read for a user, a session, a seat or a machine is directly in its directory: the name joined to the directory is never empty, `.` or `..` and has no slash, whatever the caller passed | code only | `login::uid_file`, `login::session_file`, `login::seat_file`, `login::uid_seat_file`, `login::machine_file`, `login::machine_class_file` | `login::uid_file`, `login::session_file`, `login::seat_file`, `login::uid_seat_file`, `login::machine_file`, `login::machine_class_file` | proved |
| A user id read from a file is never one of the two that mean "no user", 65535 and 4294967295 | code only | `login::parse_uid`, `login::session_uid` | `login::parse_uid`, `login::session_uid` | proved |
| An interface index read from a file is above zero | code only | `login::parse_ifindex`, `login::machine_ifindices` | `login::parse_ifindex`, `login::machine_ifindices` | proved |
| The leader of a session is a process id above zero | code only | `login::session_leader` | `login::session_leader` | proved |
| With the user ids of a seat's sessions asked for and returned, there are as many as sessions ("This value is the same as the return value") | sd_seat_get_active(3), Description | `login::seat_sessions` | `login::seat_sessions` | proved |
| The active session and its user are returned exactly as asked for: each is there if and only if it was | code only | `login::seat_active` | `login::seat_active` | proved |
| No string is twice in the list of a user's sessions or seats | code only | `login::uniq` | `login::uniq` | proved |
| A value is the last one assigned to its key in the file, as `parse_env_file()` reads it | code only | | `login::lookup` | wanted |
| The words of a list are the words of the value between white space, in order, with nothing lost | code only | | `login::uid_array`, `login::session_extra_device_access`, `login::seat_sessions`, `login::machine_ifindices` | wanted |
| A host name is accepted exactly when it is made of labels of letters, digits and inner hyphens with single dots between and has at most 64 bytes | code only | | `login::hostname_is_valid` | wanted |
