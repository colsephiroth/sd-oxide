# Properties of `login`

The columns and the statuses are explained in [README.md](README.md).

`login` (in `libsystemd`) is the pure part of the sd-login functions that
read the files of logind and machined under `/run/systemd`: which file a
user, session, seat or machine has, and what the value of a key in it
amounts to; and of the functions that take a process: what its `cgroup`
file in `/proc` says. Reading the files and listing the directories is in
`libsystemd::sd_login`, outside Verus.

| Property | Source | Proved by | Covers | Status |
|---|---|---|---|---|
| The file read for a user, a machine, or a session or a seat that the caller names is directly in its directory: the name joined to the directory is never empty, `.` or `..` and has no slash, whatever the caller passed. (Not so the seat of the caller's own session, upstream's `NULL`: that is the value of `SEAT` in the session's file, joined as it is, as upstream does) | code only | `login::uid_file`, `login::session_file`, `login::seat_file`, `login::machine_file`, `login::machine_class_file` | `login::uid_file`, `login::session_file`, `login::seat_file`, `login::machine_file`, `login::machine_class_file` | proved |
| A user id read from a file is never one of the two that mean "no user", 65535 and 4294967295 | code only | `login::parse_uid`, `login::session_uid` | `login::parse_uid`, `login::session_uid` | proved |
| An interface index read from a file is above zero | code only | `login::parse_ifindex`, `login::machine_ifindices` | `login::parse_ifindex`, `login::machine_ifindices` | proved |
| The leader of a session is a process id above zero | code only | `login::session_leader` | `login::session_leader` | proved |
| With the user ids of a seat's sessions asked for and returned, there are as many as sessions ("This value is the same as the return value") | sd_seat_get_active(3), Description | `login::seat_sessions` | `login::seat_sessions` | proved |
| The active session and its user are returned exactly as asked for: each is there if and only if it was | code only | `login::seat_active` | `login::seat_active` | proved |
| No string is twice in the list of a user's sessions or seats | code only | `login::uniq` | `login::uniq` | proved |
| The directory of `/proc` read for a process is `self` for pid 0 and else the decimal of the pid, one name; a pid below zero is refused before anything is read | code only | `login::pid_dir` | `login::pid_dir` | proved |
| The control group returned for the unit of a process is the start of the control group read for that process | code only | `login::unit_cgroup` | `login::unit_cgroup` | proved |
| The control group of a process is never returned empty: the root is `/` ("return the "/" in the public APIs instead") | sd-login.c, sd_pid_get_cgroup | `login::pid_cgroup` | `login::pid_cgroup` | proved |
| A value is the last one assigned to its key in the file, as `parse_env_file()` reads it | code only | | `login::lookup` | wanted |
| The words of a list are the words of the value between white space, in order, with nothing lost | code only | | `login::uid_array`, `login::session_extra_device_access`, `login::seat_sessions`, `login::machine_ifindices` | wanted |
| A host name is accepted exactly when it is made of labels of letters, digits and inner hyphens with single dots between and has at most 64 bytes | code only | | `login::hostname_is_valid` | wanted |
| The control group of a process is what follows the second colon of the first line of its `cgroup` file that starts with `0:` | code only | | `login::pid_path` | wanted |
