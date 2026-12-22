# Properties of `login`

The columns and the statuses are explained in [README.md](README.md).

`login` (in `libsystemd`) is the pure part of the sd-login functions that
read the files of logind and machined under `/run/systemd`: which file a
user, session, seat or machine has, and what the value of a key in it
amounts to; and of the functions that take a process, a pidfd or a
socket: what the process's `cgroup` file in `/proc` says, and which process
a pidfd names. Reading the files, listing the directories and asking the
kernel is in `libsystemd::sd_login`, outside Verus.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| The file read for a user, a machine, or a session or a seat that the caller names is directly in its directory: the name joined to the directory is never empty, `.` or `..` and has no slash, whatever the caller passed. (Not so the seat of the caller's own session, upstream's `NULL`: that is the value of `SEAT` in the session's file, joined as it is, as upstream does) | code only | `login::uid_file`, `login::session_file`, `login::seat_file`, `login::machine_file`, `login::machine_class_file` | `login::uid_file`, `login::session_file`, `login::seat_file`, `login::machine_file`, `login::machine_class_file` | proved | not recorded |
| A user id read from a file is never one of the two that mean "no user", 65535 and 4294967295 | code only | `login::session_uid` | `login::session_uid` | proved | not recorded |
| An interface index read from a file is above zero | code only | `login::parse_ifindex`, `login::machine_ifindices` | `login::parse_ifindex`, `login::machine_ifindices` | proved | not recorded |
| The leader of a session is a process id above zero | code only | `login::session_leader` | `login::session_leader` | proved | not recorded |
| With the user ids of a seat's sessions asked for and returned, there are as many as sessions ("This value is the same as the return value") | sd_seat_get_active(3), Description | `login::seat_sessions` | `login::seat_sessions` | proved | not recorded |
| The active session and its user are returned exactly as asked for: each is there if and only if it was | code only | `login::seat_active` | `login::seat_active` | proved | not recorded |
| The list of a user's sessions or seats is the words of the value, each once, where it first stands: no string is twice in it, no word is missing and nothing else is there; there is no list exactly when the user has no file or the value is absent or empty | code only | `login::uid_array` | `login::uid_array` | proved | not recorded |
| The directory of `/proc` read for a process is `self` for pid 0 and else the decimal of the pid that was passed, one name; exactly the pids below zero are refused, before anything is read | code only | `login::pid_dir` | `login::pid_dir` | proved | not recorded |
| The control group of a process is what follows the second colon of the first line of its `cgroup` file that starts with `0:` and has one, without ` (deleted)` at its end | code only | `login::pid_path` | `login::pid_path` | proved | not recorded |
| The part of a process's control group that its unit and slices are read from is the group read for that process, whole or from one of its slashes on | code only | `login::pid_path_shifted` | `login::pid_path_shifted` | proved | not recorded |
| The control group returned for the unit of a process is the start of the control group read for that process | code only | `login::pid_unit_cgroup` | `login::pid_unit_cgroup` | proved | not recorded |
| The control group returned for a process is the one its `cgroup` file has, and `/` where that is empty ("return the "/" in the public APIs instead") | sd-login.c, sd_pid_get_cgroup | `login::pid_cgroup` | `login::pid_cgroup` | proved | not recorded |
| Where the process of a pidfd is read from its `fdinfo` file, it is the number in the first line that starts with `Pid:`; a file without such a line is no pidfd's (`ENOTTY`), `0` is a process of another pid namespace (`EREMOTE`) and `-1` one that is gone (`ESRCH`) | code only | `login::fdinfo_pid` | `login::fdinfo_pid` | proved | not recorded |
| What was read about the process of a pidfd is accepted if and only if the pidfd names the same process afterwards; where it names another, the answer is `ESRCH` | code only | `login::pidfd_verify` | `login::pidfd_verify` | proved | not recorded |
| A value is the last one assigned to its key in the file, as `parse_env_file()` reads it | code only | | `login::lookup` | wanted | - |
| The words of a list are the words of the value between white space, in order, with nothing lost | code only | | `login::uid_array`, `login::session_extra_device_access`, `login::seat_sessions`, `login::machine_ifindices` | wanted | - |
