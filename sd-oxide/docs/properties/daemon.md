# Properties of `daemon`

The columns and the statuses are explained in [README.md](README.md).

`daemon` (in `libsystemd`) is the pure part of sd-daemon: what the
environment variables mean, the addresses `$NOTIFY_SOCKET` can name,
the control message a notification carries, and the comparisons of
socket addresses. The system calls around it are in
`libsystemd::sd_daemon` and `libsystemd::sys`, outside Verus.

| Property | Source | Proved by | Covers | Status | Inspected |
|---|---|---|---|---|---|
| A positive number of descriptors is reported only if `$LISTEN_PID` is this process, `$LISTEN_PIDFDID`, where set and where the process knows its own, is its pidfd inode number, and the number is `$LISTEN_FDS`; with `$LISTEN_PID` unset or naming another process the answer is 0 | sd_listen_fds(3), Notes | `daemon::listen_decide` | `daemon::listen_decide` | proved | not recorded |
| The number of descriptors is never so large that `SD_LISTEN_FDS_START` plus it overflows an `int` | code only | `daemon::listen_decide` | `daemon::listen_decide` | proved | not recorded |
| There are as many names as descriptors: the names of `$LISTEN_FDNAMES` if it has that many, `unknown` for each if it is unset, and `-EINVAL` if it has another number | sd_listen_fds(3), Description | `daemon::listen_names` | `daemon::listen_names` | proved | not recorded |
| `$LISTEN_FDNAMES` is a colon-separated list of names: v263 also drops each backslash, keeps the character after it even if that is a colon, and fails on a backslash at the end; we follow the code | sd_listen_fds(3), Description | | `daemon::split_names` | contradicted | not recorded |
| The watchdog is reported as enabled only with `$WATCHDOG_USEC` a positive number that is not the largest, and `$WATCHDOG_PID` unset or this process; then the interval is that number | sd_watchdog_enabled(3), Description | `daemon::watchdog_decide` | `daemon::watchdog_decide` | proved | not recorded |
| `$NOTIFY_SOCKET` starting with `/` is that path with its NUL, starting with `@` the abstract name after it without one; a string that starts with neither is not an `AF_UNIX` address, and one that does not fit `sun_path` is an error | sd_notify(3), Notes | `daemon::unix_address`, `daemon::notify_address` | `daemon::unix_address`, `daemon::notify_address` | proved | not recorded |
| The control buffer of a notification has exactly the size of its messages: `CMSG_SPACE` of the descriptors, if any, plus that of the credentials, if any | code only | `daemon::control` | `daemon::control` | proved | not recorded |
| A pid from the environment is used only if it is positive and fits `pid_t` | code only | `daemon::pid_of` | `daemon::pid_of` | proved | not recorded |
| The bytes of the control buffer are the `cmsghdr` layout of the kernel | code only | `daemon::control` | `daemon::control` | proved | not recorded |
| `sd_is_socket_sockaddr()` and `sd_is_socket_inet()` say 1 exactly for the same address family, address and, where given, port | sd_is_fifo(3), Description | | `daemon::sockaddr_match`, `daemon::inet_match` | wanted | - |
