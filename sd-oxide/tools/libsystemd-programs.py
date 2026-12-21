#!/usr/bin/env python3
# SPDX-License-Identifier: LGPL-2.1-or-later
"""Real programs on the Rust sd-daemon and sd-id128, next to the same
programs on v263's C.

    libsystemd-programs.py REF_BUILD SWAPPED_BUILD

REF_BUILD is a build directory of this tree without -Dsd-oxide=true (its
libsystemd.so.0 and its programs are upstream's C), SWAPPED_BUILD one with
it. The Rust libsystemd.so.0 is target/libsystemd/, from
tools/build-libsystemd.sh. Three kinds of runs, each once per side:

  1. man/id128-app-specific.c, upstream's example for sd_id128_get_app_
     specific(3), linked against the partial Rust library alone, with
     LD_LIBRARY_PATH naming upstream's library and then ours.
  2. systemd-notify of REF_BUILD and of SWAPPED_BUILD (where sd_notify()
     and friends inside libsystemd-shared are the Rust ones), with a
     datagram socket of this script as $NOTIFY_SOCKET.
  3. systemd-socket-activate of REF_BUILD and of SWAPPED_BUILD starting
     tools/oracle/libsystemd-example.c, a service that uses sd-daemon and
     sd-id128 only, with upstream's library and with ours.

A run is what the program printed, its exit status, and what arrived on
the notification socket (message, number of descriptors, whether the
credentials are the sender's). Each run on the Rust side is compared with
the same run on the C side. Prints "programs: N runs compared, M
differences" and exits 1 if M is not 0.
"""
import os, re, socket, struct, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SRC = os.path.dirname(ROOT)


def receive(sock):
    """Drain a SO_PASSCRED datagram socket: one line per message."""
    out = []
    sock.setblocking(False)
    while True:
        try:
            data, anc, flags, _ = sock.recvmsg(65536, 4096)
        except BlockingIOError:
            break
        fds, cred = 0, "none"
        for level, kind, payload in anc:
            if level == socket.SOL_SOCKET and kind == socket.SCM_RIGHTS:
                got = struct.unpack("%di" % (len(payload) // 4), payload)
                fds += len(got)
                for fd in got:
                    os.close(fd)
            elif level == socket.SOL_SOCKET and kind == socket.SCM_CREDENTIALS:
                pid, uid, gid = struct.unpack("3i", payload)
                cred = "uid=%s gid=%s" % ("self" if uid == os.getuid() else "other", "self" if gid == os.getgid() else "other")
        out.append("message %r fds=%d cred=%s" % (data, fds, cred))
    return out


def notify_socket(path):
    s = socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM)
    s.bind(path)
    s.setsockopt(socket.SOL_SOCKET, socket.SO_PASSCRED, 1)
    return s


def run(argv, env, tmp, connect=None, stdin=None):
    """One run: stdout+stderr, exit status and the notifications."""
    path = os.path.join(tmp, "notify")
    if os.path.exists(path):
        os.unlink(path)
    sock = notify_socket(path)
    full = {"PATH": os.environ["PATH"], "NOTIFY_SOCKET": path, "SYSTEMD_LOG_LEVEL": "err"}
    full.update(env)
    p = subprocess.Popen(argv, env=full, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, pass_fds=())
    answer = None
    if connect:
        for _ in range(200):
            try:
                c = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                c.connect(connect)
                c.settimeout(10)
                answer = c.recv(100)
                c.close()
                break
            except (FileNotFoundError, ConnectionRefusedError):
                c.close()
                time.sleep(0.02)
    out, _ = p.communicate(timeout=30)
    text = out.decode(errors="replace").replace(tmp, "$TMP")
    lines = ["$ " + " ".join(a.replace(tmp, "$TMP") for a in argv[1:]), text.rstrip("\n"), "[exit status %d]" % p.returncode]
    if answer is not None:
        lines.append("client read %r" % answer)
    # The time of a reload differs from run to run.
    lines += [re.sub(r"MONOTONIC_USEC=[0-9]+", "MONOTONIC_USEC=N", m) for m in receive(sock)]
    sock.close()
    return "\n".join(lines)


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    ref, swapped = (os.path.abspath(a) for a in sys.argv[1:])
    ours = os.path.join(ROOT, "target", "libsystemd")
    for need in (os.path.join(ours, "libsystemd.so.0"), os.path.join(ref, "libsystemd.so.0"),
                 os.path.join(ref, "systemd-notify"), os.path.join(swapped, "systemd-socket-activate")):
        if not os.path.exists(need):
            sys.exit("libsystemd-programs.py: %s is missing" % need)
    compared, differences = 0, 0
    with tempfile.TemporaryDirectory(prefix="sdo-programs-") as tmp:
        cc = os.environ.get("CC", "cc")
        # Linked against the Rust library alone: a symbol it lacks fails here.
        link = ["-I" + os.path.join(SRC, "src"), "-L" + ours, "-lsystemd"]
        app = os.path.join(tmp, "id128-app-specific")
        service = os.path.join(tmp, "example-service")
        # The example prints its ID without looking at the return value.
        # Where there is no /etc/machine-id the call fails and that is an
        # uninitialized variable; initialized to a pattern, it shows that
        # neither side wrote to it.
        subprocess.check_call([cc, "-ftrivial-auto-var-init=pattern", "-o", app, os.path.join(SRC, "man", "id128-app-specific.c")] + link)
        subprocess.check_call([cc, "-o", service, os.path.join(HERE, "oracle", "libsystemd-example.c")] + link)

        def both(title, c_side, rust_side):
            nonlocal compared, differences
            a, b = c_side(), rust_side()
            compared += 1
            print("== %s" % title)
            print(b)
            if a != b:
                differences += 1
                print("-- DIFFERENT with upstream's C:")
                print(a)

        # 1. The man page example.
        for extra in ({}, {"INVOCATION_ID": "0123456789abcdef0123456789abcdef"}):
            both("man/id128-app-specific.c %s" % (extra or ""),
                 lambda: run([app], dict(extra, LD_LIBRARY_PATH=ref), tmp),
                 lambda: run([app], dict(extra, LD_LIBRARY_PATH=ours), tmp))

        # 2. systemd-notify.
        # --no-block: without it systemd-notify waits five seconds for the
        # manager to answer its barrier, which nobody does here; one run
        # does wait, for sd_notify_barrier()'s timeout.
        nb = "--no-block"
        for args in ([nb, "--ready"], [nb, "--ready", "--status=up and running"], [nb, "--stopping"], [nb, "--reloading"],
                     [nb, "WATCHDOG=1", "X=y"], [nb, "--status=%s %d %n"], ["--booted"], [nb, "--pid=1", "--ready"],
                     [nb, "--fd=0", "--fdname=stdin", "FDSTORE=1"], ["--ready"], []):
            both("systemd-notify %s" % " ".join(args),
                 lambda: run([os.path.join(ref, "systemd-notify")] + args, {}, tmp),
                 lambda: run([os.path.join(swapped, "systemd-notify")] + args, {}, tmp))
        # Without a socket, and with one nobody listens on.
        for env in ({"NOTIFY_SOCKET": ""}, {"NOTIFY_SOCKET": os.path.join(tmp, "missing")}, {"NOTIFY_SOCKET": "@sdo-nobody-%d" % os.getpid()}):
            both("systemd-notify --ready with NOTIFY_SOCKET=%s" % env["NOTIFY_SOCKET"].replace(tmp, "$TMP"),
                 lambda: run([os.path.join(ref, "systemd-notify"), "--ready"], env, tmp),
                 lambda: run([os.path.join(swapped, "systemd-notify"), "--ready"], env, tmp))

        # 3. A socket-activated service.
        listen = os.path.join(tmp, "listen")
        for args in (["-l", listen], ["-l", listen, "--fdname=web"], ["-l", listen, "-l", listen + "2", "--fdname=web:db"],
                     ["-l", listen, "--fdname=a\\b"]):
            def activate(build, lib):
                for p in (listen, listen + "2"):
                    if os.path.exists(p):
                        os.unlink(p)
                return run([os.path.join(build, "systemd-socket-activate")] + args + ["-E", "LD_LIBRARY_PATH=" + lib, "-E", "NOTIFY_SOCKET", "-E", "WATCHDOG_USEC", service],
                           {"WATCHDOG_USEC": "3000000"}, tmp, connect=listen).replace(lib, "$LIB")
            both("systemd-socket-activate %s example-service" % " ".join(a.replace(tmp, "$TMP") for a in args),
                 lambda: activate(ref, ref), lambda: activate(swapped, ours))
    print("programs: %d runs compared, %d differences" % (compared, differences))
    sys.exit(1 if differences else 0)


if __name__ == "__main__":
    main()
