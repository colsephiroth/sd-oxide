# Upstream's integration tests, with the Rust linked in and without

These scripts run systemd's own integration tests (`test/integration-tests`,
112 tests at v263) twice: on an image built from this tree as upstream
builds it ("off"), and on one built with `-Dsd-oxide=true` ("on"), where the
Rust ports replace the C functions. Each test boots its own QEMU/KVM guest.
`compare.py` then sets the two side by side.

A test that fails the same way on both says something about the environment
or about upstream. A test that differs is a finding about sd-oxide until it
is explained.

**This is a manual step.** It is not in CI, not in any workflow, and no
runner is set up for it. It is not part of the gate either: the `vm` step of
`tools/gate.sh` reports `skip` unless `GATE_VM_TESTS` names a program, and
these scripts are not such a program, they run inside the pod and need
arguments. Somebody runs them by hand when a change touches swapped code
that a booted system uses.

## Before you start

- **The pod is privileged.** mkosi needs mounts and namespaces as root, and
  QEMU needs `/dev/kvm`. A privileged container is root on the node for
  anyone who can exec into it. Run it only on a cluster you own, and delete
  the namespace when you are done. `pod.yaml` mounts nothing else of the
  node, gives the pod no service account token and does not use the host's
  network, PID or IPC namespaces.
- The node needs KVM. The pod may use up to 12 CPUs and 8 GiB; the scripts
  run everything at the lowest CPU and I/O priority on CPUs 0 to 9
  (`CPUS=0-3` narrows that).
- About 35 GB of disk for the two trees and images. `pod.yaml` asks for the
  storage class `local-path`; change it if your cluster has another.
- The build downloads Arch packages, crates and mkosi. The guests of the
  smoke boots have no network.

## Running it

From this directory, with `kubectl` pointing at the cluster:

    kubectl apply -f pod.yaml
    kubectl -n sd-oxide-mkosi wait --for=condition=Ready pod/mkosi --timeout=5m
    alias in-pod='kubectl -n sd-oxide-mkosi exec -i mkosi --'
    in-pod mkdir -p /work/scripts
    tar -cf - *.sh compare.py | in-pod tar -xf - -C /work/scripts

    in-pod /work/scripts/setup.sh             # or: setup.sh BRANCH, setup.sh COMMIT
    in-pod /work/scripts/build.sh off
    in-pod /work/scripts/build.sh on          # after off: it starts from a copy
    in-pod /work/scripts/smoke.sh RUN 3       # three boots of each image
    in-pod /work/scripts/run-tests.sh RUN     # the whole suite
    in-pod /work/scripts/compare.py /work/results/RUN

`RUN` is any name for this run. `run-tests.sh RUN TEST-01-BASIC TEST-07-PID1`
runs only those tests.

The commit has to be on GitHub: the pod clones it from there.

The long steps should not depend on your terminal. Start them detached, with
a log on the volume:

    in-pod bash -c 'setsid nohup /work/scripts/run-tests.sh RUN > /work/RUN.log 2>&1 < /dev/null &'

- **Progress:** `in-pod tail /work/results/RUN/progress.log`. The last line is
  `TESTS-RUN-DONE` when it has finished. `compare.py` works at any time and
  lists what has not run.
- **Stop:** `in-pod touch /work/stop` ends the run after the current test;
  remove the file before the next run. Deleting the pod stops everything at
  once and keeps `/work`.
- **Continue:** the same command again. Tests that have a result are skipped.
- **Do not run past a time:** `NOT_AFTER=$(date -d 'tomorrow 02:30' +%s)` in
  the environment of `run-tests.sh` starts no test after that. One test can
  take 30 minutes, one of them 60, before meson ends it.
- **After the node restarted** the pod is in `Error`. Delete the pod (not the
  namespace or the volume), apply `pod.yaml` again and run `setup.sh COMMIT`
  with the commit in `/work/commit`: the pod's own files are gone, `/work` is
  not. The builds need not be repeated.

How long it takes, on a 32-CPU node with the limits above (2026-12-22):
setup and both builds from nothing 9 minutes, a smoke boot about 15 seconds,
the tests from 6 seconds to several minutes each on each variant. The whole
suite is a matter of hours; see `results/` for the durations measured.

To test a newer commit, run `setup.sh` and both `build.sh` again. They reuse
the trees. Remove `/work/off` and `/work/on` first for a build from nothing.

When you are done: `kubectl delete namespace sd-oxide-mkosi`. That deletes the
volume with all results, so copy what you want to keep first.

## Reading the comparison

`compare.py` prints Markdown and exits with 0 when no test differs, 1 when
one does and 2 when there is nothing to compare.

- **Tests that differ between off and on**: the result, or that of a subtest,
  is not the same. Repeat the test under another `RUN` name first, a few times
  on both: many of these tests depend on timing. If it keeps differing, read
  `/work/results/RUN/VARIANT/TEST.log` and the journal of the failed test in
  `VARIANT/journal/`.
- **FAIL, TIMEOUT or skip on both**: not caused by sd-oxide. Upstream's tests
  skip themselves when the guest or the host lacks something.
- **Not run on both**: no conclusion.
- **Waited for a job**, in the table of smoke boots: the boot succeeded, but
  the console showed systemd waiting for that job.
  `dbus-broker.service/stop`, 90 seconds in the initrd, is known and happens
  on both variants in about one boot of ten. sd-oxide is not the cause.

`--all` adds every test with its duration.

## Results

A summary of each run worth keeping is committed as `results/DATE.md`: the
output of `compare.py`, the commit, and what was found about each
difference. Logs and journals stay out of the repository.
