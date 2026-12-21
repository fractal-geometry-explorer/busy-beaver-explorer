#!/usr/bin/env python3
"""Deeper native bounds for the checked accelerated simulator (TM/RSim.lean), one share of the machines.

For each machine: (1) sweep: the compiled run of `run_ok` (rsim2, a variant of tools/lean/sweep/RSimSweep.lean that
prints log10 of the steps reached every 30 s) for SWEEP seconds; (2) check: E = a round number just below the
exponent reached, `holdouts/rsim_deep.py MACHINE E`, then the machine's `lean/check_big.sh` (native_decide with
compiled code loaded).  Each phase's result is saved by longrun before the next starts.

usage: deepjob.py SHARE NSHARES [--verify]
env: DJ_WT (a worktree of busy-beaver-explorer, own per share), DJ_SWEEP (default rsim2 path), DJ_SECS (600)
"""
import os, re, subprocess, sys, time
import longrun

share, nsh = int(sys.argv[1]), int(sys.argv[2])
machines = [l.strip() for l in open("machines.txt") if l.strip()][share::nsh]
WT = os.environ.get("DJ_WT", "/home/user/wt%d" % share)
SWEEP = os.environ.get("DJ_SWEEP", "/home/user/sw/rsim2")
SECS = int(os.environ.get("DJ_SECS", "600"))
st = longrun.load(default={"res": {}})
if "--verify" in sys.argv:
    for m, r in st["res"].items():
        assert m in machines and isinstance(r, dict)
    assert os.path.isdir(WT) and os.access(SWEEP, os.X_OK), "worktree or sweep binary missing on this machine"
    print("verify ok", len(st["res"])); sys.exit(0)


def prog():
    done = sum(1 for r in st["res"].values() if "check" in r)
    return "%d/%d checked; last %s" % (done, len(machines), list(st["res"].items())[-1] if st["res"] else "-")


def wait_out():  # not enough time left in this chunk for a phase: idle until the wrapper ends the chunk
    longrun.save(st, progress="waiting for chunk end; " + prog())
    while True:
        time.sleep(30)


def rnd(e):  # a round number below e
    if e < 100:
        return e
    p = 10 ** (len(str(e)) - 3)
    return e // p * p


for m in machines:
    r = st["res"].setdefault(m, {})
    if "sweep" not in r:
        if longrun.time_left() < SECS + 120:
            wait_out()
        out = subprocess.run([SWEEP, m, str(SECS), "30"], capture_output=True, text=True).stdout
        curve = [(int(a), int(b)) for a, b in re.findall(r"^t (\d+) log10 (\d+)", out, re.M)]
        last = out.strip().splitlines()[-1]
        r["sweep"] = {"curve": curve, "final": last, "log10": int(re.search(r"log10 (\d+)", last).group(1)),
                      "halted": "halted true" in last, "stuck": "stuck true" in last}
        longrun.save(st, progress=prog())
    if "check" not in r:
        if r["sweep"]["halted"] or r["sweep"]["stuck"]:
            r["check"] = {"skipped": "halted/stuck in sweep"}
            longrun.save(st, progress=prog()); continue
        e = rnd(r["sweep"]["log10"] - 1)
        if longrun.time_left() < SECS + 300:
            wait_out()
        subprocess.run(["python3", "holdouts/rsim_deep.py", m, str(e), "--force"], cwd=WT, check=True, capture_output=True)
        t0 = time.time()
        p = subprocess.run(["holdouts/%s/lean/check_big.sh" % m], cwd=WT, capture_output=True, text=True,
                           timeout=SECS * 3)
        sec = re.findall(r"^\s+(\d+) s$", p.stdout, re.M)
        r["check"] = {"E": e, "ok": p.returncode == 0 and "ALL CHECKED" in p.stdout, "rc": p.returncode,
                      "lean_s": int(sec[-1]) if sec else None, "wall_s": round(time.time() - t0),
                      "tail": (p.stdout + p.stderr)[-600:]}
        longrun.save(st, progress=prog())
longrun.save(st, progress="DONE " + prog())
print("DONE")
