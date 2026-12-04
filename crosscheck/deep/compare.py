"""Compare one recorded accelerated run with the checked simulator at the same exact step counts.

  1. engine_points.py replays the run of holdouts/accel_runs.json and reports (steps, configuration hash) after
     each chunk of macro steps;
  2. lean/out/rsim_dump runs the checked simulator of tools/lean/TM/RSim.lean to exactly each of those step counts
     (RSimExact.lean) and reports the hash of the configuration it proves there;
  3. the two lists are compared.

usage: python3 compare.py MACHINE [--run I] [--engine-seconds S] [--rsim-seconds S] [--points N] [--out FILE]
writes one JSON line: machine, tool, the deepest step count the engine reached, how many points matched, the deepest
matched point (log10), mismatches, points the checked simulator did not reach in its time.
"""
import json
import math
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from engine_points import runs_of, points, reg_points, ROOT  # noqa: E402


def lg(n):
    return math.log10(n) if n < 10 ** 300 else n.bit_length() * math.log10(2)


def compare(m, opt):
    """opt: --run I (a run of accel_runs.json) or --reg 1 (the record of regaccel.json), and the limits"""
    if opt.get("--reg"):
        rec = json.load(open(os.path.join(ROOT, "holdouts", "regaccel.json")))[m]
        run = {"tool": "regaccel.py", "log10": rec["digits"] - 1, "K": rec["K"], "orient": rec["orient"],
               "seconds": rec["seconds"]}
        ri = None
    else:
        rs = runs_of(m)
        ri = int(opt.get("--run", len(rs) - 1))
        run = rs[ri]
    t0 = time.time()
    pts = []
    endline = []

    def out(line):
        if line.startswith("E "):
            a = line.split()
            pts.append((int(a[1], 16), a[2], int(a[3])))
        else:
            endline.append(line)
    try:
        if opt.get("--reg"):
            reg_points(m, rec, min(float(rec["seconds"]), float(opt.get("--engine-seconds", 3600))), out)
        else:
            points(m, run, int(opt.get("--points", 60)), float(opt.get("--engine-seconds", 3600)), out)
    except Exception as e:                       # report, do not hide
        endline.append("ENGINE-ERROR %r" % e)
    te = time.time() - t0
    tf = "/tmp/cmp_targets_%d_%d.txt" % (os.getpid(), int(time.time() * 1000))
    with open(tf, "w") as f:
        for n in sorted(set(p[0] for p in pts)):
            f.write(hex(n) + "\n")
    t1 = time.time()
    r = subprocess.run([os.path.join(HERE, "lean", "out", "rsim_dump"), m, opt.get("--rsim-seconds", "3600"), "@" + tf],
                       capture_output=True, text=True)
    tr = time.time() - t1
    got = {}
    fails = []
    for line in r.stdout.splitlines():
        a = line.split()
        if line.startswith("T ") and len(a) >= 3:
            if a[2] == "FAIL":
                fails.append(line[:300])
            else:
                got[int(a[1], 16)] = a[2]
    # the direct simulator for the shallow points
    dmax = int(float(opt.get("--direct-max", "1e11")))
    dpts = sorted(set(p[0] for p in pts if p[0] <= dmax))
    dgot = {}
    td = 0
    if dpts:
        exe = os.path.join(HERE, "out", "dsim")
        if not os.path.exists(exe):
            subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(HERE, "dsim.c")], check=True)
        with open(tf, "w") as f:
            for n in dpts:
                f.write(hex(n) + "\n")
        t2 = time.time()
        d = subprocess.run([exe, m, tf], capture_output=True, text=True)
        td = time.time() - t2
        os.remove(tf)
        for line in d.stdout.splitlines():
            a = line.split()
            if line.startswith("T "):
                dgot[int(a[1], 16)] = a[2]
    if os.path.exists(tf):
        os.remove(tf)
    dmatch = [p for p in pts if p[0] in dgot and dgot[p[0]] == p[1]]
    dbad = [p for p in pts if p[0] in dgot and dgot[p[0]] != p[1]]
    rdbad = [n for n in dgot if n in got and got[n] != dgot[n]]
    match = [p for p in pts if got.get(p[0]) == p[1]]
    bad = [p for p in pts if p[0] in got and got[p[0]] != p[1]]
    unreached = [p for p in pts if p[0] not in got]
    res = {
        "machine": m, "run": ri, "tool": run["tool"], "claim_log10": run["log10"],
        "replay_reached_claim": bool(pts) and lg(max(p[0] for p in pts)) >= run["log10"] - 0.001,
        "engine_points": len(pts), "engine_end": " ".join(endline)[:300],
        "engine_log10": round(lg(max(p[0] for p in pts)), 3) if pts else None,
        "matched": len(match), "deepest_match_log10": round(lg(max(p[0] for p in match)), 3) if match else None,
        "mismatch": [(round(lg(p[0]), 3), p[2]) for p in bad],
        "unreached": len(unreached), "rsim_fail": fails[:3],
        "direct_matched": len(dmatch), "direct_deepest_log10": round(lg(max(p[0] for p in dmatch)), 3) if dmatch else None,
        "direct_mismatch": [(round(lg(p[0]), 3), p[2]) for p in dbad], "rsim_vs_direct_mismatch": len(rdbad),
        "engine_s": round(te), "rsim_s": round(tr), "direct_s": round(td),
    }
    return res


def main(argv):
    sys.set_int_max_str_digits(0)
    m = argv[0]
    opt = {argv[i]: argv[i + 1] for i in range(1, len(argv) - 1) if argv[i].startswith("--")}
    res = compare(m, opt)
    line = json.dumps(res)
    print(line, flush=True)
    if "--out" in opt:
        with open(opt["--out"], "a") as f:
            f.write(line + "\n")


if __name__ == "__main__":
    main(sys.argv[1:])
