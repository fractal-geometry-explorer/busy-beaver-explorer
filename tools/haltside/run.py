"""Run the untouched-tape check on every open holdout and write holdouts/HALT_SIDE.md.

usage: python3 tools/haltside/run.py [STEPS]     (default 10^9 steps for the visits; about 3 minutes on 4 cores)
"""
import concurrent.futures as cf
import glob
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.join(HERE, "..", "..", "holdouts")
WIDTHS, CONFS = range(2, 15), "4000000"


def closure(m):
    for n in WIDTHS:
        p = subprocess.run([TMP + "/haltside", m, str(n), CONFS], capture_output=True, text=True)
        if p.returncode == 0:
            size, r, l = re.search(r"CLOSED (\d+) R(\d+) L(\d+)", p.stdout).groups()
            return n, int(size), [s for s, c in (("L", l), ("R", r)) if c != "0"]
        if p.returncode == 2:
            return None
    return None


def visits(m, side, steps):
    out = subprocess.run([TMP + "/side", m, side, steps], capture_output=True, text=True).stdout.split()
    return list(map(int, out[2:]))


if __name__ == "__main__":
    steps = sys.argv[1] if len(sys.argv) > 1 else "1000000000"
    TMP = tempfile.mkdtemp()
    subprocess.run(["g++", "-O2", "-o", TMP + "/haltside", HERE + "/haltside.cpp"], check=True)
    subprocess.run(["gcc", "-O2", "-o", TMP + "/side", HERE + "/side.c"], check=True)
    status = {}
    for f in glob.glob(os.path.join(HOLD, "1RB*", "status.json")):
        d = json.load(open(f))
        if d.get("decision") == "open":
            status[d["machine"]] = d.get("halting_odds", {}).get("outlook", "unknown")
    ms = sorted(status)
    with cf.ThreadPoolExecutor(os.cpu_count()) as ex:
        found = [(m, *r) for m, r in zip(ms, ex.map(closure, ms)) if r]
        jobs = [(m, s) for m, _, _, sides in found for s in sides]
        seen = dict(zip(jobs, ex.map(lambda j: visits(*j, steps), jobs)))
    rows = []
    for m, n, size, sides in found:
        v = [seen[m, s] for s in sides]
        rows.append((max(x[2] for x in v), max(x[1] for x in v),
                     f"| `{m}` | {', '.join(sides)} | {n} | {size:,} | " + " | ".join(
                         "; ".join(f"{x[i]:,}" for x in v) for i in (1, 2, 3, 0)) + f" | {status[m]} |"))
    rows.sort()
    text = open(os.path.join(HERE, "table.md.in")).read()
    text = text.replace("@OPEN@", str(len(ms))).replace("@PASS@", str(len(rows))).replace("@STEPS@", f"{int(steps):,}")
    open(os.path.join(HOLD, "HALT_SIDE.md"), "w").write(text.replace("@ROWS@", "\n".join(r[2] for r in rows)))
    print(len(ms), "open machines,", len(rows), "can only halt on untouched tape")
