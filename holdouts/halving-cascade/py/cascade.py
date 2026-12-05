"""Measurements for the three halving-cascade holdouts (README.md in this folder). Trusted computation: c/cascade.c is a
plain cell-by-cell simulator; this script reads its output.

usage: python3 holdouts/halving-cascade/py/cascade.py [STEPS] [T0]      (default 1e9 steps, period checks from step 2e7)
  prints, per machine: the driver check (the first big blocks of the tape, their shape and their growth over one
  period), the depth skeleton of the sweeps, and the wall entries; writes py/cascade-STEPS.json.
"""
import json
import os
import subprocess
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
MACHINES = ["1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF",
            "1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC",
            "1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE"]
BIG = 100      # a block counts as big when its alternating stretch has at least this many cells


def binary():
    exe = os.path.join("/tmp", "cascade_bin")
    src = os.path.join(HERE, "..", "c", "cascade.c")
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(["gcc", "-O2", "-o", exe, src], check=True)
    return exe


def run(m, steps, mode):
    p = subprocess.Popen([binary(), m, str(steps), mode], stdout=subprocess.PIPE, text=True)
    for line in p.stdout:
        yield line.split()
    p.wait()


def driver(m, steps, t0, nbig_max=7):
    """For k = 3..nbig_max: the prefix of the defect list up to the k-th big block (big counts replaced by N) and
    the counts of those big blocks. Smallest period of the shape sequence and the growth of the counts over it."""
    shapes = {k: [] for k in range(3, nbig_max + 1)}
    vals = {k: [] for k in range(3, nbig_max + 1)}
    for f in run(m, steps, "defects"):
        if f[0] == "HALT":
            raise SystemExit(f"{m} halted at {f[1]}")
        if int(f[0]) < t0:
            continue
        ent = f[2:]
        sh, v = [], []
        for x in ent:
            n = int(x[:-1])
            if n >= BIG:
                sh.append("N" + x[-1]); v.append(n)
                k = len(v)
                if k in shapes:
                    shapes[k].append(" ".join(sh)); vals[k].append(tuple(v))
                if k == nbig_max:
                    break
            else:
                sh.append(x)
    out = {}
    for k in shapes:
        s, v = shapes[k], vals[k]
        per = next((p for p in range(1, 2049) if all(s[j] == s[j - p] for j in range(p, len(s)))), None)
        if per is None:
            out[k] = {"period": None, "records": len(s)}
            continue
        inc = Counter(tuple(b - a for a, b in zip(v[j - per], v[j])) for j in range(per, len(v)))
        out[k] = {"period": per, "records": len(s), "growth": [list(g) + [c] for g, c in inc.most_common(3)],
                  "last": list(v[-1])}
    return out


def depth(m, steps, t0):
    d = [int(f[1]) for f in run(m, steps, "depth") if f[0] != "HALT" and int(f[0]) >= t0]
    n = len(d)
    shallow = [x if x < 15 else None for x in d]
    # the skeleton: the depths of the shallow sweeps, in a period of 16, aligned on the first sweep of depth 13
    i0 = next(i for i in range(n) if d[i] == 14 and d[i + 2] == 9)  # start the period at the pattern 14, 8, 9
    sk = shallow[i0:i0 + 16]
    agree = sum(1 for i in range(i0, n) if shallow[i] == sk[(i - i0) % 16]) / (n - i0)
    hist = Counter(d)
    tail = {t: sum(c for x, c in hist.items() if x >= t) / n for t in (15, 18, 22, 30, 50, 100, 150)}
    return {"sweeps": n, "skeleton": ["deep" if x is None else x for x in sk], "skeleton_agreement": agree,
            "shallow": {x: hist[x] / n for x in sorted(hist) if x < 15}, "tail": tail}


def walls(m, steps):
    res = {}
    for f in run(m, steps, "walls"):
        if f[0] == "HALT":
            raise SystemExit(f"{m} halted at {f[1]}")
        k, side = f[1], f[3].rstrip(":")
        res[f"0^{k} from {side}"] = {x.split("=")[0]: int(x.split("=")[1]) for x in f[4:] if x.split("=")[1] != "0"}
    return res


def main():
    steps = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 9
    t0 = int(float(sys.argv[2])) if len(sys.argv) > 2 else 2 * 10 ** 7
    allres = {}
    for m in MACHINES:
        r = {"driver": driver(m, steps, t0), "depth": depth(m, steps, t0), "walls": walls(m, steps)}
        allres[m] = r
        print(m)
        for k, x in r["driver"].items():
            print(f"  first {k} big blocks: period {x['period']} over {x['records']} sweeps, growth per period "
                  f"{x.get('growth')}, last {x.get('last')}")
        dd = r["depth"]
        print(f"  {dd['sweeps']} sweeps; skeleton {dd['skeleton']} (agreement {dd['skeleton_agreement']:.6f}); "
              f"tail {dd['tail']}")
        print("  walls:", {k: v for k, v in r["walls"].items() if v})
    with open(os.path.join(HERE, f"cascade-{steps:.0e}.json".replace("+", "")), "w") as f:
        json.dump({"steps": steps, "t0": t0, "big": BIG, "machines": allres}, f, indent=1)


if __name__ == "__main__":
    main()
