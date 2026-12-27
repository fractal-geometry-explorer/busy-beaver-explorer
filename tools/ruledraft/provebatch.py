#!/usr/bin/env python3
"""autoprove.py over a list, 4 at a time, results as OUTDIR/MACHINE.json (rules with their Lean text):
    provebatch.py LIST OUTDIR [--budget 180] [--steps 1e9] [--events 20000]
Lean files are not written here; report.py --lean writes and checks them."""
import argparse
import json
import os
import sys
import traceback
from concurrent.futures import ProcessPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import autoprove  # noqa: E402


def one(args):
    m, out, budget, steps, nev = args
    pj = os.path.join(out, m + ".json")
    if os.path.exists(pj):
        return m, "cached"
    try:
        r = autoprove.autoprove(m, steps, nev, time_budget=budget)
    except Exception:
        r = {"machine": m, "error": traceback.format_exc()[-2000:], "proved": []}
    with open(pj + ".tmp", "w") as f:
        json.dump(r, f, indent=1)
    os.replace(pj + ".tmp", pj)
    return m, "%s %s/%s" % (len(r.get("proved", [])), r.get("covered"), r.get("pairs"))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("list")
    ap.add_argument("out")
    ap.add_argument("--budget", type=float, default=180)
    ap.add_argument("--steps", type=float, default=1e9)
    ap.add_argument("--events", type=int, default=20000)
    ap.add_argument("-j", type=int, default=4)
    a = ap.parse_args()
    ms = [l.split()[0] for l in open(a.list) if l.strip() and not l.startswith("#")]
    os.makedirs(a.out, exist_ok=True)
    with ProcessPoolExecutor(a.j) as ex:
        for m, v in ex.map(one, [(m, a.out, a.budget, a.steps, a.events) for m in ms]):
            print(v, m, flush=True)


if __name__ == "__main__":
    main()
