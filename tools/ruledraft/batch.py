#!/usr/bin/env python3
"""Run ruledraft.py (or deepview.py with --deep SECONDS) over a list of machines, 4 at a time:
    batch.py LIST OUTDIR [--steps 1e9] [--events 20000] [--deep 60]"""
import argparse
import json
import os
import sys
import traceback
from concurrent.futures import ProcessPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ruledraft  # noqa: E402

DEEP = False


def one(args):
    m, out, steps, nev, deep = args
    pj = os.path.join(out, m + ".json")
    if os.path.exists(pj):
        return m, "cached"
    try:
        if deep:
            import deepview
            r = deepview.deep(m, 20, deep, 4000)
        else:
            r = ruledraft.draft(m, steps, nev)
    except Exception:
        r = {"machine": m, "verdict": "error", "error": traceback.format_exc()[-2000:]}
    with open(pj + ".tmp", "w") as f:
        json.dump(r, f, indent=1, default=str)
    os.replace(pj + ".tmp", pj)
    if "error" not in r and not deep:
        with open(os.path.join(out, m + ".md"), "w") as f:
            f.write(ruledraft.to_md(r) + "\n")
    return m, r.get("verdict")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("list")
    ap.add_argument("out")
    ap.add_argument("--steps", type=float, default=1e9)
    ap.add_argument("--events", type=int, default=20000)
    ap.add_argument("-j", type=int, default=4)
    ap.add_argument("--deep", type=float, default=0, help="seconds of accelerated run per machine (deepview.py)")
    a = ap.parse_args()
    ms = [l.split()[0] for l in open(a.list) if l.strip() and not l.startswith("#")]
    os.makedirs(a.out, exist_ok=True)
    ruledraft.build()
    with ProcessPoolExecutor(a.j) as ex:
        for m, v in ex.map(one, [(m, a.out, a.steps, a.events, a.deep) for m in ms]):
            print(v, m, flush=True)


if __name__ == "__main__":
    main()
