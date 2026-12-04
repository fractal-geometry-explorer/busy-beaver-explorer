#!/usr/bin/env python3
"""Run the rsys screens (N1 cycles, abstract reachability) on many files and write one JSON line per (file, screen).

usage: python3 tools/rsys/screen.py OUT.jsonl FILE... [--jobs J] [--timeout S]
"""
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
SCREENS = [("cycles", ["-n", "20000"]),
           ("absint", ["-T", "8", "-m", "8", "--max-states", "200000"]),
           ("absint", ["-T", "12", "-m", "12", "--max-states", "200000"]),
           ("absint", ["-T", "16", "-m", "24", "--max-states", "200000"]),
           ("absint", ["-T", "8", "-m", "32", "--max-states", "200000"])]


def one(job):
    f, (cmd, args), timeout = job
    try:
        p = subprocess.run([sys.executable, os.path.join(HERE, "rsys.py"), cmd, f] + args, capture_output=True,
                           text=True, timeout=timeout)
        try:
            res = json.loads(p.stdout)
        except json.JSONDecodeError:
            res = {"error": (p.stderr or p.stdout)[-400:]}
    except subprocess.TimeoutExpired:
        res = {"error": f"timeout {timeout}s"}
    return {"file": os.path.basename(f), "screen": cmd, "args": args, "result": res}


def main():
    a = sys.argv[1:]
    out = a.pop(0)
    jobs, timeout = 2, 600
    if "--jobs" in a:
        i = a.index("--jobs"); jobs = int(a[i + 1]); del a[i:i + 2]
    if "--timeout" in a:
        i = a.index("--timeout"); timeout = int(a[i + 1]); del a[i:i + 2]
    work = [(f, s, timeout) for f in a for s in SCREENS]
    with open(out, "a") as fo, ThreadPoolExecutor(jobs) as ex:
        for r in ex.map(one, work):
            fo.write(json.dumps(r, default=str) + "\n")
            fo.flush()
            res = r["result"]
            short = res.get("kind") or ("closed, halt %s" % ("reachable" if res.get("halt_reachable") else "UNREACHABLE")
                                        if res.get("closed") else res.get("reason") or res.get("error", "")[:80])
            print(f"{r['file'][:44]:44} {r['screen']:7} {' '.join(r['args'][:4]):18} {short}", flush=True)


if __name__ == "__main__":
    main()
