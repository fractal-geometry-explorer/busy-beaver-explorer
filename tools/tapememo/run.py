"""Run tapememo on many machines and record how far each one gets.

usage: python3 tools/tapememo/run.py SECONDS [-j N] [--race S] [--out FILE] [--machines FILE] [MACHINE...]

The best size of a round differs between machines (a small one adapts the tree quickly, a large one wastes less on
building it), so every machine first runs S seconds (default 4) with each size in BUDGETS, and the best one then runs for
SECONDS. Machines that --out (default results.json, next to this file) already has with as many seconds are left out.
"""
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "results.json")
BUDGETS = [3000, 100000, 1000000]
KEEP = ("end", "seconds", "log10_steps", "rounds", "work", "cells", "tokens")


def build(d):
    exe = os.path.join(d, "tapememo")
    subprocess.run(["g++", "-O2", "-std=c++20", "-o", exe, os.path.join(HERE, "tapememo.cpp"), "-lgmp"], check=True)
    return exe


def once(exe, m, seconds, budget):
    try:
        p = subprocess.run([exe, m, "--seconds", str(seconds), "--budget", str(budget), "--gb", "2"], capture_output=True, text=True, timeout=seconds * 3 + 120)
    except subprocess.TimeoutExpired:
        return {"error": "timeout"}
    r = re.search(r"^RESULT (.*)$", p.stdout, re.M)
    if not r:
        return {"error": f"exit {p.returncode}"}
    r = {k: v for k, v in json.loads(r[1]).items() if k in KEEP}
    r["budget"] = budget
    if r["end"] in ("halts", "never halts"):
        r["last"] = [x[:2000] for x in p.stdout.split("\n") if x.startswith("AT ")]
    return r


def run(exe, m, seconds, race):
    tries = [once(exe, m, race, b) for b in BUDGETS]
    good = [r for r in tries if "error" not in r]
    best = max(good, key=lambda r: r["log10_steps"], default=None)
    if best is None or best["end"] in ("halts", "never halts"):
        return best or tries[0]
    long = once(exe, m, seconds, best["budget"])
    r = max([best] + ([long] if "error" not in long else []), key=lambda r: r["log10_steps"])
    r["asked"] = seconds
    if any("error" in x for x in tries + [long]):
        r["errors"] = [x["error"] for x in tries + [long] if "error" in x]
    return r


def replace(path, text):
    with open(path + ".tmp", "w") as f:
        f.write(text)
    os.replace(path + ".tmp", path)


def main(argv):
    seconds, argv, jobs, race, out, ms = int(argv[0]), argv[1:], 4, 4, OUT, []
    while argv[:1] and argv[0].startswith("-"):
        k, v = argv[:2]
        if k == "-j":
            jobs = int(v)
        elif k == "--race":
            race = int(v)
        elif k == "--out":
            out = v
        elif k == "--machines":
            with open(v) as f:
                ms += f.read().split()
        else:
            sys.exit(f"unknown option {k}")
        argv = argv[2:]
    ms += argv
    data = {}
    if os.path.exists(out):
        with open(out) as f:
            data = json.load(f)
    todo = [m for m in ms if data.get(m, {}).get("asked", 0) < seconds and data.get(m, {}).get("end") not in ("halts", "never halts")]
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(jobs) as ex:
        exe = build(d)
        for m, r in zip(todo, ex.map(lambda m: run(exe, m, seconds, race), todo)):
            print(time.strftime("%H:%M:%S"), m, json.dumps(r), flush=True)
            if m not in data or r.get("log10_steps", 0) >= data[m].get("log10_steps", 0) or r.get("end") in ("halts", "never halts"):
                data[m] = r
            elif "asked" in r:
                data[m]["asked"] = seconds
            replace(out, json.dumps(data, indent=0, sort_keys=True) + "\n")
            if "LR_CKPT" in os.environ:
                replace(os.path.join(os.path.dirname(out), "PROGRESS"), f"{len(data)} machines, {sum(x.get('end') in ('halts', 'never halts') for x in data.values())} ended")


if __name__ == "__main__":
    main(sys.argv[1:])
