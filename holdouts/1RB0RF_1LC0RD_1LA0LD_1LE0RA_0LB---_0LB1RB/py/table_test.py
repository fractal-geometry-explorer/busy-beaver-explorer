#!/usr/bin/env python3
"""Random test of the rule "flip at a block" of c/runs.cpp: walls with a block [4k] inside and at most one marker, 40
bounces each, every bounce compared with the machine.  usage: table_test.py PATH_TO_runs [WALLS [SEED]]"""
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor


def wall(r):
    w = ["0", "1"] * r.randint(0, 4) + ["0", f"[{4 * r.randint(1, 4)}]"]
    for _ in range(r.randint(1, 8)):
        w += ["0", str(r.choice([1, 1, 2, 2, 3, 4]))]
    if r.random() < 0.8:
        w += ["0"] * r.choice([1, 1, 3]) + [f"<{r.choice([0, 0, 1, 1, 2])}>"]
        for _ in range(r.randint(5, 12)):
            w += ["0", str(r.choice([1, 1, 1, 1, 2, 3]))]
    return " ".join(w)


def main(exe, n=4000, seed=5):
    r = random.Random(seed)
    walls = [wall(r) for _ in range(n)]
    with ThreadPoolExecutor(3) as ex:
        outs = list(ex.map(lambda w: subprocess.run([exe, "40", "-", w, "1"], capture_output=True, text=True).stdout, walls))
    bad = [w for w, o in zip(walls, outs) if "WRONG" in o]
    halts = [w for w, o in zip(walls, outs) if "HALTS" in o]
    used = sum(o.count("no rule:") for o in outs)
    done = sum("stopped after bounce 40" in o for o in outs)
    print(f"{n} walls, {done} followed for 40 bounces; wrong: {len(bad)}, halts: {len(halts)}, bounces without a rule: {used}")
    for w in bad[:3] + halts[:3]:
        print("  ", w)
    sys.exit(bool(bad))


if __name__ == "__main__":
    main(sys.argv[1], *map(int, sys.argv[2:4]))
