#!/usr/bin/env python3
"""Do markers pile up?  Random lists with 1 to 4 markers close together, followed with c/runs.cpp (mode 2: a list without a
rule is run on the machine, so every bounce is exact as far as the table is).
usage: marker_test.py PATH_TO_runs [LISTS_PER_COUNT [BOUNCES [SEED]]]"""
import collections
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor


def part(r, k):
    return [x for _ in range(k) for x in ("0", str(r.choice([1, 1, 1, 1, 2, 2, 3, 4])))]


def make(r, m):
    w = ["0", "1"] * r.randint(0, 3)
    for size in [r.randint(0, 3)] + [r.randint(0, 8) for _ in range(m - 1)]:
        w += part(r, size) + ["0", f"<{r.choice([0, 0, 1, 2])}>"]
    return " ".join(w + part(r, r.randint(3, 25)))


def follow(exe, bounces, m, w):
    out = subprocess.run([exe, str(bounces), "-", w, "2"], capture_output=True, text=True).stdout
    seen = [len(line.split(";")[0].split()) - 3 for line in out.splitlines() if line.startswith("M ")]
    return m, max(seen + [m]), "HALTS" in out, "stopped after" in out, w


def main(exe, n=6000, bounces=3000, seed=2):
    r = random.Random(seed)
    jobs = [(m, make(r, m)) for m in (1, 2, 3, 4) for _ in range(n)]
    most = collections.defaultdict(collections.Counter)
    halts = finished = 0
    with ThreadPoolExecutor(3) as ex:
        for m, mx, halt, done, w in ex.map(lambda j: follow(exe, bounces, *j), jobs):
            most[m][mx] += 1
            halts += halt
            finished += done
            if halt:
                print("halts:", w)
    print(f"{len(jobs)} lists, {finished} followed for {bounces} bounces, {halts} halts")
    for m in most:
        print(f"  start with {m}: most markers seen " + ", ".join(f"{k} in {v}" for k, v in sorted(most[m].items())))


if __name__ == "__main__":
    main(sys.argv[1], *map(int, sys.argv[2:5]))
