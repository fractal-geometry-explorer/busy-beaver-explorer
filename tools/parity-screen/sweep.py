#!/usr/bin/env python3
"""Run periods.c over a list of machines and print the ones whose periods grow with the depth.

    python3 tools/parity-screen/sweep.py LIST [STEPS] [JOBS]

LIST has one machine a line (anything after the first blank is ignored).  A line is printed when at least 90% of the
boundaries up to depth 100 or more are periodic, the largest period there is at least 16, and it grew by a factor between
2 and 8 while the depth grew by a factor of 4.
"""
import os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
steps = sys.argv[2] if len(sys.argv) > 2 else "300000000"
jobs = int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
machines = [l.split()[0] for l in open(sys.argv[1]) if l.strip()]
with tempfile.TemporaryDirectory() as tmp:
    exe = os.path.join(tmp, "periods")
    subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(here, "periods.c")], check=True)

    def run(m):
        return subprocess.run([exe, m, steps, "400"], capture_output=True, text=True).stdout.splitlines()

    found = 0
    with ThreadPoolExecutor(jobs) as pool:
        for lines in pool.map(run, machines):
            for line in lines:
                if "HALT" in line:
                    print(line)
                    continue
                at = {int(d): (int(p), int(n)) for d, p, n in re.findall(r" (\d+):(\d+)/(\d+)", line)}
                deep = [d for d in (100, 200, 400) if at[d][1] >= 0.9 * d]
                if deep:
                    d = deep[-1]
                    p, q = at[d][0], at[{100: 25, 200: 50, 400: 100}[d]][0]
                    if p >= 16 and q and 2 <= p / q <= 8:
                        print(line)
                        found += 1
    print(f"{len(machines)} machines, {found} lines")
