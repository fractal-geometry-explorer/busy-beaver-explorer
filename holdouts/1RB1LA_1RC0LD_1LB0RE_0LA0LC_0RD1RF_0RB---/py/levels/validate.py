"""Compare levelsim.py with plain C simulation (../../c/atround.c) at the given round numbers: same step count,
same tape cell for cell (the head is in E on the blank cell right of the tape at every snapshot).

usage: gcc -O2 -o atround ../../c/atround.c && python3 validate.py R1 R2 ...
"""
import os, subprocess, sys
from levelsim import run, tokens

rounds = sorted(int(x) for x in sys.argv[1:])
rep = {r: None for r in rounds}
S, r, nj = run(1e300, maxrounds=max(rounds), report=rep)
exe = os.path.join(os.path.dirname(os.path.abspath(__file__)), "atround")
ref = subprocess.run([exe] + [str(x) for x in rounds], capture_output=True, text=True).stdout.split("\n")


def cells(s):
    out = []
    for x in s.split():
        out.append("110" * (int(x[2:]) if x.startswith("t^") else 1) if x[0] == "t" else x)
    return "".join(out).lstrip("0")


bad = 0
for line in ref:
    if not line:
        continue
    rc, st, tape = line.split()
    mine = rep[int(rc)]
    good = mine is not None and int(st) == mine[0] and tape == cells(mine[1])
    bad += not good
    print(rc, st, "cells", len(tape), "OK" if good else "MISMATCH")
print("jumps", nj, "mismatches", bad)
sys.exit(1 if bad else 0)
