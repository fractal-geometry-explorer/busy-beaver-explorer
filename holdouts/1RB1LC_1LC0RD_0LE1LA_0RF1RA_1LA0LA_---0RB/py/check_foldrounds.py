"""Compare c/foldrounds.cpp with evmap.py (the port of lean/Events.lean) on one round from many starts.

usage: python3 check_foldrounds.py ./foldrounds [COUNT]"""
import random
import subprocess
import sys

binary, count = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 1500
sys.argv = ["evmap.py", "none"]
from evmap import event  # noqa: E402

random.seed(1)
starts = [(n, z) for n in range(1, 120) for z in (0, 3, 12)]
starts += [(random.getrandbits(random.choice((10, 20, 40))) + 1, random.choice((0, 3, 12, 15, 27))) for _ in range(count)]
stops = 0
for n, z in starts:
    s = ([(0, 1)], "C", ([(2, z)] if z else []) + [(1, n)])
    while True:
        folds = len(s[0]) == 1 and s[0][0][0] == 0 and s[0][0][1] % 2 == 1 and s[0][0][1] >= 3
        s, _ = event(s)
        if s is None:
            want = "uncovered 0"
            stops += 1
            break
        left, _, right = s
        if folds:
            want = " ".join(["fold", str(right[-1][1])] + [f"{g}:{b}" for g, b in reversed(right[:-1])])
            break
    got = subprocess.run([binary, "next", str(n), str(z)], capture_output=True, text=True, check=True).stdout.strip()
    assert got == want, (n, z, want, got)
print(f"{len(starts)} rounds agree, {stops} of them end at an uncovered anchor")
