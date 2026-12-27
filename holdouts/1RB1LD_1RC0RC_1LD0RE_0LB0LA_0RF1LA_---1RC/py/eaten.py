"""The tape of lean/EatenStream.lean, run step by step: when it halts, how far the turning point is from the right end on
each trip, and whether every N neighbouring cells of its stream occur in the real streams r1.txt, r2.txt, r3.txt
(c/stream_dump.c at steps 1e9, 2e9, 3e9 with depths 11000, 15000, 18000).
    python3 eaten.py DIR
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
M = "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC"
T = [[None if x[a] == "-" else (int(x[a]), 1 if x[a + 1] == "R" else -1, ord(x[a + 2]) - 65) for a in (0, 3)]
     for x in M.split("_")]


def cells(name):
    text = open(os.path.join(HERE, "../lean/EatenStream.lean")).read()
    return "".join(re.findall(r'"([01]+)"', text.split(f"def {name} : String")[1].split("/--")[0]))


left, win, stream = cells("left"), cells("win"), cells("stream")
t = [int(c) for c in left + win + stream] + [0] * 2000
h, q, n = len(left), 0, 0
hi, turn, trips = len(left + win + stream) - 1, h, []
while T[q][t[h]]:
    a = T[q][t[h]]
    t[h], h, q, n = a[0], h + a[1], a[2], n + 1
    assert h >= 0
    turn = min(turn, h)
    if h > hi:
        hi = h
        if turn < hi - 12:
            trips.append(hi - turn)
        turn = h
print(f"{len(left)} + {len(win)} + {len(stream)} cells: halts after {n:,} steps in state {'ABCDEF'[q]}, "
      f"head on a new cell at the right end: {h == hi}")
print(f"{len(trips)} trips; cells from the turning point to the right end:", *trips)
if len(sys.argv) > 1:
    real = [open(os.path.join(sys.argv[1], f"r{i}.txt")).read().split()[3] for i in (1, 2, 3)]
    for k in (16, 20, 24, 28):
        have = {w[i:i + k] for w in real for i in range(len(w) - k + 1)}
        miss = sum(stream[i:i + k] not in have for i in range(len(stream) - k + 1))
        print(f"words of {k} cells of the stream that the real streams do not have: {miss} of {len(stream) - k + 1}")
