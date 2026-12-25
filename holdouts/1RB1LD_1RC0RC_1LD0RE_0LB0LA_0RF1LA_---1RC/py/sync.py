"""Does the stream pull a trip into step?  Reads one line of c/stream_dump.c, follows the real trip right to the right
end, then starts the machine at random places of the stream in random states and follows it until it halts, turns
back (60 cells behind its furthest cell) or reaches the right end.  At the right end its state and the last 300 cells
are compared with those of the real trip.

    /tmp/stream_dump MACHINE 1e8 4000 | python3 py/sync.py 2000
"""
import random
import sys
from collections import Counter
from stream_rules import M

table = {}
for i, w in enumerate(M.split("_")):
    for b in (0, 1):
        x = w[3 * b:3 * b + 3]
        table[i, b] = None if x[0] == "-" else (int(x[0]), 1 if x[1] == "R" else -1, ord(x[2]) - 65)


def follow(t, p, q, end):
    front = p
    while True:
        a = table[q, t[p]]
        if a is None:
            return "halt", front
        t[p], p, q = a[0], p + a[1], a[2]
        front = max(front, p)
        if front - p > 60:
            return "turn", front
        if p >= end:
            return (q, tuple(t[end - 300:end])), front


step, state, behind, word = sys.stdin.read().split()
cells = [int(c) for c in behind + word]
real, _ = follow(cells[:] + [0] * 5, 6, "ABCDEF".index(state), len(cells))
rnd, out, far = random.Random(1), Counter(), Counter()
for _ in range(int(sys.argv[1])):
    c = rnd.randrange(16, len(cells) - 3000)
    got, front = follow(cells[:] + [0] * 5, c, rnd.randrange(6), len(cells))
    if got in ("halt", "turn"):
        out[got] += 1
        far[got] = max(far[got], front - c + 1)
    else:
        out["reaches the right end exactly as the real trip" if got == real else "reaches the right end otherwise"] += 1
print(f"step {int(step):,}, stream of {len(word):,} cells:", "; ".join(
    f"{v} {k}" + (f" (all within {far[k]} cells)" if k in far else "") for k, v in sorted(out.items())))
