"""Sea signature of a machine: the periodic background word at its last right turn and last left turn.

usage: gcc -O2 -o tools/seas/turns tools/seas/turns.c
       python3 tools/seas/seasig.py MACHINE [STEPS]      (default 10^9 steps)

At a turn (the head has just extended the tape on that side) the whole tape is in one form of the background.
Each cell is labelled with the shortest period p <= 24 of a periodic stretch covering it (stretch length at least
max(4p, 16)); the label is the primitive word, rotated to its least rotation. Cells in no stretch are irregular.
"""
import collections
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def prim(w):
    for p in range(1, len(w) + 1):
        if len(w) % p == 0 and w[:p] * (len(w) // p) == w:
            return w[:p]


def canon(w):
    w = prim(w)
    return min(w[i:] + w[:i] for i in range(len(w)))


def labels(t, maxp=24):
    n = len(t)
    best = [None] * n
    for p in range(1, maxp + 1):
        i = 0
        while i + p < n:
            if t[i] == t[i + p]:
                j = i
                while j + p < n and t[j] == t[j + p]:
                    j += 1
                L = j - i + p
                if L >= max(4 * p, 16):
                    w = canon(t[i:i + p])
                    if len(w) == p:
                        for k in range(i, i + L):
                            if best[k] is None:
                                best[k] = w
                i = j + 1
            else:
                i += 1
    return best


def signature(machine, steps=10 ** 9, cutoff=4):
    out = subprocess.run([os.path.join(HERE, "turns"), machine, str(steps), "B"], capture_output=True,
                         text=True).stdout.split("\n")
    last = {}
    for line in out:
        p = line.split()
        if len(p) >= 6 and p[0] in "RL":
            last[p[0]] = p[-1]
    res = {}
    for side, t in sorted(last.items()):
        c = collections.Counter(labels(t))
        n = len(t)
        res[side] = (n, [(w, round(100 * v / n)) for w, v in c.most_common() if w and 100 * v / n >= cutoff],
                     round(100 * c[None] / n))
    return res


if __name__ == "__main__":
    m = sys.argv[1]
    steps = int(float(sys.argv[2])) if len(sys.argv) > 2 else 10 ** 9
    for side, (n, seas, irr) in signature(m, steps).items():
        print(f"{m} {side}: length {n}, seas {seas}, irregular {irr}%")
