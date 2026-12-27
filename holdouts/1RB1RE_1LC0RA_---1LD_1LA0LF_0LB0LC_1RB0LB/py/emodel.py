"""The step from an arrival in state E to the next arrival of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB, on pieces
(27 December 2026).

An arrival in state E is the tape  L 1^a 00 (10)^j 1 E> 0^inf  (a odd) with the pieces ps = [(x, y), ...] of L.
A stopper is a piece with x = 0 mod 4 other than (4, 1), or a (4, 1) followed by another (4, 1).

  1. s = len(ps) if a = 1 mod 4; otherwise s is the index of the last stopper in ps.  P = ps[s - 1].
  2. The defect that starts at the ending walks left over ps[s:]: each piece (x, y) becomes (x + 2, y - 1), and a
     (4, 1) is merged into the piece on its left as (+4, +2).  The ending becomes (a + 1, j).
  3. The leftward sweep then writes these pieces as runs of ones (pairmap.left_sweep), and the rightward sweep
     (pairmap.right_sweep, started with (1, 1) on the cell before) reads them back into pieces o[0], o[1], ...
  4. The new tape is ps[:s - 1], P + o[0] - (0, 1), o[1:-2], and the new ending is B (x - 1, y + 2) if the last
     piece built, o[-2] = (x, y), has x even, E (x + 2, y + 1) if x is odd.

Checked here against c/macro.c on random lists of pieces of I0 (a even, k >= 1, k not 2 or 4, k = 1 only as (4, 1))
behind two fixed pieces (8, 3) (12, 5), with every ending in state E of the run.  The rule is not right when a turn
has written a (2, 1) or another piece outside I0 before the stopper.

usage: gcc -O2 -o /tmp/macro c/macro.c && python3 py/emodel.py /tmp/macro /tmp/arrivals.txt [trials] [seed]
"""
import collections
import os
import random
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pairmap import left_sweep  # noqa: E402


def right_sweep(cells, a, k):
    """pairmap.right_sweep, carried on to the end of the cells (it returns the finished pieces and the one being built)."""
    cells, out, i = list(cells), [], 0
    while i + 1 < len(cells):
        x, y = cells[i], cells[i + 1]
        if (x, y) == (0, 1):
            k, i = k + 1, i + 2
        elif (x, y) == (1, 1):
            a, cells[i + 1], i = a + 1, 0, i + 1
        elif (x, y) == (0, 0):
            a, cells[i + 1], i = a + 1, 1, i + 1
        else:
            out.append((a, k - 1))
            if i + 2 >= len(cells):
                return out
            if cells[i + 2] == 1:
                a, k, i = 1, 1, i + 3
            else:
                a, k, cells[i + 2], i = 2, 0, 1, i + 2
    return out


def stopper(ps, i):
    x, y = ps[i]
    if (x, y) == (4, 1):
        return i + 1 < len(ps) and ps[i + 1] == (4, 1)
    return x % 4 == 0


def estep(ps, a, j):
    """(new pieces, new ending) after the arrival E a j behind ps, or None if no piece P exists."""
    if a % 4 == 1:
        s = len(ps)
    else:
        s = max((i for i in range(len(ps)) if stopper(ps, i)), default=None)
        if s is None or s == 0:
            return None
    t = []
    for x, y in ps[s:]:
        if (x, y) == (4, 1) and t:
            t[-1] = (t[-1][0] + 4, t[-1][1] + 2)
        else:
            t.append((x + 2, y - 1))
    t.append((a + 1, j))
    cells = [0]
    for r in left_sweep(t):
        cells += [1] * r + [0]
    o = right_sweep(cells + [0] * 4, 1, 1)
    P = ps[s - 1]
    x, y = o[-2]
    return ps[:s - 1] + [(P[0] + o[0][0], P[1] + o[0][1] - 1)] + o[1:-2], ('B', x - 1, y + 2) if x % 2 == 0 else ('E', x + 2, y + 1)


def main():
    macro, arrivals = sys.argv[1], sys.argv[2]
    trials = int(sys.argv[3]) if len(sys.argv) > 3 else 40000
    random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 4)
    pcs = [(x, y) for x in range(2, 26, 2) for y in range(1, 12) if not (y in (1, 2, 4) and (x, y) != (4, 1))]
    ends = sorted({(int(l.split()[1]), int(l.split()[2])) for l in open(arrivals) if l.startswith("E ")})
    lines, keys = [], []
    for _ in range(trials):
        ps = [(8, 3), (12, 5)] + [random.choice(pcs) for _ in range(random.randint(1, 6))]
        a, j = random.choice(ends)
        lines.append(f"E {a} {j} {len(ps)} " + " ".join(f"{x} {y}" for x, y in ps))
        keys.append((ps, a, j))
    out = subprocess.run([macro], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True).stdout.split("\n")
    res = collections.Counter()
    for (ps, a, j), o in zip(keys, out):
        w = o.split()
        if w[0] != "NEXT":
            res["machine: " + w[0]] += 1
            continue
        n = int(w[4])
        Q = [(int(w[5 + 2 * i]), int(w[6 + 2 * i])) for i in range(n)]
        res["agree" if estep(ps, a, j) == (Q, (w[1], int(w[2]), int(w[3]))) else "differ"] += 1
    print(dict(res))


if __name__ == "__main__":
    main()
