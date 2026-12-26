"""Every way a trip right can enter the stream.  The stream is drawn from its grammar (the phases of py/stream_rules.py:
which runs of 1s may follow in each phase), the head enters it at any cell, in any of the six states, and nothing is
known about the cells on its left.  The program follows all of these at once, as a graph of fronts (the head on a cell
it has not read, its state, the last W cells it wrote, the grammar's state), until the head

  - goes left of what it knows (it turns back: the cells it read become part of the unknown left),
  - halts, or
  - stands on the 0 in front of a run in the phase that the grammar has there: from then on the 17 rules carry it to
    the right end (it is in step).

The graph is finite and has no cycle, so every entry ends in one of the three ways; the program prints how many cells
are read before each at most, and the entries that halt.

    python3 entry.py 20
"""
import sys
from collections import Counter
from functools import lru_cache
from stream_rules import M

table = {}
for i, w in enumerate(M.split("_")):
    for b in (0, 1):
        x = w[3 * b:3 * b + 3]
        table[i, b] = None if x[0] == "-" else (int(x[0]), 1 if x[1] == "R" else -1, ord(x[2]) - 65)
# phase classes: next phase after a run of k ones; the head's phase is its state and the last four cells
DELTA = {"P": {2: "R", 3: "V", 4: "Q"}, "U": {1: "Q"}, "V": {1: "Q"}, "S": {1: "P"},
         "Q": {2: "S", 3: "U", 4: "R"}, "R": {1: "P", 2: "S", 3: "U", 4: "R"}}
KEY = {("C", "0001"): "P", ("C", "1001"): "P", ("C", "0110"): "U", ("C", "1010"): "V",
       ("E", "0010"): "S", ("E", "0100"): "Q", ("E", "1100"): "R"}
W = int(sys.argv[1]) if len(sys.argv) > 1 else 20


def gnext(g, b):
    """Grammar state (phase, ones read in the run; -1 before the 0 in front of it) after the cell b, or None."""
    ph, j = g
    if j == -1:
        return (ph, 0) if b == 0 else None
    if b == 1:
        return (ph, j + 1) if any(k > j for k in DELTA[ph]) else None
    return (DELTA[ph][j], 0) if j in DELTA[ph] else None


def step(node, b):
    q, cells, full, g = node
    g2 = gnext(g, b)
    if g2 is None:
        return None
    if b == 0 and g2[1] == 0 and len(cells) >= 4 and (full or len(cells) >= 8):
        if KEY.get(("ABCDEF"[q], "".join(map(str, cells[-4:])))) == g2[0]:
            return "in step"
    c, p = list(cells) + [b], len(cells)
    while True:
        if p < 0:
            return "turns back"
        if p == len(c):
            if len(c) > W:
                c, full = c[-W:], True
            return q, tuple(c), full, g2
        a = table[q, c[p]]
        if a is None:
            return "halts"
        c[p], p, q = a[0], p + a[1], a[2]


starts = {(q, (), False, (ph, j)) for q in range(6) for ph in DELTA for j in range(-1, 5)}
seen, todo, edges = set(starts), list(starts), {}
while todo:
    n = todo.pop()
    for b in (0, 1):
        r = step(n, b)
        if r is None:
            continue
        edges.setdefault(n, []).append(r)
        if not isinstance(r, str) and r not in seen:
            seen.add(r)
            todo.append(r)


@lru_cache(maxsize=None)
def longest(n):
    """Most cells read before each outcome, or a cycle (RecursionError would show it)."""
    best = Counter()
    for e in edges.get(n, []):
        sub = Counter({e: 0}) if isinstance(e, str) else longest(e)
        for k, v in sub.items():
            best[k] = max(best[k], v + 1)
    return best


sys.setrecursionlimit(100000)
most = Counter()
for s in starts:
    for k, v in longest(s).items():
        most[k] = max(most[k], v)
halting = sorted({"ABCDEF"[s[0]] for s in starts if "halts" in edges.get(s, [])})
print(f"{len(seen)} fronts, no cycle. Cells read at most before the head turns back: {most['turns back']}, "
      f"is in step: {most['in step']}, halts: {most['halts']} (only when it enters in state {', '.join(halting)} on a 0)")
