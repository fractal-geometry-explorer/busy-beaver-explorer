"""The tables lean/HaltTable.lean (for HaltDistance.lean) and lean/OrbitTails.lean (for OrbitRun.lean).

levels: breadth-first search over the tails from the empty one, with every choice of (n - 1) mod 3 in every round,
until a halting case turns up (36 rounds).  orbit: the tails that c/r3orbit.c met on the real orbit from
(11, empty tail), read from its tab.txt and visits.txt.

usage:
  python3 halt_distance.py levels           sizes of the levels, the halting word and the least starting length
  python3 halt_distance.py table > ../lean/HaltTable.lean
  python3 halt_distance.py orbit TAB VISITS > ../lean/OrbitTails.lean
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from zonemap import round_map, tail_map

CHUNK = 24


def levels():
    """Tails in BFS order with their distance and successors, up to the first level with a halting case."""
    order, dist, par = [()], {(): 0}, {}
    i = 0
    stop = None
    while i < len(order):
        t = order[i]
        if stop is not None and dist[t] > stop[2]:
            break
        for c in range(3):
            r = tail_map(t, c + 1)
            assert r[0] != "stuck"
            if r[0] == "halt":
                stop = stop or (t, c, dist[t])
            elif r[1] not in dist:
                dist[r[1]] = dist[t] + 1
                par[r[1]] = (t, c)
                order.append(r[1])
        i += 1
    t, c, d = stop
    word = [c]
    while t in par:
        t, c = par[t]
        word.append(c)
    return [t for t in order if dist[t] <= d], dist, d, word[::-1]


def least_start(word):
    """Least n >= 7 whose rounds from the empty tail read the word ((n - 1) mod 3 of every round)."""
    n, mod = 7, 1
    for k in range(1, len(word) + 1):
        while True:
            x = (n, ())
            for c in word[:k - 1]:
                x = round_map(*x)
            if (x[0] - 1) % 3 == word[k - 1]:
                break
            n += mod
        mod *= 3
    return n


def bits(t):
    return "[" + ", ".join("true" if x else "false" for x in t) + "]"


def table():
    tails, dist, d, _ = levels()
    idx = {t: i for i, t in enumerate(tails)}
    print(f"""import OrbitFast

/-!
The {len(tails)} tails that some starting length reaches from the empty tail in at most {d} rounds, each with its
distance `d` and, for `(n - 1) mod 3 = 1, 2, 0`, the place of the next tail; {CHUNK} tails a row.  Written by
`py/halt_distance.py table`; checked in `HaltDistance.lean`.
-/

namespace H176107

set_option maxRecDepth 100000 in
def haltTable : List (List (Nat × List Bool × Nat × Nat × Nat)) := [""")
    rows = []
    for i in range(0, len(tails), CHUNK):
        row = []
        for t in tails[i:i + CHUNK]:
            js = [0, 0, 0]
            if dist[t] < d:
                js = [idx[tail_map(t, (6 + e) % 3 + 1)[1]] for e in range(3)]
            row.append(f"({dist[t]}, {bits(t)}, {js[0]}, {js[1]}, {js[2]})")
        rows.append("  [" + ",\n   ".join(row) + "]")
    print(",\n".join(rows) + "]\n\nend H176107")


def orbit(tab, visits):
    names = [line.split("#")[1].strip() for line in open(tab) if "#" in line]
    seen = [int(line.split()[0]) for line in open(visits)]
    seen.sort()
    assert seen[0] == 0
    print("""import OrbitFast

/-! The tails of the first 2^28 rounds from blank tape, for `OrbitRun.lean` (a wrong or missing tail could only make the
run fail).  Written by `py/halt_distance.py orbit` from the output of `c/r3orbit.c`. -/

namespace H176107

def orbitTails : Array (List Bool) := #[""")
    print(",\n".join("  " + bits(map(int, names[i])) for i in seen) + "]\n\nend H176107")


if __name__ == "__main__":
    if sys.argv[1] == "levels":
        tails, dist, d, word = levels()
        n = least_start(word)
        print(f"{len(tails)} tails within {d} rounds, longest {max(map(len, tails))} cells; no halt before round {d + 1}")
        print("(n - 1) mod 3 in the rounds:", "".join(map(str, word)))
        print(f"least starting length {n}, mod 3^{len(word)}")
    elif sys.argv[1] == "table":
        table()
    else:
        orbit(sys.argv[2], sys.argv[3])
