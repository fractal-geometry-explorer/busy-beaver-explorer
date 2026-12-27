"""Follow the trip table from other starting lists: how often, and how late, does a list of this shape end?

usage: python3 holdouts/MACHINE/py/other_starts.py [SIZE [EXPONENT]]      (from the repository root; default 40 30)

The machine's own run has the list `1:5 0:2` at its second visit.  This starts from every list `1:a 0:b` with a and b
from 1 to SIZE, follows each for 10^EXPONENT trips with the closed-form jumps of far.py, and prints

* how many reach the shape that halts (even stop block behind 1, left block empty behind 1, not at the left end),
  how many reach another list without a rule, and how many are still running;
* the latest of the halts, and in how many cases a bad rebuild came first;
* a table of X, the block two places left of the stop block, over all rebuilds: if some residue or invariant kept
  X away from 0, the count at 0 would stand out from its neighbours.

Halts that take less than 2*10^5 machine steps are run on the machine itself, from the starting list to the halt.
"""
import os
import sys
from collections import Counter
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from far import next_special  # noqa: E402
from trip_table import step  # noqa: E402

NAME = "1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---"
RAW = 2 * 10 ** 5


def raw_halts(a, b):
    """Run the machine from `1 (01)^a 0 (01)^b 0011 B>`; the number of steps if it halts within RAW steps."""
    cells = [1] + [0, 1] * a + [0] + [0, 1] * b + [0, 0, 1, 1]
    tape = {i: c for i, c in enumerate(cells)}
    pos, q = len(cells), 1
    rules = [r for r in NAME.split("_")]
    for n in range(RAW):
        s = tape.get(pos, 0)
        t = rules[q][3 * s:3 * s + 3]
        if t[0] == "-":
            return n
        tape[pos] = int(t[0])
        pos += 1 if t[1] == "R" else -1
        q = ord(t[2]) - 65
    return None


def follow(arg):
    a, b, limit = arg
    it, trips, bad, xs = [[1, a], [0, b]], 0, None, Counter()
    while trips < limit:
        T, dr = next_special(it, limit - trips)
        k = len(it) - 1
        for q, c in dr.items():
            it[k - q][1] -= c
        it[k][1] += 3 * T
        trips += T
        if trips >= limit:
            break
        j = k
        while it[j][1] % 2 == 1 and it[j][0] == 0:
            j -= 1
        name, nxt = step(it)
        trips += 1
        if name is None:
            halt = j >= 2 and it[j][1] % 2 == 0 and it[j][0] == 1 and list(it[j - 1]) == [1, 0]
            return a, b, trips, "halt" if halt else "other", bad, xs
        if name == "rebuild" and j >= 2:
            s, x = it[j - 2]
            xs[x if x < 24 else "more"] += 1
            if bad is None and (x == 0 or (s, x) == (0, 1)):
                bad = trips
        it = [list(x) for x in nxt]
    return a, b, trips, "running", bad, xs


def main():
    size = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    limit = 10 ** (int(sys.argv[2]) if len(sys.argv) > 2 else 30)
    todo = [(a, b, limit) for a in range(1, size + 1) for b in range(1, size + 1)]
    with Pool() as pool:
        res = pool.map(follow, todo, chunksize=8)
        print("lists", len(res), dict(Counter(r[3] for r in res)))
        ended = [r for r in res if r[3] != "running"]
        print("ended without a bad rebuild first:", sum(r[4] is None for r in ended))
        halts = sorted((r[2], r[0], r[1]) for r in res if r[3] == "halt")
        print("halts by decade of the trip:", sorted(Counter(len(str(h[0])) - 1 for h in halts).items()))
        for t, a, b in halts[-4:]:
            print(f"late halt: 1:{a} 0:{b} at trip {t}")
        raw = pool.starmap(raw_halts, [(a, b) for _, a, b in halts])
        print("halts reproduced on the machine within", RAW, "steps:", sum(r is not None for r in raw), "of", len(raw))
        running = [(r[0], r[1]) for r in res if r[3] == "running"]
        print("machine halts among the lists still running:",
              sum(r is not None for r in pool.starmap(raw_halts, running)), "of", len(running))
    total = Counter()
    for r in res:
        total.update(r[5])
    print("X at rebuilds:", " ".join(f"{x}:{total[x]}" for x in range(24)), "more:", total["more"])


if __name__ == "__main__":
    main()
