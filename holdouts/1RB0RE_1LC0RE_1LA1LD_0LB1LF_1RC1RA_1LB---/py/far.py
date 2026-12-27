"""Follow the list of blocks with the trip table alone, jumping over the plain drain trips in closed form.

usage: python3 holdouts/MACHINE/py/far.py TRIPS_EXPONENT [v]      (from the repository root)

The list is  s1:n1 ... sk:nk  (README, "The whole trip table").  Count positions from the right, the last block
being position 0.  In a stretch of plain drain trips the parities of the blocks are a counter: the head stops at
position p (blocks 0..p-1 odd, block p even) once every 2^(p+1) trips, and that trip takes one copy from position
p+1; the last block gains 3 every trip.  So the next trip that is not a plain drain can be computed: the first trip
that reaches a separator 1 (this includes the left end), or the first that finds the block it drains empty.  The
program jumps to that trip, applies the table (`trip_table.step`) once, and repeats.  Integers are exact.

It starts from the list after the machine's second visit, `1 (01)^5 0 (01)^2`, like c/blocks_acc.c, and prints
every rebuild with the block two places left of the stop block (a halt needs that block to be empty or one copy
behind a 0: README, "No invariant, but one event to watch"), then the counts and the last list.
"""
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trip_table import step  # noqa: E402


def next_special(it, cap):
    """(T, drains): the number of plain drain trips before the next other trip, and how many copies each position
    loses in them.  `cap` cuts the stretch short."""
    k = len(it) - 1
    j1 = next(p for p in range(k + 1) if it[k - p][0] == 1)   # lowest position behind a separator 1
    sigma = 0            # wait until the next trip with blocks 0..p-1 all odd
    prev = 0
    first = {}           # position q -> time of its next drain
    for p in range(j1):
        e = (it[k - p][1] & 1) ^ (1 if (p >= 1 and sigma != prev) else 0)
        prev = sigma
        first[p + 1] = sigma if e == 0 else sigma + (1 << p)
        if e == 0:
            sigma += 1 << p
    T = sigma            # the next trip that reaches position j1
    for q, f in first.items():
        T = min(T, f + it[k - q][1] * (1 << q))
    T = min(T, cap)
    drains = {q: (T - 1 - f) // (1 << q) + 1 for q, f in first.items() if f < T}
    return T, drains


def main():
    limit = 10 ** int(sys.argv[1])
    verbose = len(sys.argv) > 2
    it = [[1, 5], [0, 2]]
    trips = 0
    counts = Counter()
    least = None
    small = []
    while trips < limit:
        T, drains = next_special(it, limit - trips)
        k = len(it) - 1
        for q, c in drains.items():
            it[k - q][1] -= c
            assert it[k - q][1] >= 0
        it[k][1] += 3 * T
        counts["drain"] += T
        trips += T
        if trips >= limit:
            break
        j = k
        while it[j][1] % 2 == 1 and it[j][0] == 0:
            j -= 1
        second = tuple(it[j - 2]) if j >= 2 else None
        name, nxt = step(it)
        trips += 1
        if name is None:
            print("NO RULE at trip", trips, it)
            return
        counts[name] += 1
        if name == "rebuild":
            margin = second[1] if second else None
            if second is not None and (least is None or margin < least[0]):
                least = (margin, trips)
            if second is not None:
                small.append((margin, trips, second[0], j + 1, k + 1))
                small.sort()
                del small[12:]
            if verbose:
                print("REBUILD trip %d at block %d of %d: second neighbour %s" % (trips, j + 1, k + 1,
                      "%d:%d" % second if second else "-"))
        it = [list(x) for x in nxt]
    print("trips", trips)
    for name in ("drain", "drain2", "drain-odd1", "overflow", "rebuild-left", "rebuild", "unwall", "merge"):
        print(name, counts[name])
    print("blocks", len(it), "; smallest second neighbour at a rebuild:", least)
    print("the smallest second neighbours (copies, trip, its separator, stop block, blocks):")
    for m, t, sp, jj, kk in small:
        print("  %d at trip %s (10^%d), separator %d, block %d of %d" % (m, t if t < 10 ** 15 else "", len(str(t)) - 1, sp, jj, kk))
    print("list:", " ".join("%d:%d" % tuple(x) for x in it))


if __name__ == "__main__":
    main()
