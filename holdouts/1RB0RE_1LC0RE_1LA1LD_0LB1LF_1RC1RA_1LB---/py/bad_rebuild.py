"""Which lists reach a shape the trip table has no rule for?  Random small lists, followed with the table.

A "bad rebuild" is a rebuild trip (stop block behind a separator 0, the block on its left empty behind a
separator 0) at which the block two places left of the stop block is empty, or is one copy behind a separator 0.
The script follows random lists with the table (trip_table.step) until a list has no rule or TRIPS trips have
passed, and counts whether a bad rebuild came first.

usage: python3 holdouts/MACHINE/py/bad_rebuild.py [SEED [LISTS [TRIPS]]]      (defaults 3 1500 4000)
"""
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trip_table import step  # noqa: E402


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    lists = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    trips = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
    random.seed(seed)
    count = Counter()
    for _ in range(lists):
        k = random.randint(2, 6)
        it = [[1, random.randint(3, 25)]] + [[0, random.randint(3, 25)] for _ in range(k - 1)]
        bad = False
        for _ in range(trips):
            i = len(it) - 1
            while it[i][1] % 2 == 1 and it[i][0] == 0 and i > 0:
                i -= 1
            name, new = step(it)
            if name is None:
                count["no rule, after a bad rebuild" if bad else "no rule, NO bad rebuild before"] += 1
                break
            if name == "rebuild" and i >= 2 and (it[i - 2][1] == 0 or it[i - 2] == [0, 1]):
                bad = True
            it = new
        else:
            count["still running, a bad rebuild behind it" if bad else "still running, no bad rebuild"] += 1
    for key in sorted(count):
        print(f"{count[key]:6d}  {key}")


if __name__ == "__main__":
    main()
