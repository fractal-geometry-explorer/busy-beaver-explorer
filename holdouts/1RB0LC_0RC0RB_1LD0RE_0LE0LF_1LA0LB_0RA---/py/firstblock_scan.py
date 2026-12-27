"""Can the first block alone make an F05 machine halt?  For each of the 16 frame-A tables, every first block b0 <= 40
and every next block v < 20 (the values at which it runs out in the coming round), followed by six long even blocks:
one exact left-end event each (front.py run_from, two random choices of the long blocks).  Prints the pairs that halt.

A second check covers the rounds with first block 1 (see front.py `rate`): 60 exact rounds against the closed form.

usage: python3 firstblock_scan.py       (about a minute on 4 cores)
"""
import os
import random
import sys
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(HERE)), "1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0LB---", "py"))
import frames  # noqa: E402
import front  # noqa: E402


def scan(fa):
    rnd = random.Random(1)
    halts, runs = set(), 0
    for b0 in range(41):
        for v in range(20):
            for _ in range(2):
                rest = [rnd.randrange(10 ** 7, 10 ** 8) * 2 * 7 ** i for i in range(6)]
                out, res = front.run_from(fa, [b0, v] + rest, 1)
                runs += 1
                if res == "halt" or not out:
                    halts.add((b0, v))
    good = 0
    for _ in range(4):
        l = [1] + [rnd.randrange(4000, 9000) * 2 * 6 ** i for i in range(9)]
        out, res = front.run_from(fa, l, 60)
        good += res == "events" and all(
            b[0] == 1 and all(l[i] - b[i] == (k + 1) * front.rate(i, 1) for i in range(1, 7)) for k, b in enumerate(out))
    return fa, runs, sorted(halts), good


if __name__ == "__main__":
    tables = sorted({frames.info(r[0])[1] for r in frames.FAMILY})
    with ProcessPoolExecutor(4) as pool:
        for fa, runs, halts, good in pool.map(scan, tables):
            print(fa, runs, "events, halts at", halts or "none", "| first block 1: %d of 4 lists follow the closed form" % good)
