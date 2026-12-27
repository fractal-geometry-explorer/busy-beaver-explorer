#!/usr/bin/env python3
"""How many starts of an epoch halt at its end?  Checks lean/Share.lean.

  share   of the 2^j values of z in a row, how many halt from X(2 z + 4, m), against (2 2^j + (-1)^m 2^(j - m)) / 6
  bits    the countdowns m of epochs from n = 4: halts exactly for m = cost(t) with num(t) odd; the share of halting m
"""
import random
import sys

from macro import mstep


def epoch(n, m):
    """The end of the epoch: None for a halt, else the countdown of the next one."""
    while True:
        s = mstep(n, m)
        if s[0] == "halt":
            return None
        if m <= 1 and s[1] == 4:
            return s[2]
        n, m = s[1:]


def main():
    if sys.argv[1:] == ["bits"]:
        num, cost, end = 0, 0, {}
        while cost < 100000:
            end[cost] = None if num % 2 else 3 * num + 11
            if num % 2:
                end[cost + 1] = 3 * num + 12
            cost += 1 + num % 2
            num = 3 * (num // 2) + 2 * (num % 2) + 3
        assert end[5] == 57 and end[57] == 210273201
        assert all(epoch(4, m) == end[m] for m in range(1500))
        for N in (100, 1000, 10000, 100000):
            print(f"of the countdowns m < {N}, {sum(end[m] is None for m in range(N))} halt")
        return
    random.seed(1)
    for m in range(13):
        for j in range(m + 1, 14):
            b = random.randrange(10 ** 6)
            h = sum(epoch(2 * z + 4, m) is None for z in range(b, b + 2 ** j))
            assert 6 * h == 2 * 2 ** j + (-1) ** m * 2 ** (j - m)
        print(f"m = {m}: {h} of 2^{j}")


if __name__ == "__main__":
    main()
