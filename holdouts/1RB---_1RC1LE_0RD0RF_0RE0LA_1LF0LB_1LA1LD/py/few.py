#!/usr/bin/env python3
"""From which samples K(x, 1, 0) does 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD halt?  Checks and counts for lean/Few.lean.

  bound    the walk of tools/lean/TM/PairWalk.lean against the map of py/samplemap.py; halting x with 2x + 3 < 2^m within R + 1 rounds against
           (3 (m + 3R) + 1)^(R + 1), and that no two of them have the same history
  sizes    halting x in [2^j, 2^(j+1)), each start followed until the size is 2^30 times larger
  growth   rounds and bits gained from random large x
"""
import random
import sys

from samplemap import step


def turn(d, n, k):
    """(kind, next state), n odd; a kind of None is a doubling from D, a next state of None the halt."""
    if k == 1:
        return 0, None
    if 2 * k < n + 5:
        return 0, (1 - d, n + 6 - 2 * k, 2 * k)
    e = (k - (n + 5) // 2) % 2
    if d and 2 * k > n + 5:
        return None, (1, 2 * n + 7, k - (n + 5) // 2)
    return 1 + e, (1, 1, 2 * k + 2) if d else (1, 3 if e else 1, 2 * k)


def compare(top=120):
    for d in (0, 1):
        for n in range(1, top, 2):
            for k in range(1, top):
                y, x = turn(d, n, k)[1], (k - 1, n, 1 - d)
                want = y and (y[2] - 1, y[1], 1 - y[0])
                for _ in range(3 * top):
                    x = step(*x)[0]
                    if x == want:
                        break
                    assert x is not None and x[1] % 2 == 0, (d, n, k)
                else:
                    raise SystemExit(f"differs at {d, n, k}")
    print(f"the walk agrees with the sample map for all odd m < {top} and x < {top - 1}")


def history(x, rounds, top):
    """(history, last state); the history is None if there is no halt within the rounds or below the size top."""
    s, hist, run = (1, 1, x + 1), [], 0
    while len(hist) < rounds and s[1] + 2 * s[2] < top:
        kind, y = turn(*s)
        if y is None:
            return tuple(hist + [run]), s
        if kind is None:
            run += 1
        else:
            hist.append((run, kind))
            run = 0
        s = y
    return None, s


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "bound"
    if what == "sizes":
        print([sum(history(x, 10 ** 9, x << 30)[0] is not None for x in range(2 ** j, 2 ** (j + 1))) for j in range(2, 15)])
        print("first halting x:", [x for x in range(130) if history(x, 10 ** 9, (x + 9) << 30)[0] is not None])
    elif what == "growth":
        random.seed(1)
        gain = 0
        for _ in range(200):
            s = history(random.getrandbits(3000) | 1 << 3000, 100, 1 << 9999)[1]
            gain += (s[1] + 2 * s[2]).bit_length() - 3002
        print(f"3,000 bits, 100 rounds: {gain / 200:.1f} bits gained on average")
    else:
        compare()
        for m in (6, 10, 14, 17):
            for R in (0, 1, 2, 5):
                h = [t for x in range((2 ** m - 3) // 2) if (t := history(x, R + 1, 2 ** 99)[0]) is not None and len(t) <= R + 1]
                assert len(h) == len(set(h)) < (3 * (m + 3 * R) + 1) ** (R + 1)
                print(f"m = {m}, R = {R}: {len(h)} halting, bound {(3 * (m + 3 * R) + 1) ** (R + 1)}")


if __name__ == "__main__":
    main()
