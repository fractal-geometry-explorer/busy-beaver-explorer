#!/usr/bin/env python3
"""Which solid blocks 1^N, N odd, lead to a halt?  Checks the walk of lean/Few.lean against py/emap.py's map and counts halting N.

  sizes    halting N in [2^j, 2^(j+1)), each start followed until the block is 2^30 times larger
  bound    halting N below 2^m within R + 1 rounds against (3 (m + 3R) + 1)^(R + 1), and that no two of them have the same history
  rounds   rounds and epochs of the real run, by the size of the block
"""
import sys


def turn(d, n, k):
    """One turn from D (d = 1) or A (d = 0), n odd; None is the halt."""
    if k == 1:
        return None
    if 2 * k < n + 5:
        return 1 - d, n + 6 - 2 * k, 2 * k
    if d:
        return (1, 1, 2 * k + 2) if 2 * k == n + 5 else (1, 2 * n + 7, k - (n + 5) // 2)
    return (1, 3 if (k - (n + 5) // 2) % 2 else 1, 2 * k)


def emap(d, n, k):
    """The left-end map as in lean/Map.lean."""
    if k == 0:
        return (1 - d, n + 3, 0) if n % 2 == 0 else (1, 3 if d else 1, (n + 1) // 2)
    if n % 2 == 0:
        return (1 - d, n + 7, 0) if k == 1 else (1 - d, n + 4, k - 1)
    if k == 1:
        return None
    if 2 * k > n + 5:
        return d, 2 * n + 6 + d, k - (n + 5) // 2
    return (d, 2 * n + 9 + d, 0) if 2 * k == n + 5 else (1 - d, n + 6 - 2 * k, 2 * k)


def compare(top=200):
    for d in (0, 1):
        for n in range(1, top, 2):
            for k in range(1, top):
                y, x = turn(d, n, k), (d, n, k)
                for _ in range(2 * top):
                    x = emap(*x)
                    if x == y:
                        break
                else:
                    raise SystemExit(f"differs at {d, n, k}")
    print(f"turn agrees with the left-end map for all odd n < {top} and k < {top}")


def history(d, N, rounds, top):
    """The history up to the halt, or None if there is none within the rounds or below the size top."""
    x, hist, run = (1, 3 if d else 1, (N + 1) // 2), [], 0
    while len(hist) < rounds and x[1] + 2 * x[2] < top:
        d, n, k = x
        y = turn(d, n, k)
        if y is None:
            return tuple(hist + [(run, 0)])
        if d and 2 * k > n + 5:
            run += 1
        else:
            hist.append((run, 1 if 2 * k < n + 5 else 2 + (k - (n + 5) // 2) % 2))
            run = 0
        x = y
    return None


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else "bound"
    if what == "sizes":
        for d in (0, 1):
            print("AD"[d], [sum(history(d, N, 10 ** 9, N << 30) is not None for N in range(2 ** j + 1, 2 ** (j + 1), 2)) for j in range(2, 15)])
    elif what == "rounds":
        x, rounds, epochs, t = (1, 3, 2), 0, 0, 1
        while x[2].bit_length() < 3000:
            y = turn(*x)
            rounds += not (x[0] and 2 * x[2] > x[1] + 5)
            epochs += y[1] <= 3 and y[2] >= 2 * x[2] and (x[0] == 0 or 2 * x[2] == x[1] + 5) and 2 * x[2] >= x[1] + 5
            x = y
            if (x[1] + 2 * x[2]).bit_length() >= 1000 * t:
                print(f"{1000 * t} bits: {epochs} epochs, {rounds} rounds")
                t += 1
    else:
        compare()
        for d in (0, 1):
            for m in (6, 10, 14, 17):
                for R in (0, 1, 2, 5):
                    h = [x for N in range(1, 2 ** m - 4, 2) if (x := history(d, N, R + 1, 2 ** 99)) is not None]
                    h = [x for x in h if len(x) <= R + 1]
                    assert len(h) == len(set(h)) < (3 * (m + 3 * R) + 1) ** (R + 1)
                    print("AD"[d], f"m = {m}, R = {R}: {len(h)} halting, bound {(3 * (m + 3 * R) + 1) ** (R + 1)}")


if __name__ == "__main__":
    main()
