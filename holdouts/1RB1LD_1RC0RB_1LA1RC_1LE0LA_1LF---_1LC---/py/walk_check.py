"""The Lean walk of lean/Walk.lean and lean/WalkComplete.lean (`rbW`) against W of map.py.

`rbW` reads the counter N (with its top digit) as a bit list: N even gives (i, delta) = (0, 4); N = 1 R reads the
pairs of R + 1, written one digit wider (`inc (R ++ [false])`), lowest pair first, starting with deficit 0.
map.py's W gives (j, delta) with j = 2 i + 1.  `rebuild_complete` needs 2 i + 2 <= |N|, which every step of map.py
satisfies (it asks for j <= |N| - 2); the theorem also covers the walks that stop on the top pair (j = |N| - 1).

usage: python3 walk_check.py B T     every N < 2^B and T random counters of 50 to 400 digits
"""
import os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from map import W, OUT


def walk(pairs):
    k = p = e = 0
    for lo, hi in pairs:
        if (lo, hi) == (0, 0): k += 1; continue
        if (lo, hi) == (1, 0):
            e = e * 2 ** (5 * k + 5) + 2 ** (5 * k + 3) * (2 ** (2 * k + 3) - 1); p += k + 1; k = 0; continue
        if (lo, hi) == (0, 1): return p + k + 1, e * 2 ** (5 * k + 7) + 2 ** (5 * k + 5) * (2 ** (2 * k + 4) - 1) + 1
        return p + k + 1, e * 2 ** (5 * k + 7) + 2 ** (5 * k + 5) * (2 ** (2 * k + 3) - 1) + 4
    return None


def rbW(N, L):
    """N as a list of L digits"""
    if N & 1 == 0: return 0, 4
    X = (N >> 1) + 1                       # L digits: R has L - 1, one more for the carry
    bits = [(X >> t) & 1 for t in range(L)]
    bits += [0] * (len(bits) % 2)
    return walk([(bits[t], bits[t + 1]) for t in range(0, len(bits), 2)])


def check(N):
    L = N.bit_length()
    r = rbW(N, L)
    j, d = W(N)
    covered = r is not None and 2 * r[0] + 2 <= L      # where rebuild_complete applies
    if covered and (2 * r[0] + 1 != j or r[1] != d): return False
    return covered or j > L - 2                         # every step of map.py is covered


def main():
    B, T = int(sys.argv[1]), int(sys.argv[2])
    bad = 0; n = 0
    for N in range(1, 1 << B):
        n += 1; bad += not check(N)
    rnd = random.Random(1)
    for _ in range(T):
        N = rnd.getrandbits(rnd.randint(50, 400)) | 1 << 49
        n += 1; bad += not check(N)
    print(f"{n} counters, {bad} differences")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
