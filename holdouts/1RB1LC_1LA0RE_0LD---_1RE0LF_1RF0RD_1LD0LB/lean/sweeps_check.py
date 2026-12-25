"""Checks the theorems of Sweeps.lean against the real run of 1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB: at every
record `0^inf D> 0 X` of the first STEPS steps, the tape at the next record must be the one the theorems give.

usage: python3 sweeps_check.py [STEPS]      (default 2*10^7, about 30 s)
"""
import collections
import re
import sys

M = "1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB"
S = "01100"
JUNCTION = {"11": ("11", "10"), "010": ("010", "101"), "00": ("00", None)}


def records(steps):
    """The cells right of `D> 0` at every record, blank end cut."""
    tm = [(int(r[3 * s]), 1 if r[3 * s + 1] == "R" else -1, ord(r[3 * s + 2]) - 65) if r[3 * s] != "-" else None
          for r in M.split("_") for s in (0, 1)]
    size = 1 << 16
    t = bytearray(2 * size)
    p = lo = hi = size
    q = 0
    for _ in range(steps):
        w, d, q2 = tm[2 * q + t[p]]
        t[p] = w
        p += d
        q = q2
        if p > hi:
            hi = p
        elif p < lo:
            lo = p
            if q == 3:
                yield t[p + 1:hi + 1].translate(bytes([48, 49]) + bytes(254)).decode().rstrip("0")


def predict(x):
    """(theorems used, next record), or (reason, None) where the theorems do not apply."""
    m = re.match(r"((?:(?:10)*01100)*)((?:10)*)(11|010|00)", x + "0" * 12)
    if not m or m.end() > len(x):
        return "no junction, or only the end of the tape after it", None
    pre, b, w = m.group(1), len(m.group(2)) // 2, m.group(3)
    rest = x[m.end():]
    blocks = [len(u) // 2 for u in pre.split(S)[:-1]] if pre else []
    if any(n < 2 for n in blocks[1:]):
        return "a block below 2 between", None
    if w == "00" and b < 2:
        return "junction 00 after a block below 2", None
    y = "10" * (b - 2) + S + "1" + rest if w == "00" else "10" * b + JUNCTION[w][1] + rest
    if not blocks:
        return ("sweep_first", w), "10" + y
    mid0 = "".join("10" * n + S for n in blocks[1:]) + "1010" + y
    if blocks[0] == 0:
        return ("sweep_zero", w), "10101" + mid0
    return ("sweep_one" if blocks[0] == 1 else "sweep_two", w), "10" * (blocks[0] - 1) + S + mid0


def main():
    steps = int(float(sys.argv[1])) if len(sys.argv) > 1 else 2 * 10 ** 7
    count, bad, last = collections.Counter(), 0, None
    for x in records(steps):
        if last is not None:
            key, y = last
            count[key] += 1
            bad += y is not None and y.rstrip("0") != x
        last = predict(x)
    for key, n in count.most_common():
        print(n, *([key] if isinstance(key, str) else key))
    print("records", sum(count.values()), "mismatches", bad)


if __name__ == "__main__":
    main()
