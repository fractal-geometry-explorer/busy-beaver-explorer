"""Check trip_A and trip_B of lean/Carry.lean against the raw run of 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---.

At each visit of the right end (head in F on the blank cell after the tape) the tape is read from the right as a
last block `(010)^X`, then pairs of a digit `0110` and a block, down to the first thing that is not such a pair.
If that ends in 1, trip_A gives the next visit; if it is `(010)^2 0`, trip_B does.  Prints how many visits each
theorem predicts exactly, how many are other events, and any visit where a theorem applies but the tape differs.

usage: python3 trips.py STEPS        (3e7 steps: about two minutes)
"""
import sys

M = "1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---"
TR = {}
for q in range(6):
    for b in range(2):
        p = M[q * 7 + b * 3:q * 7 + b * 3 + 3]
        TR[q, b] = None if p[0] == '-' else (int(p[0]), 1 if p[1] == 'R' else -1, ord(p[2]) - 65)


def blocks_from_right(s):
    n = 0
    while s.endswith("010"):
        s = s[:-3]
        n += 1
    return s, n


def predict(s):
    """(theorem, next tape) or None."""
    s, x = blocks_from_right(s)
    if x < 1:
        return None
    carried = []                       # block sizes, right to left
    while s.endswith("0110"):
        rest, b = blocks_from_right(s[:-4])
        if b < 1:
            return None
        s = rest
        carried.append(b)
    carried.reverse()
    if s.endswith("1"):
        name, s, k = "trip_A", s[:-1] + "0", 0
    elif s.endswith("0100100"):
        name, s, k = "trip_B", s[:-7] + "0111", 1
    else:
        return None
    if not carried:
        return name, s + "010" * (x + 1 + k)
    out = s + "010" * (carried[0] + k)
    for b in carried[1:]:
        out += "1" + "010" * (b + 1)
    return name, out + "1" + "010" * (x + 2)


def main():
    steps = int(float(sys.argv[1]))
    t = [0] * 400000
    pos = hi = 200000
    q = 0
    prev = None
    count = {"trip_A": 0, "trip_B": 0, "other": 0, "mismatch": 0}
    for n in range(steps):
        x = TR[q, t[pos]]
        if x is None:
            print("HALT", n)
            break
        t[pos], pos, q = x[0], pos + x[1], x[2]
        if pos > hi:
            hi = pos
        if q == 5 and pos == hi:
            cur = "".join(map(str, t[:pos])).lstrip("0")
            if prev is not None:
                want = predict(prev)
                if want is None:
                    count["other"] += 1
                elif want[1].lstrip("0") == cur:      # trip_A at the leftmost 1 leaves a blank cell
                    count[want[0]] += 1
                else:
                    count["mismatch"] += 1
                    print("MISMATCH", want[0], prev[-60:], cur[-60:])
            prev = cur
    print(count)


if __name__ == "__main__":
    main()
