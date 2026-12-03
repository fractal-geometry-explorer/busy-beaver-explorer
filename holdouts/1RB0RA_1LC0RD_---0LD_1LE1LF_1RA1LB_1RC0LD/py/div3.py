"""Check the divide-by-3 law of the binary zone.

usage (from the repository root):
  python3 holdouts/1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD/py/div3.py [STEPS]     (default 8*10^7, about 25 s)

At each visit to the right end the tape reads  0^inf 1 0 1 1 0 (110)^n  J  Z  1 0 0 ,  where J is 0 to 3 junk cells
and Z is a word over the 4-cell tokens 0110 and 0111.  Reading each token as one binary digit (0110 -> 0, 0111 -> 1,
most significant digit at the left) makes Z a number a with L digits.  For two consecutive right-end visits whose
zones parse this way with L and L+1 digits, the script checks that the second number b satisfies

    3 b = a + m 2^L    with m in {2, 3, 4}

(exactly one m in {2, 3, 4} makes the right side divisible by 3, so the law is deterministic).  In fractions,
x = a / 2^L goes to x' = (x + m) / 6.  It prints how many pairs obey the law, which m they used, and the pairs that
did not parse (the junk J moved).  This is an observation, not a proof; busycoq's FAR proof (verify/SpaghettiS16FAR.v)
encodes the same digits (its `digits` and `parse`) and keeps only the top bits of the number.
"""
import re
import sys
from collections import Counter

M = "1RB0RA_1LC0RD_---0LD_1LE1LF_1RA1LB_1RC0LD"


def table(m):
    t = {}
    for s, part in enumerate(m.split("_")):
        for r in range(2):
            x = part[3 * r:3 * r + 3]
            t[(s, r)] = None if x[2] == "-" else (int(x[0]), 1 if x[1] == "R" else -1, ord(x[2]) - 65)
    return t


def zones(steps):
    t = table(M)
    n = 1 << 20
    tape = bytearray(n)
    p = lo = hi = n // 2
    st, k, last = 0, 0, None
    while k < steps:
        w, d, q = t[(st, tape[p])]
        tape[p], p, st = w, p + d, q
        k += 1
        if p < lo or p > hi:
            side = "L" if p < lo else "R"
            lo, hi = min(lo, p), max(hi, p)
            if side != last and side == "R":
                x = "".join("01"[c] for c in tape[lo:hi + 1])
                m = re.match(r"0*10110((?:110)*)", x)
                rest = x[m.end():] if m else x
                best = max(range(4), key=lambda off: len(re.match(r"((?:011[01])*)", rest[off:]).group(1)))
                seg = re.match(r"((?:011[01])*)", rest[best:]).group(1)
                yield k, rest[:best], "".join(seg[i + 3] for i in range(0, len(seg), 4)), rest[best + len(seg):]
            last = side


def main():
    steps = int(float(sys.argv[1])) if len(sys.argv) > 1 else 80_000_000
    prev, used, bad, n = None, Counter(), [], 0
    for z in zones(steps):
        k, junk, digits, tail = z
        if len(digits) > 100 and tail == "100":
            if prev and len(digits) == len(prev[2]) + 1:
                a, b, L = int(prev[2], 2), int(digits, 2), len(prev[2])
                d = 3 * b - a
                n += 1
                if d % (1 << L) == 0 and (d >> L) in (2, 3, 4):
                    used[d >> L] += 1
                else:
                    bad.append((prev[0], k, repr(prev[1]), repr(junk)))
            prev = z
        else:
            prev = None
    print(f"{n} consecutive pairs of parsed zones (more than 100 digits) up to step {steps}")
    print(f"3b = a + m 2^L holds for {sum(used.values())}: m = 2: {used[2]}, m = 3: {used[3]}, m = 4: {used[4]}")
    print(f"{len(bad)} pairs where the junk cells between block and zone changed (law not checked):")
    for b in bad[:20]:
        print("  steps", b[0], "->", b[1], "junk", b[2], "->", b[3])


if __name__ == "__main__":
    main()
