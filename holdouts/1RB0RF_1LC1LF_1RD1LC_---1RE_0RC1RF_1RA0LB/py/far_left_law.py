"""The clock at the left end, tested on every far-left visit of a run.
Input: the output of tools/c/treememo.cpp (one line per new leftmost or rightmost cell).
    g++ -O3 -o treememo tools/c/treememo.cpp
    ./treememo 1RB0RF_1LC1LF_1RD1LC_---1RE_0RC1RF_1RA0LB 1000 1000000 3e3 3e6 > run.txt     # stop it when you like
    python3 py/far_left_law.py run.txt
At a visit the right part of the tape shows the counter: a block 1^(4z+3) 0 is z zero bits and a one bit, and the last
such 0, before the closing 1 0 1 0, marks the width w of the round.  Kinds: C and F arrivals ("grow"), and B arrivals ("eat").
Law: read the counter as a clock 2^w + n.  After an "eat", every visit up to and including the next "eat" comes a power of two
of ticks later; if that power is 2^m with m > w0, the visit is in round m at number n0 + 2^w0 (clock_visit, lean/FarLeft.lean).
Output: step, kind, round w, number n, and the ticks since the last "eat" (as the nearest power of two and the difference)."""
import re
import sys


def number(tape):
    """(w, n) from the tape at a visit, or None if the right part is not in counter form"""
    m = re.search(r"((?:(?:1111)*1110)+)1010$", tape)
    if not m:
        return None
    bits = []
    for b in re.findall(r"1*0", m.group(1)):
        bits += [0] * ((len(b) - 4) // 4) + [1]
    return len(bits) - 1, sum(1 << i for i, b in enumerate(bits[:-1]) if b)


def bits(n):
    return "+".join("2^%d" % i for i in range(n.bit_length()) if n >> i & 1) or "0"


base = None
prev = None
hit = tot = 0
for l in open(sys.argv[1]):
    p = l.split()
    if len(p) < 9 or p[3] != "L" or float(p[1]) < 1e6:
        continue
    t = p[-1].replace(">", "")
    kind = {"B": "eat", "C": "grow1", "F": "grow2"}[p[2]]
    if prev == "B" or (prev == "C" and p[2] == "F" and eaten):  # the second and third new cell of an "eat" visit
        prev = p[2]
        continue
    prev = p[2]
    eaten = p[2] == "B"
    r = number(t)
    if r is None:
        print(p[1], kind, "right part not in counter form")
        base = None
        continue
    w, n = r
    s = "%s %s w=%d n=%s" % (p[1], kind, w, bits(n))
    if base is not None:
        tot += 1
        e = (1 << w) + n - base
        m = max(e, 1).bit_length()
        m = min((m - 1, m), key=lambda j: abs(e - (1 << j)))
        d = e - (1 << m)
        hit += d == 0
        s += "   2^%d ticks" % m if d == 0 else "   %d ticks: 2^%d %+d" % (e, m, d)
    print(s)
    if eaten:
        base = (1 << w) + n
print("%d of %d visits at an exact power of two" % (hit, tot))
