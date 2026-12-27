"""Checks two things that the run limit rests on (README, "The runs stay below 22"), on the raw machine.

1. The rule for a pass on runs of ones gives the tape of the raw machine at every tick (B reads a new blank cell at the right end).
2. From tick START on, no tape at a tick, and none between two passes, has a pattern of run_limit_22.txt.
   Blank cells on the left count as empty runs, the tail as runs of one.

    python3 run_rule.py [STEPS] [START]        default 6000000 3000, about 30 seconds
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MACHINE = "1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB"
LIMIT = 22
BLANK = 8


def table():
    t = {}
    for i, row in enumerate(MACHINE.split("_")):
        for b in (0, 1):
            w, d, s = row[3 * b:3 * b + 3]
            t[i, b] = None if w == "-" else (int(w), 1 if d == "R" else -1, ord(s) - 65)
    return t


def runs(cells):
    out, r = [], 0
    for x in cells:
        if x:
            r += 1
        else:
            out.append(r)
            r = 0
    return out + [r]


def tick(tape):
    """All tapes that the passes of one tick leave; each pass starts at the rightmost empty run."""
    tapes, t = [], [0] * BLANK + tape
    while True:
        j = max(i for i, x in enumerate(t) if x == 0)
        out, p, e, right = t[:j - 1], t[j - 1] + 2, 0, t[j + 1:]
        for i, r in enumerate(right):
            k = r - e
            e = 0
            while k > 3:
                out.append(p + 2)
                p = 0
                k -= 3
            if k == 3:
                p += 4
            elif k == 2:
                p, e = p + 4, 1
            elif k == 1:
                out.append(p)
                p = 1
            else:
                t = out + [p] + right[i + 1:]
                break
        else:
            return tapes + [out + [p]]
        tapes.append(t)


def core(t):
    a, b = 0, len(t)
    while a < b and t[a] == 0:
        a += 1
    while b > a and t[b - 1] <= 1:
        b -= 1
    return t[a:b]


def main():
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 6000000
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    with open(os.path.join(HERE, "..", "run_limit_22.txt")) as f:
        listed = {tuple(map(int, line.split())) for line in f}
    longest = max(map(len, listed))
    rule = table()
    size = 1 << 16
    cells = bytearray(size)
    pos = low = high = size // 2
    state = n = same = checked = top = 0
    different = []
    before = None
    for _ in range(steps):
        b = cells[pos]
        if state == 1 and b == 0 and pos >= high:
            n += 1
            now = runs(cells[low:pos])
            if before is not None:
                tapes = tick(before)
                if core(tapes[-1]) == core(now):
                    same += 1
                else:
                    different.append(n)
                if n > start:
                    for t in tapes:
                        t = [0] * BLANK + t
                        checked += 1
                        top = max(top, max(t))
                        for size_ in range(2, longest + 1):
                            hit = listed.intersection(zip(*(t[i:] for i in range(size_))))
                            assert not hit, (n, hit)
            before = now
        w, d, state = rule[state, b]
        cells[pos] = w
        pos += d
        high = max(high, pos)
        low = min(low, pos)
    print(f"{n} ticks; the rule agrees at {same}, differs at {different}")
    print(f"{checked} tapes after tick {start} avoid the list; longest run {top}")
    assert top < LIMIT


if __name__ == "__main__":
    main()
