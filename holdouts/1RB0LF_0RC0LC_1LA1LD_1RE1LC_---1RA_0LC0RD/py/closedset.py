"""A tape in the 7-state set of README.md, "A closed set that fails", from which the machine halts.

python3 py/closedset.py       about a second, plain table simulation
"""
TABLE = "1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD"
# transitions of the automaton: NEXT[state][cell], read from the far end of the tape towards the head
NEXT = [(0, 1), (2, 3), (3, 4), (5, 1), (5, 6), (5, 5), (5, 4)]
ACCEPT = {3, 6}
B = "1111100"


def in_set(right):
    s = 0
    for c in reversed(right):
        s = NEXT[s][int(c)]
    return s in ACCEPT


def tape(walls, first, gaps):
    """cells right of the head: the left end, `first` blocks, then each odd run of ones followed by its blocks"""
    return "111100" + B * first + "".join("1" * k + "00" + B * g for k, g in zip(walls, gaps)) + "11111"


def run(right, limit=10**8):
    """from state C on a 0, blank to the left: steps until the halt, and for each later visit (state C on a 0, blank
    to the left) its step and whether the tape is in the set"""
    t = {}
    for s, row in enumerate(TABLE.split("_")):
        for c in (0, 1):
            x = row[3 * c:3 * c + 3]
            t[2 * s + c] = None if x[0] == "-" else (int(x[0]), 1 if x[1] == "R" else -1, 2 * "ABCDEF".index(x[2]))
    pad = 10000
    cells = bytearray(pad) + bytearray([0]) + bytearray(int(c) for c in right) + bytearray(pad)
    p, q, lo = pad, 4, pad     # lo: no cell to the left of it has been visited
    homes = []
    for n in range(limit):
        x = cells[p]
        if q == 4 and x == 0 and n and p <= lo + 60 and not any(cells[lo:p]):
            homes.append((n, in_set("".join(map(str, cells[p + 1:])).rstrip("0"))))
        a = t[q + x]
        if a is None:
            return n, homes
        cells[p] = a[0]
        p += a[1]
        q = a[2]
        if p < lo:
            lo = p
    return None


if __name__ == "__main__":
    right = tape([9, 9, 3, 13], 2, [4, 22, 72, 248])
    print(len(right), "cells, in the set:", in_set(right))
    steps, visits = run(right)
    for n, ok in visits:
        print("step %d: back at the left end in state C, tape %s the set" % (n, "in" if ok else "outside"))
    print("halts after", steps, "steps")
