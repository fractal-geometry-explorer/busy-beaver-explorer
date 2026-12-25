#!/usr/bin/env python3
"""Go back one trip: which tapes make a given row of plain groups?

In front stands a plain list that ends in `a 2`.  A special group behind it can turn the end into
`1.1 2`, and one trip later into `2 2`.  For each row c1 c2 ... this counts the cell strings behind
`a 2` from which one trip makes `1.1 2 c1 c2 ...`.  The search is exact for all trips that cross no
border more than 20 times (the table of trip.py edges20).

    before.py [c1 c2 ...]     without arguments: the single groups 2 to 10, for each a up to 17
"""
import sys

import trip

DONE = ()


def table():
    """state -> list of (cell read, cell written, next state), and the states at the left end"""
    edges = trip.full_table()
    out = {}
    for state, read, after, write in edges:
        out.setdefault(state, []).append((str(read), str(write), after))
    out[DONE] = [("0", "0", DONE), ("1", "1", DONE)]
    return out


def plain(groups):
    return "".join("1" * a + "0100" for a in groups)


def forward(out, cells, starts, keep):
    """(state, last cells written) after reading the cells"""
    now = {(s, "") for s in starts}
    for cell in cells:
        now = {(after, (tail + write)[-keep:]) for s, tail in now
               for read, write, after in out.get(s, ()) if read == cell}
    return now


def behind(out, starts, front, row):
    """all cell strings behind the front that a trip turns into 1.1 2 row"""
    target = "0010100" + plain([2] + row)[:-2]
    found = set()
    for state, tail in forward(out, "0" + plain(front), starts, 24):
        if state == DONE:
            continue
        for cut in range(4, min(len(target), 20)):
            if not tail.endswith(target[:cut]):
                continue
            now = {(state, "")}
            for cell in target[cut:]:
                now = {(after, seen + read) for s, seen in now
                       for read, write, after in out.get(s, ()) if write == cell}
            found |= {seen for _, seen in now}
    return found


def main():
    out = table()
    starts = list(trip.LEFT_END)
    if len(sys.argv) > 1:
        row = [int(x) for x in sys.argv[1:]]
        for a in range(2, 18):
            found = behind(out, starts, [2, 4, 4, 4, a, 2], row)
            example = min(found, key=lambda s: (len(s), s), default="")
            print(f"a = {a}: {len(found)} strings", trip.pairs("0" + example) if example else "")
        return
    for before in (3, 4, 6, 7):
        for a in range(2, 18):
            counts = [len(behind(out, starts, [2, 4, 4, before, a, 2], [c])) for c in range(2, 11)]
            if any(counts):
                print(f"{before} {a} 2, then 2..10:", *counts)


if __name__ == "__main__":
    main()
