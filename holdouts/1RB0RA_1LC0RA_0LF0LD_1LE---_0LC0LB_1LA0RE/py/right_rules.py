"""Automaton for the tested rules on the right half of 1RB0RA_1LC0RA_0LF0LD_1LE---_0LC0LB_1LA0RE, read from the far end to the head.

Rules, on the distances between neighbouring 1s: only 1, 2 and 3; no 1 directly after a 1 or a 3; between two 3s, a stretch of 2s only has even
length; after the last 3, a stretch of 2s only has odd length. The J distances next to the head are free. The other parts of a state are the
parities of the runs of 2s in the part next to the head, and with ND = 1 also those of the part behind it.
python3 right_rules.py OUT [J] [ND]     writes "states sink" and one line "next on 0, next on 1" for each state
"""
import sys


def build(J=1, ND=0, C=6):
    def step(s, c):
        if s is None:
            return None if c == 0 else ((0, "end", None, 0, 0, ()), (), 0)
        if s == "bad":
            return s
        old, near, zeros = s
        if c == 0:
            return old, near, min(zeros + 1, C - 1)
        near += (zeros + 1,)
        if len(near) > J:
            g, near = near[0], near[1:]
            after1, kind, last, even_inside, f, behind = old
            if g > 3 or (after1 and g != 2):
                return "bad"
            if g == 2:
                old = (0, kind, last, even_inside, 1 - f, behind)
            elif g == 1:
                if last is None:
                    old = (1, kind, f, 0, 0, behind)
                else:
                    old = (1, kind, last, int(even_inside or f == 0), 0, behind)
            else:
                if last is None and f == (0 if kind == "end" else 1):
                    return "bad"
                old = (0, "3", None, 0, 0, (((kind, last, even_inside, f),) + behind)[:ND])
        return old, near, 0

    index, states, table = {None: 0}, [None], []
    for s in states:
        row = []
        for c in (0, 1):
            n = step(s, c)
            if n not in index:
                index[n] = len(states)
                states.append(n)
            row.append(index[n])
        table.append(row)
    return table, index["bad"]


if __name__ == "__main__":
    table, bad = build(*map(int, sys.argv[2:4]))
    with open(sys.argv[1], "w") as f:
        f.write(f"{len(table)} {bad}\n" + "".join(f"{a} {b}\n" for a, b in table))
    print(len(table), "states")
