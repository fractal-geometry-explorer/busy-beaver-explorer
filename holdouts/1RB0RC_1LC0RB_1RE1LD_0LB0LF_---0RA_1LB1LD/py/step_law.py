#!/usr/bin/env python3
"""Is a weighted count of short words the same after every step of 1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD away from the ends of the tape?

The count: weights of words that lie wholly left of the head, other weights for words wholly right of it, and a term g that depends only on the state
and the cells within RADIUS of the head. Every step then asks for one difference of two values of g. The program takes all surroundings that the
run shows in STEPS steps at least 80 cells from both ends, and tests that these demands agree on every cycle. Tested:
    energy: left n(11) + 2 n(1001) + 2 n(10101), right n(1)         width: left n(11) + 2 n(101) + 3 n(1001), right n(11) + 2 n(101)
and, as a control, the energy with one weight changed, which must fail.

    python3 step_law.py [STEPS] [RADIUS]        (6e5 10: a minute)
"""
import collections
import sys

MACHINE = "1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD"
LAWS = {"energy": ({"11": 1, "1001": 2, "10101": 2}, {"1": 1}),
        "width": ({"11": 1, "101": 2, "1001": 3}, {"11": 1, "101": 2}),
        "control": ({"11": 1, "1001": 2, "10101": 1}, {"1": 1})}
TABLE = {(s, b): (w[3 * b], 1 if w[3 * b + 1] == "R" else -1, ord(w[3 * b + 2]) - 65)
         for s, w in enumerate(MACHINE.split("_")) for b in (0, 1) if w[3 * b] != "-"}


def situations(steps, h):
    tape, p, s, low, high, seen = [0] * 20000, 10000, 0, 10000, 10000, set()
    for n in range(steps):
        if n > 20000 and low + 80 < p < high - 80:
            seen.add((s, tuple(tape[p - h:p + h + 1])))
        w, d, s2 = TABLE[s, tape[p]]
        tape[p], p, s = int(w), p + d, s2
        low, high = min(low, p), max(high, p)
    return seen


def count(cells, weights, first, last):
    """Weights of the words that lie in cells[first:last]."""
    return sum(v * (cells[i:i + len(w)] == w) for w, v in weights.items() for i in range(first, last - len(w) + 1))


def main():
    steps, radius = int(float(sys.argv[1])) if len(sys.argv) > 1 else 600000, int(sys.argv[2]) if len(sys.argv) > 2 else 10
    h = radius + 6
    links = {name: collections.defaultdict(set) for name in LAWS}
    for s, cells in situations(steps, h):
        old = "".join(map(str, cells))
        w, d, s2 = TABLE[s, cells[h]]
        new, q = old[:h] + w + old[h + 1:], h + d
        a, b = (s, old[h - radius:h + radius + 1]), (s2, new[q - radius:q + radius + 1])
        for name, (left, right) in LAWS.items():
            change = (count(new, left, h - 6, q) - count(old, left, h - 6, h) + count(new, right, q + 1, h + 7) - count(old, right, h + 1, h + 7))
            links[name][a].add((b, -change))
            links[name][b].add((a, change))
    for name, graph in links.items():
        g, pieces, wrong = {}, 0, 0
        for z in graph:
            if z not in g:
                pieces, g[z], todo = pieces + 1, 0, [z]
                while todo:
                    x = todo.pop()
                    for y, v in graph[x]:
                        if y not in g:
                            g[y] = g[x] + v
                            todo.append(y)
                        elif g[y] != g[x] + v:
                            wrong += 1
        print(f"{name}: {len(graph)} surroundings of radius {radius} in {pieces} piece(s), {wrong} contradictions" +
              (f"; g from {min(g.values())} to {max(g.values())}" if not wrong else ""))


if __name__ == "__main__":
    main()
