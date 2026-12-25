#!/usr/bin/env python3
"""The long trips of the head as two exact finite transducers, for 1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF and its sister with E0 = 1RE.

A front is the moment when the head reaches a cell it has not read on this trip: the head state and the last W = 9 cells behind it. From a
front and the next cell the table alone decides what happens until the next front, or until the head comes back out of the W cells: then the
trip turns and a trip the other way starts. This program follows every front under both values of the next cell, starting from a front
that the run has after 1,000 steps, and through every turn. The set of fronts is finite and closed, so it describes every trip on every tape
that the run can meet. Checked on the way:
  - the head halts only on a trip left, in state D reading 0, and the cell read before was a 0 too;
  - no window behind a front of a trip right, and none that a turn at the end of a trip left leaves behind, has 00 in it. So the
    cells that a trip left reads have no 00 except at the blank left end, and a halt is possible only there.
Then the transducers are made minimal (each output cell as early as possible).

    python3 trips.py [MACHINE]        a second
"""
import sys

W = 9


class Front:
    def __init__(self, text):
        self.t = {("ABCDEF"[i], b): w[3 * int(b):3 * int(b) + 3] for i, w in enumerate(text.split("_")) for b in "01"}

    def advance(self, d, state, window, cell):
        """(kind, state, cells): kind front, turn or halt. window and cells are in the order of the trip, nearest cell last."""
        t, p = list(window) + [cell], len(window)
        while True:
            w, move, n = self.t[state, t[p]]
            if w == "-":
                return "halt", state, "".join(t)
            t[p], state = w, n
            p += 1 if move == d else -1
            if p < 0:
                return "turn", state, "".join(t)
            if p == len(t):
                return "front", state, "".join(t)

    def first(self, steps=1000):
        """The first front of a trip right after the given number of steps, found by looking back over the run."""
        t, p, s, run = {}, 0, "A", []
        for _ in range(steps + 4000):
            run.append((p, s))
            w, move, n = self.t[s, t.get(p, "0")]
            t[p], s = w, n
            p += 1 if move == "R" else -1
        t, p, s, low, high, right = {}, 0, "A", 0, 0, True
        for k in range(steps + 4000):
            if right:
                if p > high:
                    high = p
                    if k >= steps:
                        return s, "".join(t.get(p - i, "0") for i in range(W, 0, -1))
                elif p < high - W:
                    right, low = False, p
            elif p < low:
                low = p
            elif p > low + W:
                right, high = True, p
            w, move, n = self.t[s, t.get(p, "0")]
            t[p], s = w, n
            p += 1 if move == "R" else -1


def closed(m):
    start = ("R",) + m.first()
    seen, todo, step = {start}, [start], {}
    while todo:
        d, s, w = todo.pop()
        for b in "01":
            kind, n, cells = m.advance(d, s, w, b)
            step[(d, s, w), b] = kind, n, cells
            if kind == "halt":
                assert d == "L" and s == "D" and b == "0" and before(step, (d, s, w)) == {"0"}, (d, s, w, b)
                continue
            nxt = (d, n, cells[1:]) if kind == "front" else ("L" if d == "R" else "R", n, cells[::-1][1:])
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    return seen, step


def before(step, front):
    """The cells read just before this front, as far as they are known."""
    return {b for ((d, _, _), b), (kind, n, cells) in step.items() if kind == "front" and (d, n, cells[1:]) == front}


def common(a, b):
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    return a[:i]


def minimal(seen, step, d):
    states = [q for q in seen if q[0] == d]
    ahead = {q: None for q in states}  # what the output must begin with
    changed = True
    while changed:
        changed = False
        for q in states:
            best = None
            for b in "01":
                kind, n, cells = step[q, b]
                if kind == "front":
                    nxt = d, n, cells[1:]
                    if ahead[nxt] is None:
                        continue
                    v = cells[0] + ahead[nxt]
                else:
                    v = cells if kind == "turn" else cells[:-1]
                best = v if best is None else common(best, v)
            if best is not None and best[:30] != ahead[q]:
                ahead[q], changed = best[:30], True
    edge = {}
    for q in states:
        for b in "01":
            kind, n, cells = step[q, b]
            out = cells[0] + ahead[d, n, cells[1:]] if kind == "front" else cells if kind == "turn" else cells[:-1]
            edge[q, b] = out[len(ahead[q]):], (d, n, cells[1:]) if kind == "front" else (kind, n)
    cls = {q: 0 for q in states}
    while True:
        ids = {}
        new = {q: ids.setdefault((cls[q],) + tuple((edge[q, b][0], cls.get(edge[q, b][1], edge[q, b][1])) for b in "01"), len(ids))
               for q in sorted(states)}
        if len(ids) == len(set(cls.values())):
            break
        cls = new
    print(f"trips {'right' if d == 'R' else 'left'}: {len(states)} fronts, minimal transducer of {len(ids)} states")
    done = set()
    for q in sorted(states, key=lambda q: cls[q]):
        if cls[q] not in done:
            done.add(cls[q])
            print("  %2d (%s, owes %s):" % (cls[q], q[1], ahead[q] or "-"), ";  ".join(
                f"{b} writes {edge[q, b][0] or '-'} -> {cls[edge[q, b][1]] if edge[q, b][1] in cls else ' '.join(edge[q, b][1])}" for b in "01"))


def main():
    text = sys.argv[1] if len(sys.argv) > 1 else "1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF"
    seen, step = closed(Front(text))
    for q in seen:
        if q[0] == "R":
            assert "00" not in q[2], q
    print(text, len(seen), "fronts, closed; a halt needs 00 on a trip left, and no trip right leaves 00 behind")
    minimal(seen, step, "R")
    minimal(seen, step, "L")


if __name__ == "__main__":
    main()
