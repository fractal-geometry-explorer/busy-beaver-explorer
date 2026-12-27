#!/usr/bin/env python3
"""Look for a proof that a machine never halts when one side starts blank and the other side is arbitrary.  (tools/oneside/README.md)

    pip install python-sat
    python3 tools/oneside/automaton.py MACHINE R 2 12     # R: the right side is the blank one; 2 to 12 states

The proof is a finite automaton that reads the known side from its far end towards the head, together with a table T: "if the head enters the known side in state q over a word of class S, it can come back out in state r over a
word of class U".  A SAT solver looks for an automaton whose least table never reaches the halting transition.
  d[s][b]      class of the word b w, where w has class s; class 0 is the blank word
  D(q,S)       the head enters, in state q, the first cell of a word of class S
  E(q,S;p,b,s) after such an entry the head is on that first cell in state p, reads b, and the rest has class s
  T(q,S;r,U)   after such an entry the head leaves in state r and the word has class U
  R(q,s)       the head is in state q on a free cell that was never read, and the known side has class s
The start is state A on a blank cell, so D(A,0).  "none" is a complete answer for that number of states."""
import sys
import time

from pysat.solvers import Solver


def table(machine, side):
    t = {}
    for q, part in enumerate(machine.split('_')):
        for b in (0, 1):
            a = part[3 * b:3 * b + 3]
            t[q, b] = None if a[0] == '-' else (int(a[0]), 1 if (a[1] == 'R') == (side == 'R') else -1, ord(a[2]) - 65)
    return t


def solve(machine, side, n):
    tb, sat, var, N = table(machine, side), Solver(name='cadical153'), {}, range(n)

    def v(*k):
        return var.setdefault(k, len(var) + 1)

    out = sorted({t[2] for t in tb.values() if t and t[1] < 0})            # states in which the head can move outwards
    enter = sorted({t[2] for t in tb.values() if t and t[1] > 0} | set(out) | {0})
    add = sat.add_clause
    slots = [(s, b) for s in N for b in (0, 1)]
    for s, b in slots:
        add([v('d', s, b, t) for t in N])
        for t in N:
            for u in range(t):
                add([-v('d', s, b, t), -v('d', s, b, u)])
    add([v('d', 0, 0, 0)])
    for i, (s, b) in enumerate(slots):                                     # classes are numbered in the order in which they first appear
        for t in range(2, n):
            add([-v('d', s, b, t)] + [v('d', *slots[j], t - 1) for j in range(i)])
    for t in range(1, n):
        add([v('d', *slots[j], t) for j in range(2 * t)])
    add([v('D', 0, 0)])
    for r in out:
        for u in N:
            add([-v('T', 0, 0, r, u), v('R', r, u)])
    for q in out:
        for s, b in slots:
            for t in N:
                add([-v('R', q, s), -v('d', s, b, t), v('D', q, t)])
                for r in out:
                    for u in N:
                        add([-v('R', q, s), -v('d', s, b, t), -v('T', q, t, r, u), v('R', r, u)])
    for q in enter:
        for S in N:
            for s, b in slots:
                add([-v('D', q, S), -v('d', s, b, S), v('E', q, S, q, b, s)])
            for p in {q} | set(out):
                for s, b in slots:
                    e = -v('E', q, S, p, b, s)
                    if tb[p, b] is None:
                        add([e])
                        continue
                    w, move, r = tb[p, b]
                    if move < 0:
                        for u in N:
                            add([e, -v('d', s, w, u), v('T', q, S, r, u)])
                    else:
                        add([e, v('D', r, s)])
                        for p2 in out:
                            for u in N:
                                add([e, -v('T', r, s, p2, u), v('E', q, S, p2, w, u)])
    if not sat.solve():
        return None
    true = {x for x in sat.get_model() if x > 0}
    return [[next(t for t in N if v('d', s, b, t) in true) for b in (0, 1)] for s in N]


if __name__ == '__main__':
    machine, side, low, high = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    for n in range(low, high + 1):
        t0 = time.time()
        d = solve(machine, side, n)
        print(machine, side, n, 'states:', 'none' if d is None else f'PROOF {d}', f'({time.time() - t0:.0f} s)', flush=True)
        if d:
            break
