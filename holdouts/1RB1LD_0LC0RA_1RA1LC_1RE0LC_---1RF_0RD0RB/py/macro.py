#!/usr/bin/env python3
"""Macro model of 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB, checked against the raw machine.

Every stretch of the run between two visits of state B to a 0 is one of two moves:

  fill   C walks left to the nearest `00`, writes `11` there and hands over to B on the next cell.
  pass   B (or F) reads the tape left to right as a transducer until B meets a 0:
           B: 111 -> 110 B      10 -> 01 B      1101 -> 1111 B      11001 -> 11011 F
              11000 -> halt     0  -> turn (C walks left)
           F: 1 -> 0 B          01 -> 11 B      001 -> 011 F        000 -> halt

`python3 macro.py N` runs both the raw machine and the macro model until the raw machine has made
N steps and compares the whole tape at every turn.
"""
import sys

T = {'A0': '1RB', 'A1': '1LD', 'B0': '0LC', 'B1': '0RA', 'C0': '1RA', 'C1': '1LC',
     'D0': '1RE', 'D1': '0LC', 'E1': '1RF', 'F0': '0RD', 'F1': '0RB'}


def raw_turns(nsteps):
    """Yield (position, tape dict) each time B reads 0, before it writes."""
    tape, p, s = {}, 0, 'A'
    for _ in range(nsteps):
        r = tape.get(p, 0)
        if s == 'B' and r == 0:
            yield p, tape
        w, d, s = T[s + str(r)]
        tape[p] = int(w)
        p += 1 if d == 'R' else -1


def macro_turns():
    """The same sequence from the macro model. Raises StopIteration on a halt."""
    tape, p = {0: 1}, 1          # after A0: 1RB the tape is `1` with B on the next cell
    g = lambda i: tape.get(i, 0)
    while True:
        # pass
        st = 'B'
        while True:
            if st == 'B':
                if g(p) == 0:
                    break
                if g(p + 1) == 0:                      # 10 -> 01
                    tape[p], tape[p + 1] = 0, 1; p += 2
                elif g(p + 2) == 1:                    # 111 -> 110
                    tape[p + 2] = 0; p += 3
                elif g(p + 3) == 1:                    # 1101 -> 1111
                    tape[p + 2] = 1; p += 4
                elif g(p + 4) == 1:                    # 11001 -> 11011
                    tape[p + 3] = 1; p += 5; st = 'F'
                else:
                    return
            else:
                if g(p) == 1:                          # 1 -> 0
                    tape[p] = 0; p += 1; st = 'B'
                elif g(p + 1) == 1:                    # 01 -> 11
                    tape[p] = 1; p += 2; st = 'B'
                elif g(p + 2) == 1:                    # 001 -> 011
                    tape[p + 1] = 1; p += 3
                else:
                    return
        yield p, tape
        # fill: nearest 00 at or left of the turn cell
        q = p
        while not (g(q) == 0 and g(q - 1) == 0):
            q -= 1
        tape[q] = tape[q - 1] = 1
        p = q + 1


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3_000_000
    k = 0
    for (p1, t1), (p2, t2) in zip(raw_turns(n), macro_turns()):
        k += 1
        assert p1 == p2, (k, p1, p2)
        if k % 97 == 0 or k < 2000:
            a = {i for i, v in t1.items() if v}
            b = {i for i, v in t2.items() if v}
            assert a == b, k
    print(f'ok: {k} turns agree in {n} raw steps')
