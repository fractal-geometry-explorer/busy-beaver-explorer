#!/usr/bin/env python3
"""Counterexamples to "a round never fails when every gap of the packet stack is >= 7" (plain simulation, no shortcuts).

Every round of the real run starts from the same restart tape RS(W) = L0 C> 0 0^12 1^6 0^6 1^9 0 1^7 W.
The machine reaches RS(W) from state A on a blank cell followed by 56 blank cells and then W (that is how it starts
from blank tape, 2028 steps; Coq: busycoq/RoundEnd.v, lemma `ritual`). So it is enough to run the machine from
state A on the tape 0^56 W. With W = 0^g1 1^6 0^g2 1^6 0^6 1^9 0 1^7 (one packet, all gaps >= 7) it halts for
(g1, g2) = (21262, 353) and (21260, 361) in the first round, and for (21260, 353) in the second round.
usage: anygaps_cex.py [g1 g2 [maxsteps]]
"""
import sys
TM = '1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA'
T = {}
for q, row in enumerate(TM.split('_')):
    for b in range(2):
        x = row[3*b:3*b+3]
        T[(q, b)] = None if x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)
def run(W, maxsteps):
    tape = bytearray(len(W) + 2 * 10**6)
    off = 10**6
    for i, c in enumerate(W):
        tape[off + 56 + i] = c
    p, s = off, 0
    for n in range(maxsteps):
        t = T[(s, tape[p])]
        if t is None:
            return n
        tape[p], d, s = t[0], t[1], t[2]
        p += d
    return None
cases = [(21262, 353), (21260, 361), (21260, 353)] if len(sys.argv) < 3 else [(int(sys.argv[1]), int(sys.argv[2]))]
maxsteps = int(float(sys.argv[3])) if len(sys.argv) > 3 else 10**7
for g1, g2 in cases:
    W = [0]*g1 + [1]*6 + [0]*g2 + [1]*6 + [0]*6 + [1]*9 + [0] + [1]*7
    h = run(W, maxsteps)
    print(f'gaps {g1} {g2}:', f'halts after {h} steps ({h - 2028} after the restart)' if h is not None else f'no halt in {maxsteps} steps')
