"""The `deep_start` theorems of lean/RoundDeep.lean of the hole-wandering pair: the first quarter of a round from
[b, c] with b odd, up to the first opening on a run of the stack.  Prints the Lean text (roundproof.branch with a
stop condition).

machine 0 (1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA): c = 0 mod 4 (from 8) and c = 13 mod 16
machine 1 (1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB): c = 5 and 6 mod 16 (from 21, 22)

usage: deepstart.py <0|1> > theorems.lean"""
import sys

import atm
from roundproof import SymFail, branch

mi = int(sys.argv[1])
P = list(atm.MACHINES.values())[mi]
# (modulus of c, residue, stack depth at the stop, least first block 1 mod 4)
CLASSES = [[(4, 0, 1, 1), (16, 13, 1, 1)], [(16, 5, 2, 5), (16, 6, 2, 5)]][mi]


def start(beta, mc, gamma, depth, b1):
    for kb in range(4):
        for kc in range(4):
            b = (4, 0, (b1 if beta == 1 else 3) + 4 * kb); c = (0, mc, gamma + mc * kc)
            if c[2] < 3:
                continue
            doc = ('The first quarter of a round from `[b, c]` with b = %d mod 4 (from %d) and c = %d mod %d (from %d).'
                   % (beta, b[2], gamma, mc, c[2]))
            try:
                return branch(P, 'deep_start%d_c%d' % (beta, gamma), b, c, doc,
                              until=lambda r: (not r.frame) and len(r.S) == depth)[0]
            except SymFail:
                continue


print('\n'.join(start(beta, *cl) for beta in (1, 3) for cl in CLASSES), end='')
