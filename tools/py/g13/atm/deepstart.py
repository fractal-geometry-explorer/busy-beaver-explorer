"""The four `deep_start` theorems of lean/RoundDeep.lean of 1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB: the first quarter
of a round from [b, c] with b odd and c = 5 or 6 mod 16, up to the first opening on a stack of two runs.  Prints the
Lean text (roundproof.branch with a stop condition).

usage: deepstart.py > theorems.lean"""
import atm
from roundproof import SymFail, branch

P = list(atm.MACHINES.values())[1]


def start(beta, gamma):
    for kb in range(4):
        for kc in range(4):
            # b = 1 mod 4 from 5 on: the run at the left end must stay positive
            b = (4, 0, beta + 4 * kb + (4 if beta == 1 else 0)); c = (0, 16, gamma + 16 * kc)
            doc = ('The first quarter of a round from `[b, c]` with b = %d mod 4 (from %d) and c = %d mod 16 (from %d).'
                   % (beta, b[2], gamma, c[2]))
            try:
                return branch(P, 'deep_start%d_c%d' % (beta, gamma), b, c, doc,
                              until=lambda r: (not r.frame) and len(r.S) == 2)[0]
            except SymFail:
                continue


print('\n'.join(start(beta, gamma) for beta in (1, 3) for gamma in (5, 6)), end='')
