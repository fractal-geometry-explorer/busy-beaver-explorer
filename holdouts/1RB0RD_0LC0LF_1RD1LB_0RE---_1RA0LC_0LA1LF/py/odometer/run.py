"""The exact odometer macro of 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF.

This machine has the same table as 1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF (174393) up to renaming the states:
our A, B, C, D, E, F are its D, E, A, B, C, F.  Its run from blank tape is the run of that table started in that
machine's state D.  So the macro of the sister folder (`py/odometer/l1.py`: one exact trip; `macro.py`: many trips of
the wall odometer in closed form) applies unchanged; this file only translates the state names and gives our start.
The macro is checked against our own direct simulator `c/rtrips.c` (our table, our state names) by validate.py.
"""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
SISTER = os.path.join(HERE, '..', '..', '..', '1RB1LE_0RC---_1RD0LA_1RE0RB_0LA0LF_0LD1LF', 'py', 'odometer')
sys.path.insert(0, SISTER)
from l1 import trip, fold  # noqa: E402
from macro import jump  # noqa: E402

OURS_TO_SISTER = {'A': 3, 'B': 4, 'C': 0, 'D': 1, 'E': 2, 'F': 5}
SISTER_TO_OURS = {v: k for k, v in OURS_TO_SISTER.items()}


def parse_line(line):
    """an R line of c/rtrips.c -> (step, sister state index, toks) folded"""
    p = line.split()
    st = OURS_TO_SISTER[p[2]]; t = p[5:]
    toks = [(('' if x == '-' else x) if i % 2 == 0 else int(x)) for i, x in enumerate(t)]
    toks = fold(toks); toks[0] = toks[0].lstrip('0')
    return int(p[1]), st, toks


# the first R-instant from blank tape in state A with the right end 110 (c/rtrips.c): step 427,
# tape 00 a^3 1010 a^5 110 (a = 100), head on the last 1 of 110 in state A
START = (427, OURS_TO_SISTER['A'], fold(['', 3, '1010', 5, '110']))


def run(s, toks, steps, maxsteps, maxtime=1e18, log=None):
    """Run until steps >= maxsteps or maxtime seconds (states as sister indices).  log(steps, state, toks, trips)
    after every trip that visits the left end.  Returns (state, toks, steps, trips, n_trip, n_jump) or
    ('HALT', steps, toks)."""
    trips = 0; t0 = time.time(); n1 = 0; n2 = 0
    while steps < maxsteps and time.time() - t0 < maxtime:
        m, new, st = jump(s, toks)
        if m:
            toks = new; steps += st; trips += m; n2 += 1
            continue
        r = trip(s, toks)
        if r[0] == 'HALT':
            return ('HALT', steps + r[1], toks)
        s, toks, st, lv = r; steps += st; trips += 1; n1 += 1
        if lv and log:
            log(steps, s, toks, trips)
    return s, toks, steps, trips, n1, n2
