"""Past the break of 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---: the moment when the first block of the wrong length is used up.

    past_break.py chain FILE               FILE from c/left_events.c (see first_blocks.py): the chain of first blocks to the even width (about
                                           6 minutes), one first block further, and the remainders of all old blocks there
    past_break.py forms FILE WALL [SECS]   FILE from c/forms.cpp: the exact macro through that moment, on every form; WALL: merged walls behind the
                                           first block (width + 1); follows the irregular blocks further for SECS seconds

At a left-end visit the tape here is a tape of 1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF, which has the same table with the states renamed (F here is
D there): 1 (010)^n (10)^2e 1 (010)^b ... is, cell for cell, 10 (100)^(n-1) (1010)^(e+1) (100)^(b-1) ...  So the macro and the list model of that folder
apply; its lifetimes are y = 8u.  Its macro starts one step earlier, in A on the 1 that becomes the last 0 but one, so the last 10 is written 110."""
import os, sys, time
from fractions import Fraction
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF/py/odometer'))
from cycle_odds import exact, irregular, run_on  # noqa: E402
from visits import Visits, from_macro, macro  # noqa: E402

FIRST = 14                                          # words of the first block at the start: three visits before it is down to 2


def chain(fn):
    from first_blocks import main, phase
    sys.argv = ['first_blocks.py', fn]; blocks, e = main(); u = blocks[0][1]
    # while the digit is used up the next block waits and the others have been multiplied by 4; then it has 12u - 6e - 2 words
    n = 12 * u - 6 * e - 2; visits = (n - FIRST) // 4; assert n % 4 == FIRST % 4
    left = phase(visits, phase(2 * e + 1, [(a, 4 * v) for a, v in blocks[1:]])); rest = {v % 4 ** 40 for _, v in left}
    print('the next first block has', n % 4, 'mod 4 words; when', FIRST, 'are left:', len(left), 'old blocks, width behind the first block', left[0][0] - blocks[0][0] - 1)
    print('u mod 4^40 takes', len(rest), 'values; u mod 4^12 =', min(rest) % 4 ** 12)


def tape(rows, last, n1):
    """the macro's tokens just after a birth: every digit is 0, but the last is a 1 of width 0 with one copy behind it"""
    assert last == 1; t = ['10', n1]
    for i, (r, y, _) in enumerate(rows): t += ['1010' * r, int(12 * 4 ** i * y / 8)]
    t[-1] += 1
    return t + ['0110']


def through(rows, last, n1):
    """the exact macro until the list model has held for 16 visits: (result, visits, state)"""
    for N in range(80, 401, 40):
        z, tapes = macro(tape(rows, last, n1), N, 60)
        if z != 'ok': return z, len(tapes), None
        states = [from_macro(t) for t in tapes[-17:]]; held = True
        for a, b in zip(states, states[1:]):
            q = Visits(*a)
            try: q.visit(); held &= q.state() == b
            except Exception: held = False
        if held: return z, N, states[-1]
    raise Exception('not settled')


def one(job):
    line, wall, secs = job; count, body = line.split(' | '); blocks = [tuple(map(int, x.split(','))) for x in body.split()]
    walls = [wall] + [w + 1 for w, _, _ in blocks]; rows = [[walls[i], Fraction(8 * u), 0] for i, (_, u, _) in enumerate(blocks)]; n1 = FIRST - 1
    z, L, n1, rows, phi, N = exact(1, n1, rows, walls[-1], len(rows) - 14, lambda r, last: through(r, last, n1), 1)
    if z != 'ok': return count, z + ' at the moment itself', []
    events = [[rows[i][2] for i in irregular(rows)]]
    return count, run_on(L, n1, rows, phi, secs, events), events


if __name__ == '__main__':
    if sys.argv[1] == 'chain': chain(sys.argv[2])
    else:
        secs = float(sys.argv[4]) if len(sys.argv) > 4 else 0
        with Pool(4) as pool:
            for r in pool.imap(one, [(l, int(sys.argv[3]), secs) for l in open(sys.argv[2])]): print(*r[:2], *r[2][:12], flush=True)
