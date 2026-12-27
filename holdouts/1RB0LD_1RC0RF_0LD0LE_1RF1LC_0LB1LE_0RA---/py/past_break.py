"""Past the break of 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---: the moment when the first block of the wrong length is used up.

    past_break.py chain FILE               FILE from c/left_events.c (see first_blocks.py): the chain of first blocks to the even width (about
                                           6 minutes), one first block further, and the remainders of all old blocks there
    past_break.py forms FILE WALL [SECS]   FILE from c/forms.cpp: the exact macro through that moment, on every form; WALL: merged walls behind the
                                           first block (width + 1); follows the irregular blocks further for SECS seconds

At a left-end visit where every digit is 0 the tape 1 (010)^n (10)^2e 1 (010)^b ... is, cell for cell, 10 (100)^(n-1) (1010)^(e+1) (100)^(b-1) ...: a tape of
1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF, which has the same table with the states renamed (F here is D there).  So the macro and the list model of
that folder apply; its lifetimes are y = 8u."""
import os, sys, time
from fractions import Fraction
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../1RB0RD_0LC0LF_1RD1LB_0RE---_1RA0LC_0LA1LF/py/odometer'))
from cycle_odds import LS, Broken, follow, irregular, rows_of, settle

FIRST = 14                                          # words of the first block at the start: three visits before it is down to 2


def chain(fn):
    from first_blocks import main, phase
    sys.argv = ['first_blocks.py', fn]; blocks, e = main(); u = blocks[0][1]
    # while the digit is used up the next block waits and the others have been multiplied by 4; then it has 12u - 6e - 2 words
    n = 12 * u - 6 * e - 2; visits = (n - FIRST) // 4; assert n % 4 == FIRST % 4
    left = phase(visits, phase(2 * e + 1, [(a, 4 * v) for a, v in blocks[1:]])); rest = {v % 4 ** 40 for _, v in left}
    print('the next first block has', n % 4, 'mod 4 words; when', FIRST, 'are left:', len(left), 'old blocks, width behind the first block', left[0][0] - blocks[0][0] - 1)
    print('u mod 4^40 takes', len(rest), 'values; u mod 4^12 =', min(rest) % 4 ** 12)


def one(job):
    line, wall, secs = job; count, body = line.split(' | '); blocks = [tuple(map(int, x.split(','))) for x in body.split()]
    walls = [wall] + [w + 1 for w, _, _ in blocks]; rows = [[walls[i], Fraction(8 * u), 0] for i, (_, u, _) in enumerate(blocks)]; start = time.time()
    K = max([0] + [i for i, r in enumerate(rows[:-24]) if r[1] >= 32000]); part = [list(r) for r in rows[K:]]; part[0][0] = wall
    z, N, s = settle(1, FIRST - 1, 0, part, walls[-1], -1, Fraction(0), 160)
    if z != 'ok': return count, z + ' at the moment itself', []
    _, _, (L, n1, front) = follow([0, 1, FIRST - 1], rows[:K + 1], walls[K + 1], N + 1); assert LS[L] == s[0]
    front.pop(); rows = front + rows_of(s); phi = s[6]; events = [[x[2] for x in rows if x[2]]]
    while irregular(rows):
        if time.time() - start > secs: return count, 'no halt so far', events
        rows = rows[:irregular(rows)[-1] + 30]; passed = []; what, vis, _ = follow([0, L, n1], rows, 2, passed=passed)
        events += ['front %d' % o for o, _ in passed]
        if what == 'gone': break
        vis -= min(vis, 9); _, _, (L, n1, rows) = follow([0, L, n1], rows, 2, vis, []); rows.pop(); phi ^= vis % 2
        P = min(irregular(rows), key=lambda i: rows[i][1]); lo = 0 if P <= 14 else P - 10
        try: z, N, s = settle(L, n1, phi, rows[lo:], 1, 0 if phi else -1, Fraction(8), 60)
        except Broken: lo = 0; z, N, s = settle(L, n1, phi, rows, 1, 0 if phi else -1, Fraction(8), 60)
        if z != 'ok': return count, z, events
        if lo: _, _, (L, n1, front) = follow([0, L, n1], rows[:lo], rows[lo][0], N, []); front.pop(); rows = front + rows_of(s)
        else: L, n1, rows = LS.index(s[0]), s[1], rows_of(s)
        phi = s[6]; events.append([x[2] for x in rows if x[2]])
    return count, 'no halt, no irregular block left', events


if __name__ == '__main__':
    if sys.argv[1] == 'chain': chain(sys.argv[2])
    else:
        secs = float(sys.argv[4]) if len(sys.argv) > 4 else 0
        with Pool(4) as pool:
            for r in pool.imap(one, [(l, int(sys.argv[3]), secs) for l in open(sys.argv[2])]): print(*r[:2], 'remainders of the irregular blocks:', *r[2][:9], flush=True)
