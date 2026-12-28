#!/usr/bin/env python3
"""Which numbers of looks would make a trio machine halt when its long block fills (README.md).

At the filling the tape behind the long block is told two things in each width: how many visits the wiped block sends on, and how many
looks are left. The first depends only on the leading digits of the block's number (lean/Lead.lean), which are known for all three machines.
The second is n minus the looks of the wipe, which depends on every digit. Here it is left open: in every width each remainder modulo 54 is
tried on every form of the tape, with random numbers of that remainder. The tape is that of symjoints.py, with the real lengths.

usage: values.py MACHINE [SEED] [WIDTHS] [KNOWN]
  MACHINE  1, 2 or 3
  WIDTHS   how many widths to run, from 6 before the filling (default 14)
  KNOWN    machine 3 only: last digits of the widths 64,543,873,0xx whose real count is used, such as 18,19,20

A form is the list of words and blocks with the lengths up to 200; of each form a few tapes are kept, so this is a search, not a proof.
A short block (5 to 5000 digits) is reported and followed by itself: up to 12 more widths, a second for each."""
import sys, re, copy, random, signal, collections
_a, sys.argv = sys.argv, ['symjoints.py']
from symjoints import G, Big, Block, Tape, Halt, Stuck, Need, two, bE, sched3_runs
sys.argv = _a
from mpmath import mp, mpf, log, floor, exp
mp.prec = 1500
L2, L3 = log(mpf(2)), log(mpf(3))
FORM = {1: (1334399889591203, 31), 2: (150770949527755462791108053396729046683945292533386151093043727222282872687, 149), 3: (40722649898, 0)}
COUNT = {12: 40722620030, 13: 40722950250, 14: 40722875459, 15: 40722864527, 16: 40722624420, 17: 40722686723, 18: 40722777346, 19: 40722849598,
         20: 40722652962, 21: 40722542656, 22: 40722604008, 23: 40722775703, 24: 40722721870, 25: 40722828117, 26: 40722861684, 27: 40722430868, 28: 40722461460}

def carry(a, d): x = a + d; return x // 3 + 4 if x % 3 == 2 else x // 3
def quotient(v, m):
    """v div 3^m from logarithms"""
    e = G['K0'] * L2 + log(mpf(v.a)) - log(mpf(v.c)) - m * L3
    if e < -5: return 0
    x = exp(e); f = floor(x); assert min(x - f, f + 1 - x) > mpf(10) ** -40; return int(f)
class Open:
    """the oracle of symjoints.py: leading digits are real, the number of looks has the remainder `rest` (or is `exact`)"""
    def __init__(s, seed): s.rnd, s.rest, s.exact = random.Random(seed), 0, None
    def top(s, v, m): return quotient(v, m)
    def wipe(s, v, lim):
        if lim is None:
            n = int((G['K0'] * L2 + log(mpf(v.a)) - log(mpf(v.c))) / L3) + 1
            return n - s.rnd.randrange(100000), s.rnd.choice([0, 5]), n + 30
        x = quotient(v, lim - 100) % 3 ** 100; ends = [0, 1, 2, 4, 5]
        for _ in range(100): x, d = divmod(x, 3); ends = [carry(a, d) for a in ends]
        assert len(set(ends)) == 1
        return s.exact or lim - lim % 54 - 54 * s.rnd.randrange(100, 1500) + s.rest, ends[0], lim

def starts(mach, k):
    M, N = FORM[mach][0], two(k); w = lambda n: ['w', '011' * n]; b = lambda m, v=0: ['b', Block(m, [(v, 0, None)] if v else [])]
    for c in range(9):
        for d in {1: range(0, 81, 27), 2: range(0, 9, 4), 3: [0]}[mach]:
            front = {1: [w(2), b(31), w(1), b(4, d), w(1), b(M)], 2: [b(2), w(2), b(149), w(1), b(2, d), w(1), b(M)], 3: [w(6), b(M, 8 * (bE(two(k - 1)) // 81))]}[mach]
            yield Tape(front + [w(1), b(2, c), w(1), b(N // 10)])
def name(t, M):
    out = []
    for kind, x in t.t:
        if kind == 'w': out.append(x); continue
        x.clean(); long = isinstance(x.m, Big) or x.m > 5000
        m = 'L' if long and (isinstance(x.m, Big) or abs(x.m - M) > 99) else x.m if not long else 'M' + (f'{x.m - M:+}' if x.m != M else '')
        out.append(f"[{m}{'*' if long and x.p else ''}{'h' if x.hole is not None else ''}]")
    return ' '.join(out)
def short(t, M):
    i = next(i for i, (k, x) in enumerate(t.t) if k == 'b' and not isinstance(x.m, Big) and abs(x.m - M) < 100)
    return any(k == 'b' and not isinstance(x.m, Big) and 4 < x.m <= 5000 for k, x in t.t[i + 1:])
def stream(mach, k): N = two(k); return sched3_runs(N) if mach == 3 else [('E', N), ('C', 3 * N)]
class Slow(Exception): pass
def late(*_): raise Slow('takes too long')
def width(t, mach, k):
    signal.setitimer(signal.ITIMER_REAL, 1)
    try: t.width(stream(mach, k)); return None
    except (Halt, Stuck, Need, Slow) as e: return {'Halt': 'HALT', 'Stuck': 'not modelled', 'Need': 'not modelled', 'Slow': 'too slow'}[type(e).__name__]
    finally: signal.setitimer(signal.ITIMER_REAL, 0)

def main(mach, seed, widths, known):
    M, x = FORM[mach]; W = int((M + x) * L3 / L2) - 6 if mach != 3 else 64543873012
    G.update(K0=W - 60, LIM=5000); G['oracle'] = o = Open(seed); rnd = o.rnd; tapes = {'': list(starts(mach, W))}; followed = collections.Counter(); total = collections.Counter()
    for k in range(W, W + widths):
        new = collections.defaultdict(list); ends = collections.Counter(); some = []; o.exact = COUNT[k - 64543873000] if mach == 3 and k - 64543873000 in known else None
        for t in [t for l in tapes.values() for t in l]:
            for o.rest in range(54) if not o.exact else [0]:
                u = copy.deepcopy(t); why = width(u, mach, k)
                if why: ends[why] += 1
                elif short(u, M): ends['short block'] += 1; some.append(u)
                else: ends['goes on'] += 1; new[name(u, M)].append(u)
        o.exact = None; total += ends
        for u in rnd.sample(some, min(6, len(some))):
            for j in range(k + 1, k + 13):
                o.rest = rnd.randrange(54); why = width(u, mach, j)
                if why or not short(u, M): break
            followed[why or ('no short block any more' if not short(u, M) else 'no halt in 12 widths')] += 1
        tapes = {n: rnd.sample(l, min(4, len(l))) for n, l in new.items()}
        print(k if mach == 3 else f'width {k - W - 6:+} from the filling', dict(ends), len(tapes), 'forms', flush=True)
    print('all:', dict(total), '; short blocks followed:', dict(followed))
if __name__ == '__main__':
    if len(sys.argv) < 2: sys.exit(__doc__)
    signal.signal(signal.SIGALRM, late); a = sys.argv[1:] + [None] * 3
    main(int(a[0]), int(a[1] or 1), int(a[2] or 14), {int(x) for x in a[3].split(',')} if a[3] else set())
