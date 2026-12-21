"""Exact-ish excursion-start enumeration: for each real overflow left form and EVERY body prefix of length M over the
passing real alphabet, run the double overflow + the first STOP passes with T random tails; record the far-K
window after the last pass whose non-core step came within K groups of the far end. Reports whether the window is
the same for all tails (tail independence) and writes the union of windows. usage: exenum.py M T STOP K"""
import sys, random, collections, itertools
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted, TouchContext
from group_pass import fmt
M, T, STOP, K = map(int, sys.argv[1:5]); NEST = 'NEST' in sys.argv; NESTED = []
REALL = [[(2, 6), (4, 3)], [(2, 5), (2, 3), (4, 3)], [(2, 6), (3, 5), (3, 6)], [(2, 5), (2, 3), (3, 5), (3, 3)]]
ALPHA = [(2, 2), (2, 3), (2, 5), (3, 5), (4, 3)] if 'DEEP' in sys.argv else [(2, 2), (2, 3), (2, 5), (2, 6), (3, 3), (3, 5), (3, 6), (4, 3)]
def et(gs, Y):
    w = 2
    while True:
        win = gs[:w]; full = w >= len(gs)
        reading = G.gcells(list(reversed(win))) + [0, 1, 0]
        try:
            ng, Y2, st = G.local(reading, 2, Y, ctxleft=not full); return ng + gs[len(win):], Y2, min(w, len(gs))
        except TouchContext as e:
            if str(e) == 'L' and not full: w *= 2; continue
            raise
def run(far, Y):
    gs = list(reversed(far)) + [(1, 4)]; win = None; last = None
    for k in range(STOP):
        r = G.core(gs)
        if r[0] == 'ok':
            gs1 = r[1]; gs, Y, reach = et(gs1, Y); touched = reach + K > len(gs1)
        elif r[0] == 'overflow':
            if k > 1:
                if NEST: NESTED.append((fmt(list(reversed(gs))[:4]), k)); 
                else: return ('overflow-again', k, fmt(list(reversed(gs))[:K]))
            _, pre, g = r; gs, Y, st = G.overflow(pre, g, Y); touched = True
        elif r[0] == 'Eend':
            _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
            ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]; touched = 2 + K > len(rr)
        else: return ('stuck', k, None)
        if touched: win = fmt(list(reversed(gs))[:K]); last = k
    return ('ok', last, win)
rnd = random.Random(1)
stats = collections.Counter(); seeds = collections.Counter(); dep = []; lastmax = 0
for form in REALL:
    for pre in itertools.product(ALPHA, repeat=M):
        outs = set()
        for t in range(T):
            tail = []; w = rnd.randint(1, 4)
            while len(tail) < 3 * STOP:
                tail.append(rnd.choice(ALPHA[1:])); tail += [(2, 2)] * w; w = min(64, w * 2 + rnd.randint(-1, 1))
            Y = rnd.choice([[Blank()], [0, 1, 0, 1, Blank()]])
            try: res = run(list(form) + list(pre) + tail, Y)
            except Halted: res = ('HALT', None, None)
            except Exception as e: res = (type(e).__name__, None, None)
            stats[res[0]] += 1
            if res[0] == 'ok': lastmax = max(lastmax, res[1]); outs.add(res[2]); seeds[res[2]] += 1
            else: outs.add(res[0])
        if len(outs) > 1: dep.append((fmt(form), fmt(list(pre)), sorted(outs)))
print('runs', dict(stats), 'max last far-touch pass', lastmax)
print('tail-dependent prefixes:', len(dep)); [print('  ', d) for d in dep[:8]]
print('distinct windows', len(seeds))
open('exenum_M%d_nested.txt' % M, 'w').write('\n'.join('%s|%s' % (a, b) for a, b, c in dep if any('overflow' in x for x in c)) + '\n')
open('exenum_M%d_seeds.txt' % M, 'w').write('\n'.join(seeds) + '\n')
print('nested overflows (far-4 at the overflow, pass):', collections.Counter(x[0] for x in NESTED))
