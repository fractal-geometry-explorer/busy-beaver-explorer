"""Excursion END enumeration: for every near suffix of M groups (passing deep alphabet) of the old counter and every
old Y = (01)^k blank (k <= KY), with T random far parts (real left form + random body), run the double overflow and
the excursion to its end; record the K nearest groups and Y at the end, and whether that depends on the far part.
usage: exend.py M KY T K MAXP   (settleR.py: like settle.py but checks entry into the Lean near-end set R, halt/leanwin_R_K3.txt; settle.py: continue AFTER passes past the end; seed = first D-only near state that stays D-only)"""
import sys, random, collections, itertools
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted
from group_pass import fmt
M, KY, T, K, MAXP = map(int, sys.argv[1:6])
REALL = [[(2, 6), (4, 3)], [(2, 5), (2, 3), (4, 3)], [(2, 6), (3, 5), (3, 6)], [(2, 5), (2, 3), (3, 5), (3, 3)]]
ALPHA = [(2, 2), (2, 3), (2, 5), (3, 5), (4, 3)]
FARSET = set()  # far-part groups are allowed beyond the near window only in the far window (checked separately)
RSET = set()
for _l in open('leanwin_R_K3.txt'):
    if '|' in _l:
        _e, _w = _l.strip().split('|'); RSET.add((int(_e), tuple(tuple(map(int, x.split('.'))) for x in _w.split())))
D = {(2,1),(2,2),(2,3),(2,5),(3,4),(3,5),(3,7),(4,3)}; AFTER = 300; SETTLE = collections.Counter()
def normal(Y):
    s = G.ystr(Y); return s == '_' or (s.endswith('_') and s[:-1] == '01' * (len(s[:-1]) // 2))
rnd = random.Random(3); SETTLEP = []; stats = collections.Counter(); seeds = collections.Counter(); dep = []
for suf in itertools.product(ALPHA, repeat=M):
    for ky in range(KY + 1):
        outs = set()
        for t in range(T):
            far = list(rnd.choice(REALL)); w = rnd.randint(1, 3)
            for i in range(rnd.randint(1, 6)):
                far.append(rnd.choice(ALPHA[1:])); far += [(2, 2)] * w; w = max(1, w * 2 + rnd.randint(-1, 1))
            res = None; gs = list(suf) + list(reversed(far)) + [(1, 4)]; Y = [0, 1] * ky + [Blank()]; started = False; res = None
            try:
                for k in range(MAXP):
                    r = G.core(gs)
                    if r[0] == 'ok': gs, Y, st = G.end_transition(r[1], Y)
                    elif r[0] == 'overflow':
                        if k > 1: res = 'nested'; break
                        _, pre, g = r; gs, Y, st = G.overflow(pre, g, Y)
                    elif r[0] == 'Eend':
                        _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
                        ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
                    else: res = 'stuck'; break
                    if not normal(Y): started = True
                    elif started:
                        if res is None: res = '%s|%s' % (fmt(gs[:K]), G.ystr(Y)); kend = k; hist = []
                        ys = G.ystr(Y); hist.append(('%s|%s' % (fmt(gs[:K]), ys), normal(Y) and ((len(ys) - 1) // 2 + 1, tuple(gs[:3])) in RSET))
                        if k - kend >= AFTER: break
                else: res = res or 'maxpass'
                if res and '|' in res:
                    i = len(hist)
                    while i > 0 and hist[i - 1][1]: i -= 1
                    if i < len(hist): SETTLE[hist[i][0]] += 1; SETTLEP.append(i)
                    else: SETTLE['never settled'] += 1
            except Halted: res = 'HALT'
            except Exception as e: res = type(e).__name__
            stats[res if '|' not in res else 'ended'] += 1; outs.add(res)
            if '|' in res: seeds[res] += 1
        if len(outs) > 1: dep.append((fmt(list(suf)), ky, sorted(outs)))
print(dict(stats)); print('far-dependent:', len(dep)); [print('  ', d) for d in dep[:8]]
print('distinct end states', len(seeds))
print('settled near states', len(SETTLE), 'never', SETTLE['never settled'], 'max settle pass after end', max(SETTLEP))
open('settle_seeds.txt', 'w').write('\n'.join(k for k in SETTLE if '|' in k) + '\n')
