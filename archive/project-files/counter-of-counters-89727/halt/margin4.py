import sys
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank
BADP = []; DEPTH = []; BADN = []
gs = []; Y = [Blank()]; inexc = False; start = None
def normal(Y):
    s = G.ystr(Y); return s == '_' or (s.endswith('_') and s[:-1] == '01' * (len(s[:-1]) // 2))
for k in range(int(sys.argv[1])):
    r = G.core(gs)
    if r[0] == 'ok': gs, Y, st = G.end_transition(r[1], Y)
    elif r[0] == 'overflow':
        _, pre, g = r
        print('pass', k, 'OVERFLOW', 'during excursion' if not normal(Y) else 'at normal frame', 'Y', G.ystr(Y)[:20], 'len', len(G.ystr(Y)), flush=True)
        gs, Y, st = G.overflow(pre, g, Y)
    elif r[0] == 'Eend':
        _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
        ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
    n = normal(Y)
    if not n:
        ys = G.ystr(Y)
        i = 0
        while i < len(gs) and G.isPass(gs[i]): i += 1
        lead = gs[-1] if gs else None
        if ys.startswith('0001'): BADP.append((k, ys[:12], len(gs), i, lead))
        nonpass = sum(1 for g in gs[:-1] if not G.isPass(g)); DEPTH.append((k, i, len(gs), lead, nonpass))
        if ys.startswith('0001'): BADN.append((k, nonpass, len(gs), lead))
    if not n and not inexc: inexc = True; start = k
    if n and inexc: inexc = False; print('   excursion passes', start, '->', k, '(%d passes)' % (k - start), flush=True)
print('bad points (pass, Y prefix, #groups, carry depth, leftmost):', len(BADP))
for b in BADP[:40]: print('  ', b)
import collections
ex = [d for d in DEPTH if d[3] == (1, 4)]
print('excursion passes with leftmost 1.4:', len(ex))
print('closest approach (groups left unpassed = #groups-1-depth):', sorted(ex, key=lambda d: d[2] - 1 - d[1])[:10])
dd = collections.Counter(d[1] for d in DEPTH); print('carry depth histogram', sorted(dd.items()))
print('min non-pass groups (excl. leftmost) over excursion passes with leftmost 1.4:', min((d[4], d[0]) for d in DEPTH if d[3] == (1, 4)))
print('at bad points, min non-pass with leftmost 1.4:', min(((b[1], b[0]) for b in BADN if b[3] == (1, 4)), default=None))
print('min non-pass by excursion pass bucket:')
import itertools
for kk, grp in itertools.groupby([d for d in DEPTH if d[3] == (1, 4)], key=lambda d: d[0] // 500): grp = list(grp); print('  ', kk * 500, min(d[4] for d in grp), 'groups', grp[-1][2])
