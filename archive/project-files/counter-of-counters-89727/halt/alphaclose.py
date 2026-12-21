"""Body alphabet closure under one full pass (core + end_transition / Eend) with NORMAL Y ((01)^k blank).
Enumerate all near words of length <= L over the current alphabet B (+ a far context group), run one pass, and add
every group that appears. usage: alphaclose.py L"""
import sys, itertools
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted
L = int(sys.argv[1])
B = {(2,1),(2,2),(2,3),(2,4),(2,5),(3,3),(3,4),(3,5),(3,6),(3,7),(4,3)}
FARCTX = (2, 2)
YS = [[Blank()], [0,1,Blank()], [0,1,0,1,Blank()], [0,1]*5+[Blank()]]
def onepass(gs, Y):
    r = G.core(gs)
    if r[0] == 'ok': return G.end_transition(r[1], Y)[0]
    if r[0] == 'Eend':
        _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
        return G.local(reading, 4, Y, ctxleft=len(rr) > 2)[0] + rr[2:]
    return None
rnd = 0
while True:
    new = set(); errs = {}
    for n in range(1, L + 1):
        for w in itertools.product(sorted(B), repeat=n):
            for Y in YS:
                gs = list(w) + [FARCTX]*3
                try: out = onepass(gs, Y)
                except Halted: errs[w] = 'HALT'; continue
                except Exception as e: errs[w] = type(e).__name__; continue
                if out is None: continue
                for g in out[:n + 6]:
                    if g not in B: new.add(g); errs.setdefault(('new', g), w)
    rnd += 1
    print('round', rnd, '|B|', len(B), 'new', sorted(new), 'errors', len([k for k in errs if k[0] != 'new']))
    for g in sorted(new): print('   ', g, 'from near-first', errs[('new', g)])
    if not new: break
    B |= new
    if rnd > 4: break
print('final', sorted(B))
print('error samples', [(k, v) for k, v in errs.items() if k[0] != 'new'][:8])
