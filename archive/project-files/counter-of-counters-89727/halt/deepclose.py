"""Deep-body alphabet D: (1) closure under the pass core acting inside the body (Rs of passing groups, C-turns,
E-turn at 2.1 merged into the passed group before it); (2) near-end step with normal Y on near words over D."""
import sys, itertools
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted
D = {(2,1),(2,2),(2,3),(2,5),(3,4),(3,5),(3,7),(4,3)}
F = lambda s: ' '.join('%d.%d' % g for g in s)
out = {}
for g in D:
    if G.isPass(g): out['Rs %d.%d' % g] = G.Rs(g)
    p, q = g
    if p >= 2 and q >= 4 and q % 3 == 1: out['C %d.%d' % g] = [(2, 1)] * ((q - 4) // 3) + [(p + 1, 3)]
    if p >= 2 and q == 1:
        for h in D:
            if G.isPass(h): out['E %d.%d after %d.%d' % (g + h)] = G.MRs(h, p + 1)
bad = {k: v for k, v in out.items() if not set(v) <= D}
print('(1) core rules on D:', len(out), 'outputs outside D:', {k: F(v) for k, v in bad.items()})
YS = [[Blank()], [0,1,Blank()], [0,1,0,1,Blank()], [0,1]*3+[Blank()], [0,1]*5+[Blank()]]
def onepass(gs, Y):
    r = G.core(gs)
    if r[0] == 'ok': return G.end_transition(r[1], Y)
    if r[0] == 'Eend':
        _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
        ng, Y2, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); return ng + rr[2:], Y2, st
    return None
new = {}
for n in range(1, 4):
    for w in itertools.product(sorted(D), repeat=n):
        for Y in YS:
            gs = list(w) + [(2, 5), (2, 2), (2, 2)]
            try: res = onepass(gs, Y)
            except Exception as e: new.setdefault(type(e).__name__, (F(w), G.ystr(Y))); continue
            if res is None: continue
            for x in res[0][:n + 4]:
                if x not in D: new.setdefault('%d.%d' % x, (F(w), G.ystr(Y), F(res[0][:n+3]), G.ystr(res[1])))
print('(2) near-end step, normal Y, near words over D (<=3): groups outside D:')
for k, v in new.items(): print('   ', k, v)
