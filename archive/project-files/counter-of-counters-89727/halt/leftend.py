"""Random overflow tapes (leftmost 1.4, all other groups pass the carry, as at a real overflow): run the double
overflow and the following excursion in the macro; record halts and the closest approach to an overflow at bad
points (remaining Y starts 0001). usage: leftscan.py SEED N MAXPASS"""
import sys, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted
from group_pass import fmt
rnd = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); MAXP = int(sys.argv[3])
LEFT = [(2, 5), (2, 6), (2, 3), (3, 5), (3, 3), (3, 6), (4, 3)]
FIRST = [(2, 5), (2, 6)] if "REAL" in sys.argv else None
REALL = [[(2, 6), (4, 3)], [(2, 5), (2, 3), (4, 3)], [(2, 6), (3, 5), (3, 6)], [(2, 5), (2, 3), (3, 5), (3, 3)]] if 'EXACT' in sys.argv else None
BODY = [(2, 5), (4, 3), (2, 3), (3, 5)]
def normal(Y):
    s = G.ystr(Y); return s == '_' or (s.endswith('_') and s[:-1] == '01' * (len(s[:-1]) // 2))
STAB=[]; SEQ={}; LENS=[]; REB = collections.Counter(); stats = collections.Counter(); worst = []
for t in range(N):
    far = list(rnd.choice(REALL)) if REALL else ([rnd.choice(FIRST)] if FIRST else []) + [rnd.choice(LEFT) for _ in range(rnd.randint(0 if FIRST else 1, 3))]
    w = 1
    for i in range(rnd.randint(0, 8)):
        far.append(rnd.choice(BODY)); far += [(2, 2)] * w; w = w * 2 + rnd.randint(-1, 1)
    gs = list(reversed(far)) + [(1, 4)]
    Y = [Blank()] if rnd.random() < .5 else [0, 1, 0, 1, Blank()]
    best = None; status = 'maxpass'; started = False; lastf=None; lastch=0; k0=None
    try:
        for k in range(MAXP):
            r = G.core(gs)
            if r[0] == 'ok': gs, Y, st = G.end_transition(r[1], Y)
            elif r[0] == 'overflow': _, pre, g = r; gs, Y, st = G.overflow(pre, g, Y)
            elif r[0] == 'Eend':
                _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
                ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
            else: status = 'stuck'; break
            if not normal(Y):
                if not started: k0=k
                started = True
                f4=fmt(list(reversed(gs))[:3])
                if f4!=lastf: lastf=f4; lastch=k; SEQ.setdefault(t,[]).append((k-k0,f4))
                elif False: pass
            elif started: status = 'excursion-end'; REB[fmt(list(reversed(gs))[:6])] += 1; LENS.append(len(gs)); STAB.append((lastch-k0, k-k0, len(far))); break
            if G.ystr(Y).startswith('0001') and gs and gs[-1] == (1, 4):
                npass = sum(1 for g in gs[:-1] if not G.isPass(g))
                if best is None or npass < best[0]: best = (npass, k)
    except Halted: status = 'HALT'
    except Exception as e: status = type(e).__name__
    stats[status] += 1
    worst.append((best[0] if best else 99, status, fmt(far)[:90]))
print(dict(stats))
byfirst = collections.Counter((w[2].split()[0], w[1] == "HALT") for w in worst); print(sorted(byfirst.items()))
for w in sorted(worst)[:15]: print(w)
print('rebuilt far-4 at excursion end:', dict(REB))

print('far-3 last change (pass after start), excursion length, old groups:'); print(sorted(STAB)[-10:]); print('max last-change', max(a for a,b,c in STAB))
import collections as C
tr=C.Counter()
for t,sq in SEQ.items():
    for (k1,a),(k2,b) in zip(sq,sq[1:]): tr[(a,b, 'late' if k2>8 else 'early')]+=1
for x,n in sorted(tr.items(), key=lambda z:-z[1])[:40]: print(n,x)
print('counter length at excursion end: min', min(LENS), 'median', sorted(LENS)[len(LENS)//2])
open('farwin_seed_exend.txt','w').write('\n'.join(REB)+'\n')
