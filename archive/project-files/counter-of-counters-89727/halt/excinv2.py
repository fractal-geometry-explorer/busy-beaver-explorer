"""After each overflow (from random Inv-form tapes: far part an RF overflow shape + random D body), run the excursion and
check when the Lean invariant (near window in R, nonempty D part, far part in RF) holds again on normal frames
(Lean frame e = k+1 for Y = (01)^k blank). usage: excinv.py SEED N MAXP"""
import sys, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from bbtools.symtm import Blank, Halted
D = {(2,1),(2,2),(2,3),(2,5),(3,4),(3,5),(3,7),(4,3)}
T = lambda s: tuple(tuple(map(int, x.split('.'))) for x in s.split())
R = set()
for l in open('leanwin_R_K3.txt'):
    if '|' in l: e, w = l.strip().split('|'); R.add((int(e), T(w)))
RF = set(tuple(reversed(T(l))) for l in open('farcanon_closure.txt') if l.strip())
OVF = [list(reversed(fw)) for fw in RF if fw[-1] == (1, 4)]      # far-first shapes with leftmost 1.4
def inv(gs, Y):
    if not G.is_normal(Y): return False
    e = (len(G.ystr(Y)) - 1) // 2 + 1; w, rest = tuple(gs[:3]), gs[3:]
    i = 0
    while i < len(rest) and rest[i] in D: i += 1
    return (e, w) in R and i > 0 and tuple(rest[i:]) in RF
def why(gs, Y):
    if not G.is_normal(Y): return 'Ynotnormal'
    e = (len(G.ystr(Y)) - 1) // 2 + 1; w, rest = tuple(gs[:3]), gs[3:]
    i = 0
    while i < len(rest) and rest[i] in D: i += 1
    out=[]
    if (e,w) not in R: out.append('near %s %s'%(e,w))
    if i==0: out.append('noD')
    if tuple(rest[i:]) not in RF: out.append('far %s'%(list(reversed(rest[i:]))[:8],))
    return ' | '.join(out)
rnd = random.Random(int(sys.argv[1])); N, MAXP = int(sys.argv[2]), int(sys.argv[3])
DP = [(2, 3), (2, 5), (3, 5), (4, 3)]
stats = collections.Counter(); back = []
for t in range(N):
    far = list(rnd.choice(OVF)); w = rnd.randint(1, 3)
    for i in range(rnd.randint(3, 9)):
        far.append(rnd.choice(DP)); far += [(2, 2)] * w; w = max(1, w * 2 + rnd.randint(-1, 1))
    gs = list(reversed(far)); Y = [Blank()]
    # move to a normal pre-overflow frame: run until the first overflow
    res = 'maxpass'; seen_ov = 0
    try:
        for k in range(MAXP):
            r = G.core(gs)
            if r[0] == 'ok': gs, Y, st = G.end_transition(r[1], Y)
            elif r[0] == 'overflow':
                seen_ov += 1; kov = k
                if seen_ov > 2: res = 'third overflow before Inv'; break
                _, pre, g = r; gs, Y, st = G.overflow(pre, g, Y)
            elif r[0] == 'Eend':
                _, P, rr = r; reading = G.gcells(list(reversed(rr[:2]))) + [0, 1] * P + [1, 1, 1]
                ng, Y, st = G.local(reading, 4, Y, ctxleft=len(rr) > 2); gs = ng + rr[2:]
            else: res = 'stuck'; break
            if seen_ov == 2 and k > kov and inv(gs, Y): res = 'Inv again'; back.append(k - kov); break
    except Halted: res = 'HALT'
    stats[res] += 1
    if res in ('maxpass','third overflow before Inv'):
        try: print(t, res, 'k-kov', k-kov, why(gs,Y), 'Y', G.ystr(Y)[:30] if G.is_normal(Y) else '?')
        except Exception as ex: print(t,res,'err',ex)
print(dict(stats)); print('passes after the double overflow until Inv: max', max(back) if back else None, 'median', sorted(back)[len(back)//2] if back else None)
