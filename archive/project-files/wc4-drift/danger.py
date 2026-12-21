"""Deep exact run (macro4.py twin) of 1RB1LA_0LC0RE_..., recording every dangerous triple seen at a landing point:
neighbours y x z (all S0..S3) with K(y,x) = 1 (x would merge after an S1, making a U), x dying before both neighbours
(Delta(y,x) < 0 < Delta(x,z)).  The machine can halt there only if Delta(x,z) is 2, 6 or 10.
usage: danger.py START_STEPS SECONDS OUT.txt"""
import sys, os, time, pickle
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py')
sys.setrecursionlimit(10000)
import macro4 as M
M.use('twin')
PH = {'S0': 0, 'S1': 1, 'S2': 2, 'S3': 3}
def life(p, a): return 4 * (a + (p >= 2)) + 2 - p
def Kp(l, r): return (PH[l[0]] + r[1] + (PH[r[0]] >= 2)) % 4
def Dp(l, r): return life(PH[r[0]], r[1]) - 4 * life(PH[l[0]], l[1]) + PH[r[0]]
seen = {}; allK = {}
def scan(st, T):
    d = st[1]
    for i in range(1, len(d) - 1):
        y, x, z = d[i - 1], d[i], d[i + 1]
        if y[0] in PH and x[0] in PH and z[0] in PH:
            k = Kp(y, x); dyx = Dp(y, x); dxz = Dp(x, z)
            allK.setdefault((k, dyx), T)
            if k == 1 and dyx < 0 < dxz and (dyx, dxz) not in seen:
                seen[(dyx, dxz)] = (T, len(d) - 1 - i)
st, T = M.start_state(int(float(sys.argv[1]))); done = 0
cyc = M.Cycles(); t0 = time.time(); n = 0
while time.time() - t0 < float(sys.argv[2]):
    st2, s2, k = M.advance(st)
    if s2 is None: print('STOP', T, st2); break
    cyc.add(M.LASTKEY[0], st, s2, k)
    st, T, done = st2, T + s2, done + k
    r = cyc.try_skip(st)
    if r: st, T, done = r[0], T + r[1], done + r[2]
    scan(st, T); n += 1
out = open(sys.argv[3], 'w')
print('end step %.4e sweeps %.4e landings %d; pairs seen %d (K=0..3: %s); dangerous triples %d' % (
    float(T), float(done), n, len(allK), [sum(1 for k, _ in allK if k == q) for q in range(4)], len(seen)), file=out)
for (dyx, dxz), (T0, pos) in sorted(seen.items(), key=lambda kv: kv[0][1]):
    print('Delta(x,z)=%d  Delta(y,x)=%d  first seen at step %.4e, x is %d digits from the bottom' % (dxz, dyx, float(T0), pos), file=out)
out.close()
pickle.dump((st, T, done), open(sys.argv[3] + '.pkl', 'wb'))
