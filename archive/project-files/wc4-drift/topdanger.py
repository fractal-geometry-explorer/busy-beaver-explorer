"""Top-part forecast (forecast.py, reduced model) of 1RB1LA_0LC0RE_..., scanning the top P digits at every overflow
snapshot for dangerous triples (K(y,x)=1, Delta(y,x) < 0 < Delta(x,z)).  usage: topdanger.py P CYCLES SECONDS OUT"""
import sys, os, time
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA/py')
sys.setrecursionlimit(10000)
import forecast as F
PH = {'S0': 0, 'S1': 1, 'S2': 2, 'S3': 3}
def life(p, a): return 4 * (a + (p >= 2)) + 2 - p
def Kp(l, r): return (PH[l[0]] + r[1] + (PH[r[0]] >= 2)) % 4
def Dp(l, r): return life(PH[r[0]], r[1]) - 4 * life(PH[l[0]], l[1]) + PH[r[0]]
P = int(sys.argv[1]); seen = {}; allk = {}; N = [0]
orig = F.next_overflow
def scan(st):
    if isinstance(st, tuple) and len(st) == 4 and isinstance(st[1], list):
        d = st[1][:P]; N[0] += 1
        for i in range(1, len(d) - 1):
            y, x, z = d[i - 1], d[i], d[i + 1]
            if y[0] in PH and x[0] in PH and z[0] in PH:
                k, a, b = Kp(y, x), Dp(y, x), Dp(x, z)
                allk.setdefault((k, a, i), N[0])
                if k == 1 and a < 0 < b and (a, b) not in seen: seen[(a, b)] = (N[0], i, F.show(d, 8))
def wrapped(st, maxsec):
    r = orig(st, maxsec); scan(r); return r
F.next_overflow = wrapped
argv = ['1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---', 'run', 'saved', str(P), '3', sys.argv[2], sys.argv[3]]
F.main(argv)
with open(sys.argv[4], 'w') as f:
    print('snapshots %d; top pairs seen %d by K: %s; dangerous triples %d' % (N[0], len(allk),
          [sum(1 for k, _, _ in allk if k == q) for q in range(4)], len(seen)), file=f)
    for (a, b), (n, i, s) in sorted(seen.items(), key=lambda kv: kv[0][1]):
        print('Delta(x,z)=%d Delta(y,x)=%d snapshot %d, x at index %d from the top; %s' % (b, a, n, i, s), file=f)
