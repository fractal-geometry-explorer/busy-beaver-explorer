"""Check of lean/Gap.lean against exact trips: a row of m tail words (1001 = 0, 1000 = 1, 1011 = 2) holding v = 2c
(a burst of c carries), then the far counter `1011 0011^4` and zero words. Runs exact trips (state F in, C out) and
records the first trip after which the row ends with `1011 1000` (the walking defect `2 0` about to arrive). Prints
the smallest margin trips - (m - 2 - L0), L0 = ceil(log3 c), which Gap.lean says is >= 0.
Usage: python3 gap_check.py SEED M RUNS MAXC."""
import random, sys
TT = "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC".split('_')
T = {}
for s_, x in enumerate('ABCDEF'):
    for b in range(2):
        y = TT[s_][3*b:3*b+3]
        T[(x, b)] = None if y[0] == '-' else (int(y[0]), 1 if y[1] == 'R' else -1, y[2])
def send(st, t):
    t = list(t); p = 0
    while p >= 0:
        if p >= len(t): t.append(0)
        o = T[(st, t[p])]
        if o is None: return 'HALT', t
        t[p], d, st = o; p += d
    return st, t
SC={0:'1001',1:'1000',2:'1011'}
def digits(v,m): return [(v//3**i)%3 for i in range(m)]
random.seed(int(sys.argv[1])); m=int(sys.argv[2])
far='1011'+'0011'*4+'0110'*6
worst=None; arrs=[]; nar=0; bad=0
for run in range(int(sys.argv[3])):
    c=random.randint(1,int(sys.argv[4]))
    v=2*c; L0=0
    while 3**L0 < c: L0+=1
    row=''.join(SC[d] for d in digits(v,m))
    t=[int(x) for x in row+far]
    for trip in range(3*m):
        st,t=send('F',t)
        if st!='C': print('ret',st); bad+=1; break
        words=[''.join(map(str,t[i:i+4])) for i in range(0,4*m,4)]
        # arrival done when all row words are 1001 again (v=0) -- detect first time row clean
        if words[m-2:]==['1011','1000']:
            # did the far end change? arrival happened
            nar+=1
            r=trip+1; arrs.append(r)
            if worst is None or r-(m-2-L0)<worst[0]: worst=(r-(m-2-L0),c,r)
            break
    else:
        # never cleaned: front still traveling? or cleaned to 0 without arrival
        pass
print(sorted(arrs)[:10]); print('arrivals',nar,'bad',bad,'min(trips - (m-2-L0)), c, trips:',worst)
