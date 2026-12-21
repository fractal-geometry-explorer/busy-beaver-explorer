"""Test: does safety survive if every maximal run of regular odd groups is replaced by an arbitrary run (length>=1)?"""
import sys, random, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlaws import FastModel, MACHINES, fmt, split, END, regular
M = FastModel(MACHINES[int(sys.argv[3]) if len(sys.argv)>3 else 0])
rng = random.Random(int(sys.argv[2]))
def scramble(t, keepfirst):
    out=[]; i=0; n=len(t)
    while i<n:
        if regular(t[i]):
            j=i
            while j<n and regular(t[j]): j+=1
            L = rng.choice([1,1,2,2,3,4]) if not (keepfirst and i==0) else j-i
            out += [(rng.choice([1,1,1,3,3,5,7,9]),3) for _ in range(L)]
            i=j
        else:
            m,s=t[i]
            if EV and s==3 and m%2==0: m = rng.choice([2,4,6,8,10,12]) if EV==1 else m%4+4*rng.randint(0 if m%4 else 1,3)
            if EV and s==END and m>2: m = m%2+2*rng.randint(1,4)
            out.append((m,s)); i+=1
    return tuple(out)
N=int(sys.argv[1]); EV=int(sys.argv[4]) if len(sys.argv)>4 else 0; halts=collections.Counter(); bad=collections.Counter()
pool=[((2,END),)]
for it in range(N):
    t=rng.choice(pool[-2000:]) if rng.random()<.7 else rng.choice(pool)
    t=scramble(t, False)
    U=M.G(t)
    if isinstance(U,str):
        if U=='HALT':
            halts[fmt(t)]+=1
            if len(halts)<10: print('HALT', fmt(t), flush=True)
        else: bad[U]+=1
        continue
    n=split(U, rng.randint(0,1))
    if len(n)<=30: pool.append(n)
print('iters',N,'halts',sum(halts.values()),'bad',dict(bad),'pool',len(pool))
