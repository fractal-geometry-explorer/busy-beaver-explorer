import sys,random,itertools
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/py')
import phasemap as P
rnd=random.Random(21)
def inJ(w,k):
    r=[(a,len(list(g))) for a,g in itertools.groupby(w)]
    if not r or r[0][0]!=1 or r[-1][0]!=0: return False
    if any(a==1 and L==1 for a,L in r): return False
    e=r[-1][1]
    return (e>=2 and e%4 in (2,3)) if k==1 else (e>=3 and e%4 in (3,0))
bad=0; tot=0
for tr in range(600):
    k=rnd.choice([1,2])
    while True:
        rs=[]
        for _ in range(rnd.randint(1,12)):
            rs+=[(1,rnd.choice([2,2,2,3,4,5,8,9,13,30])),(0,rnd.choice([1,2,2,3,3,4,6,7,10,14]))]
        e=rnd.choice([2,3,6,7,10] if k==1 else [3,4,7,8,11]); rs[-1]=(0,e)
        w=bytes(b for a,L in rs for b in [a]*L)
        if inJ(w,k): break
    K=4*10**12+k; Z=1+4*rnd.randint(0,5)
    for s in range(300):
        w,K,Z,dt=P.full_sweep(w,K,Z); tot+=1
        if K%4 not in (1,2) or not inJ(w,K%4):
            bad+=1; print("OUT", K%4, " ".join(f"{a}^{len(list(g))}" for a,g in itertools.groupby(w))[-80:]); break
print("random J words",600,"sweeps",tot,"left J or step",bad)
