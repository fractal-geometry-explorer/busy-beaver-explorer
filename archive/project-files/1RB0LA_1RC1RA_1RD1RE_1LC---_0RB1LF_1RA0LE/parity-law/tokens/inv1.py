from macro import *
import random,sys
def inv(cfg):
    typ,L,c,g,R=cfg
    for b in L:
        if b%2: return 'Lodd'
    for i,(k,z) in enumerate(R):
        if z is None:
            if i!=len(R)-1: return 'Rnone'
            continue
        if z%2: return 'Zodd%d'%z
        if z==0:
            if k<2: return 'def_k'
            if i+1>=len(R): return 'def_last'
            if R[i+1][0]<2 and R[i+1][1] is not None: return 'def_k2'
            if R[i+1][1]==0 and R[i+1][0]<3: return 'def_between'
    if typ=='S':
        if c%2==0: return 'Sc_even'
    else:
        if g is not None:
            if g%2==0: return 'g_even'
            if g==1:
                if not R: return 'g1_empty'
                if R[0][0]<2 and R[0][1] is not None: return 'g1_k'
                if R[0][1]==0 and R[0][0]<3: return 'g1_between'
                if c<3: return 'g1_c'
    return None
def gen():
    typ=random.choice('DS')
    nL=random.randint(0,4)
    L=[random.choice([2,2,4,6,8,10,12,14]) for _ in range(nL)]
    R=[]
    for i in range(random.randint(1,6)):
        k=random.choice([1,1,2,3,3,4,5,6,7]); z=random.choice([0,2,2,4,6,8,10,12])
        R.append([k,z])
    R[-1][1]=None
    # repair defects
    for i in range(len(R)):
        if R[i][1]==0:
            R[i][0]=max(R[i][0],2)
            if i+1<len(R): R[i+1][0]=max(R[i+1][0],3)
            else: R[i][1]=2
    R=[tuple(x) for x in R]
    if typ=='S':
        c=random.choice([1,1,3,5,7,9]); g=0
    else:
        c=random.randint(1,12); g=random.choice([1,3,3,5,7,9,11,None])
        if g is None: R=[]
        if g==1:
            if R[0][0]<3: R[0]=(3,R[0][1])
            if c<3: c=3
    cfg=(typ,L,c,g,R)
    return cfg
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
from collections import Counter
bad=Counter()
for _ in range(N):
    cfg=gen()
    w=inv(cfg)
    if w: continue
    try:
        r=step(cfg)
    except Bad as e:
        bad['BAD']+=1; 
        if bad['BAD']<3: print('BAD',cfg,e)
        continue
    nxt=r[0]
    if isinstance(nxt,str):
        why='HALT/'+nxt
    else:
        why=inv(nxt)
    if why:
        bad[why]+=1
        if bad[why]<=3: print(why,cfg,'->',nxt)
print(bad)
