from macro import *
import random,sys
from collections import Counter
def dl(z): return z is not None and z%4==0
def inv(cfg):
    typ,L,c,g,R=cfg
    for b in L:
        if b%2: return 'Lodd'
    for i,(k,z) in enumerate(R):
        if z is None:
            if i!=len(R)-1: return 'Rnone'
            continue
        if z%2: return 'Zodd%d'%z
        if dl(z):
            if k<2: return 'dl_k'
            if i+1>=len(R): return 'dl_last'
            k2,z2=R[i+1]
            if z2 is not None and k2<2: return 'dl_k2'
            if dl(z2) and k2<3: return 'dl_between'
    if typ=='S':
        if c%2==0: return 'Sc_even'
    else:
        if g is not None:
            if g%2==0: return 'g_even'
            if g%4==1:
                if not R: return 'g1_empty'
                if c<3: return 'g1_c'
                k2,z2=R[0]
                if z2 is not None and k2<2: return 'g1_k'
                if dl(z2) and k2<3: return 'g1_between'
        elif R: return 'gnone_R'
    return None
def gen():
    typ=random.choice('DS')
    L=[random.choice([2,2,4,6,8,10,12,14]) for _ in range(random.randint(0,4))]
    R=[[random.choice([1,1,2,3,3,4,5,6,7]), random.choice([0,2,2,4,6,8,10,12])] for _ in range(random.randint(1,6))]
    R[-1][1]=None
    for i in range(len(R)):
        if dl(R[i][1]):
            R[i][0]=max(R[i][0],2)
            if i+1<len(R): R[i+1][0]=max(R[i+1][0],3)
    R=[tuple(x) for x in R]
    if typ=='S': c=random.choice([1,1,3,5,7,9]); g=0
    else:
        c=random.randint(1,12); g=random.choice([1,3,3,5,7,9,11,13,None])
        if g is None: R=[]
        elif g%4==1:
            R[0]=(max(R[0][0],3),R[0][1]); c=max(c,3)
    return (typ,L,c,g,R)
if __name__=='__main__':
    random.seed(int(sys.argv[1])); N=int(sys.argv[2])
    bad=Counter(); n=0
    for _ in range(N):
        cfg=gen()
        if inv(cfg): continue
        n+=1
        try: r=step(cfg)
        except Bad as e:
            bad['BAD']+=1
            if bad['BAD']<3: print('BAD',cfg,e)
            continue
        nxt=r[0]
        why=('HALT/'+nxt) if isinstance(nxt,str) else inv(nxt)
        if why:
            bad[why]+=1
            if bad[why]<=3: print(why,cfg,'->',nxt)
    print('tested',n,bad)
