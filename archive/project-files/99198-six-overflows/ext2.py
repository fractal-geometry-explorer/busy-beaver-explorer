import sys, random
sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE/py')
from listmap import tm_next, tailF
from ext import parseV
T=tailF
def ovfX(V):
    vs,a=V[:-1],V[-1]
    if a>=1: R=[2]*(a-1)+[1,1]; pend=False
    else:
        if not vs: return [1,2,1]
        if vs[-1]<0: return None
        R=[2]*vs[-1]+[1,2,1]; vs=vs[:-1]; pend=False
    for v in reversed(vs):
        if v==-1:
            if pend: return None   # two -1 in a row: not modelled
            pend=True; continue
        if pend: R=[2]*v+[1,2]+T(T(R)); pend=False
        else: R=[2]*v+[1,1]+T(R)
    if pend: return None
    return [1,1]+T(R)
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1); bad=0; n=0; skip=0
    for t in range(4000):
        k=rng.randint(1,7); V=[rng.randint(0,6) for _ in range(k)]
        for i in range(1,len(V)-1):
            if rng.random()<0.35 and V[i-1]>=0: V[i]=-1
        if V[-1]<0 or V[0]<0: continue
        x=[]
        for i,v in enumerate(V[:-1]):
            if v==-1: x[-1]+=2; continue
            x+=[2]*v+[4]
        x+=[2]*V[-1]
        assert parseV(x)==V
        exp=ovfX(V)
        if exp is None: skip+=1; continue
        got=tm_next(x); n+=1
        if exp!=got:
            bad+=1
            if bad<6: print(V,x,'\n exp',exp,'\n got',got)
    print('tested',n,'bad',bad,'skipped',skip)
