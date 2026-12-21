import sys, random
sys.path.insert(0,'/home/user/bbe/holdouts/1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE/py')
from listmap import tm_next, tailF
def parseV(x):
    # all-even list -> V entries (groups), run 2j+2 => 4 followed by (j-1) groups of -1
    V=[];cur=0
    for r in x:
        if r==2: cur+=1
        else:
            V.append(cur); cur=0
            for _ in range((r-4)//2): V.append(-1)
    V.append(cur); return V
def G(v,R): return ([2]*v+[1,1]+tailF(R)) if v>=0 else [1]+tailF(R)
def ovfX(V):
    vs,a=V[:-1],V[-1]
    if a>=1:
        R=[2]*(a-1)+[1,1]
        for v in reversed(vs): R=G(v,R)
        return [1,1]+tailF(R)
    else:
        # a==0: last group special: 2^{v_last} 1 2 1
        if not vs: return [1,2,1]
        R=([2]*vs[-1]+[1,2,1]) if vs[-1]>=0 else None
        if R is None: return None
        for v in reversed(vs[:-1]): R=G(v,R)
        return [1,1]+tailF(R)
if __name__=='__main__':
    rng=random.Random(1); bad=0; n=0
    for t in range(3000):
        k=rng.randint(1,6); V=[rng.randint(0,6) for _ in range(k)]
        # insert isolated -1s
        for i in range(1,len(V)-1):
            if rng.random()<0.3 and V[i-1]>=0: V[i]=-1
        if V[-1]<0 or V[0]<0: continue
        x=[]
        for i,v in enumerate(V[:-1]):
            if v==-1: x[-1]+=2; continue
            x+=[2]*v+[4]
        x+=[2]*V[-1]
        if parseV(x)!=V: print('parse',V,x); break
        exp=ovfX(V); got=tm_next(x)
        n+=1
        if exp!=got:
            bad+=1
            if bad<6: print(V,x,'\n exp',exp,'\n got',got)
    print('tested',n,'bad',bad)
