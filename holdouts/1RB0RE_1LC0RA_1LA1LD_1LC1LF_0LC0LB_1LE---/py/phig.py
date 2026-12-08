"""The total phase map phiG: phi of lean/Map.lean where it is defined, else one local run of the tail region
(lean/MapG.lean).  Checked against the plain machine."""
import sys, itertools, random
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phases import T as TT, tail_cells, nextps
from phimap import phi, lead1, norm
from localrun import lrun
W=4; FUEL=10**6
def blocks(cells):
    """cells start with 0: blocks of ones after each 0; trailing empty blocks dropped."""
    out=[]
    for c in cells:
        if c==0: out.append(0)
        else: out[-1]+=1
    while out and out[-1]==0: out.pop()
    return out
def local_end(k,tl):
    """`localEnd` of lean/MapG.lean: two ones left over on the wall of k pairs, tail tl."""
    if k<3: return ('fail','small k')
    X=[1,1]+tail_cells(tl)
    r=X+[0]*(2*len(X)+64)
    res=lrun(FUEL,[1,0]*W,r,1)
    if res is None: return ('fail','fuel')
    if res[0]=='halt': return ('halt',)
    if res[0]=='exL' and res[3]==2:
        rr=res[2]; a=0
        while a<len(rr) and rr[a]==1: a+=1
        return ('ps',2*(k+2-W)+2+a,tuple(blocks(rr[a:])))
    return ('fail',res[0],res[3] if len(res)>3 else None)
def end2G(k,T):
    from phimap import end2
    r=end2(k,list(T))
    if r is not None: return ('ps',r[0],tuple(r[1]))
    return local_end(k,list(T))
def dEndG(k,m,T):
    T=list(T)
    while m==1 and T:
        u=T.pop(0); k,m=k+1+4*(u//3),u%3
    if m==0: return ('ps',2*k+7,()) if not T else ('ps',2*k+7+T[0],tuple(T[1:]))
    if m==1: return ('ps',2*k+9,())
    return end2G(k,T)
def phiG(M,T):
    if M<5: return ('fail','small')
    return dEndG(5+4*((M-5)//3),(M-5)%3,T)
def check_small(n=3000,seed=1):
    rnd=random.Random(seed); bad=0; cnt={}
    for i in range(n):
        L=rnd.randint(0,7)
        T=tuple(rnd.choice([0,1,1,2,2,2,3,4,5,7]) for _ in range(L))
        if T and T[-1]==0: continue
        M=rnd.randint(30,40)
        g=phiG(M,T); x=nextps(M,T)
        cnt[g[0]]=cnt.get(g[0],0)+1
        if g[0]=='halt': ok= x[0]=='halt'
        elif g[0]=='ps': ok= x[0]!='halt' and norm(g[1],g[2])==norm(*x[:2])
        else: ok=False
        if not ok: bad+=1; print('MISMATCH',M,T,g,x[:2])
    print('random pairs',cnt,'bad',bad)
if __name__=='__main__':
    check_small()
    # every tail of up to 5 blocks of 0..4 with the local run alone (m=2 ends), against the machine
    bad=0;n=0
    for L in range(6):
        for T in itertools.product(range(5),repeat=L):
            if T and T[-1]==0: continue
            M=33+2  # M = 2 mod 3 -> ends with two ones left over ... (M-5)%3==2 -> M%3==1
            M=31+3
            assert (M-5)%3==2
            g=local_end(5+4*((M-5)//3),list(T)); x=nextps(M,T); n+=1
            if g[0]=='halt': ok= x[0]=='halt'
            elif g[0]=='ps': ok= x[0]!='halt' and norm(g[1],g[2])==norm(*x[:2])
            else: ok=False
            if not ok: bad+=1; print('LOCAL MISMATCH',T,g,x[:2])
    print('local run alone on',n,'tails, bad',bad)
