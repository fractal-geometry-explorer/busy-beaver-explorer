import sys,itertools
sys.path.insert(0,'/tmp/inv/cl')
import gfp
from fix import ALL,DFA,minimize
NONE=DFA([[0,0]],set())
def lang(tag,good):
    S={}
    for k in range(4):
        for z in range(4):
            for Ka in [('B',k)]+[('E',n) for n in range(12)]:
                for Za in [('B',z)]+[('E',n) for n in range(12)]:
                    S[(Ka,Za)]=ALL if good((Ka,Za)) else NONE
    gfp.TGT.clear()
    return minimize(gfp.pre(S,tag))
def ex(D,n=10,maxlen=12):
    out=[]
    for L in range(0,maxlen):
        for w in itertools.product((0,1),repeat=L):
            if L and w[0]==0: continue
            q=D.i
            for a in reversed(w): q=D.d[q][a]
            if q in D.F: out.append(''.join(map(str,w)))
            if len(out)>=n: return out
    return out
def kres(a): return a[1]%4
for tag,exp in [((('B',2),('B',1)),1),((('B',1),('B',1)),2),((('B',2),('E',1)),1),((('B',1),('E',5)),2)]:
    off=lang(tag,lambda t,exp=exp: kres(t[0])!=exp)
    on=lang(tag,lambda t,exp=exp: kres(t[0])==exp)
    print(tag,"expected K mod 4 ->",exp,"| off-pattern words:",len(off.d),"states, e.g.",ex(off),"| on-pattern e.g.",ex(on,4))
