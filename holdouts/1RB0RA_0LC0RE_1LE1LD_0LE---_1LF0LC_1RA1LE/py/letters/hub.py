"""Single-call maps for T45 with an arbitrary hub (qi->qo, no pre/post): a call enters word w at its first cell
in state qi (head moving right across the boundary) and returns when the head crosses back left of w[0] in
state qo.  A crossing into the opaque rest X in state qi is a nested call, answered by qo at the last cell.
Any other crossing is reported."""
import sys, itertools
from call import T
S='ABCDEF'
def call(w, qi, qo, maxsteps=10**5):
    tp=list(w); n=len(tp); pos=0; st=S.index(qi); k=0; t=0; qi_=st; qo_=S.index(qo)
    while t<maxsteps:
        if pos==n:
            if st==qi_: k+=1; pos=n-1; st=qo_; continue
            return ('X'+S[st], tp, k)
        if pos<0:
            return ('ok' if st==qo_ else 'L'+S[st], tp, k)
        r=T[(st,tp[pos])]
        if r is None: return ('HALT', tp, k)
        tp[pos]=r[0]; pos+=r[1]; st=r[2]; t+=1
    return ('loop', tp, k)
def gears(qi,qo,maxlen=8):
    res={}
    for L in range(1,maxlen+1):
        for w in itertools.product((0,1),repeat=L):
            r=call(list(w),qi,qo)
            if r[0]=='ok': res[w]=(tuple(r[1]),r[2])
    # cycles
    out=[]; seen=set()
    for w in res:
        if w in seen: continue
        cyc=[w]; x=w; tot=0; ok=True
        while True:
            if x not in res: ok=False; break
            y,k=res[x]; tot+=k
            if y==w: break
            if y in cyc or len(cyc)>20: ok=False; break
            cyc.append(y); x=y
        if ok:
            for c in cyc: seen.add(c)
            out.append((len(w),len(cyc),tot,[''.join(map(str,c)) for c in cyc]))
    return out
if __name__=="__main__":
    qi,qo=sys.argv[1],sys.argv[2]
    for g in sorted(gears(qi,qo,int(sys.argv[3]) if len(sys.argv)>3 else 8)):
        print(g)
