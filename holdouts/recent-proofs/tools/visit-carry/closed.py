import sys,itertools
sys.path.insert(0,'.')
from lazy5 import visit_calls
from visit_screen import parse
def rules(tm,F,B,inw,N=8):
    T=parse(tm); f='ABCDEF'.index(F); b='ABCDEF'.index(B); R={}
    for n in range(1,N+1):
        for w in itertools.product((0,1),repeat=n):
            r=visit_calls(T,w,f,b,inw,limit=4000)
            if r: R[w]=r[:2]
    return R
def closed(R):
    out={}
    for w in R:
        x=w; seen=[]; ok=True
        while x not in seen:
            if x not in R: ok=False; break
            seen.append(x); x=R[x][0]
        if ok:
            i=seen.index(x); cyc=seen[i:]; out[w]=(sum(R[y][1] for y in cyc),len(cyc))
    return out
s=lambda w:''.join(map(str,w))
if __name__=='__main__':
    tm,F,B,inw=sys.argv[1:5]; R=rules(tm,F,B,int(inw)); Cl=closed(R)
    # irreducible closed words: not a concatenation of shorter closed words
    def splits(w):
        if not w: return True
        return any(w[:m] in Cl and splits(w[m:]) for m in range(1,len(w)) )
    irr=[w for w in Cl if not splits(w)]
    print(len(Cl),'closed;',' '.join('%s(%d/%d)'%(s(w),*Cl[w]) for w in sorted(irr,key=lambda w:(len(w),w))))
