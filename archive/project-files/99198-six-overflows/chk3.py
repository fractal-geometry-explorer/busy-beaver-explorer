import sys, collections, pickle, time
from nft import round_nft, ovf_nft, stepL
from chk2 import check
K=1
def tokens(x):
    # maximal runs of 2 -> ('P',min(v,K)); other runs -> (r,)
    out=[];i=0
    while i<len(x):
        if x[i]==2:
            j=i
            while j<len(x) and x[j]==2: j+=1
            out.append(('P',min(j-i,K))); i=j
        else: out.append((x[i],)); i+=1
    return out
def annotate(t):
    n=len(t); odd=[1 if (tok[0]!='P' and tok[0]%2) else 0 for tok in t]
    ob=[0]*n; oa=[0]*n
    for i in range(1,n): ob[i]=ob[i-1] or odd[i-1]
    for i in range(n-2,-1,-1): oa[i]=oa[i+1] or odd[i+1]
    return [t[i]+(ob[i],oa[i]) for i in range(n)]
class TSLT:
    # state: (window of last N-1 annotated tokens, cnt) where cnt = number of 2s read in current P run (capped at K), 0 if not in a P run
    def __init__(s,N,G): s.N=N; s.G=G; s.init=(('^',)*(N-1),0)
    def grams(s,x):
        w=(('^',)*(s.N-1))+tuple(annotate(tokens(x)))+('$',)
        return {w[i:i+s.N] for i in range(len(w)-s.N+1)}
    def ok_prefix(s,win,tok):
        # tok tentative (may still grow): check some gram matches win+(tok w/ any annotation)
        return any(win+((tok+(b,c)),) in s.G for b in (0,1) for c in (0,1))
    def step(s,q,a):
        win,cnt=q; out=[]
        if a==2:
            # continue / start a P run; the P token is emitted on close; track count
            n2=min(cnt+1,K)
            # quick prune: some gram must have P token with count >= n2 (or exactly when capped)
            return [(win,n2)] if cnt<K else [(win,K)]
        res=[]
        wins=[win]
        if cnt>0: wins=s.close(win,cnt)
        for w2 in wins:
            for b in (0,1):
                for c in (0,1):
                    g=w2+((a,b,c),)
                    if g in s.G: res.append((g[1:],0))
        return res
    def close(s,win,cnt):
        r=[]
        for b in (0,1):
            for c in (0,1):
                g=win+(('P',cnt,b,c),)
                if g in s.G: r.append(g[1:])
        return r
    def acc(s,q):
        win,cnt=q
        wins=[win] if cnt==0 else s.close(win,cnt)
        return any(w+('$',) in s.G for w in wins)
def main():
    import chk2
    N=int(sys.argv[1]); R=int(sys.argv[2]); steps=int(sys.argv[3]); iters=int(sys.argv[4])
    L=TSLT(N,set())
    for start in ([1,2,1],[1,1]):
        x=list(start)
        for i in range(steps):
            L.G|=L.grams(x); k,x=stepL(x)
    print('N',N,'K',K,'grams',len(L.G),flush=True)
    nfts=[round_nft(R),ovf_nft()]; t0=time.time()
    for it in range(iters):
        r=check(L,nfts,R)
        if r is None: print('CLOSED',it,len(L.G)); pickle.dump(L.G,open(f'G3_{N}_{K}.pkl','wb')); return L
        kind,w=r
        if kind!='img': print('FAIL',kind,w); return
        k,y=stepL(w); z=y; ok=True
        for j in range(3000):
            kk,z=stepL(z)
            if kk=='X': ok=False; break
        if not ok or max(y)>R: print('BAD image',w,'->',y, 'halts' if not ok else ''); return
        L.G|=L.grams(y)
        if it%20==0: print(it,len(L.G),round(time.time()-t0),'cex',w,'->',y,flush=True)
if __name__=='__main__':
    K=int(sys.argv[5]); main()
