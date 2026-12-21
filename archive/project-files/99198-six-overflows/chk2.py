import sys, collections, pickle, time
from nft import round_nft, ovf_nft, stepL
def annotate(x):
    n=len(x); ob=[0]*n; oa=[0]*n
    for i in range(1,n): ob[i]=ob[i-1] or x[i-1]%2
    for i in range(n-2,-1,-1): oa[i]=oa[i+1] or x[i+1]%2
    return [(x[i],ob[i],oa[i]) for i in range(n)]
class SLT:
    def __init__(s,N,G): s.N=N; s.G=G; s.init=('^',)*(N-1)
    def grams(s,x):
        w=(('^',)*(s.N-1))+tuple(annotate(x))+('$',)
        return {w[i:i+s.N] for i in range(len(w)-s.N+1)}
    def step(s,q,a):
        out=[]
        for b in (0,1):
            for c in (0,1):
                g=q+((a,b,c),)
                if g in s.G: out.append(g[1:])
        return out
    def acc(s,q): return q+('$',) in s.G
def check(L,nfts,R):
    init=L.init
    seen={(init,0):None}; dq=collections.deque([(init,0)])
    while dq:
        q,b=dq.popleft()
        if b and L.acc(q):
            w=[];st=(q,b)
            while seen[st]: st,a=seen[st]; w.append(a)
            return ('dom',w[::-1])
        for a in range(2,R+1,2):
            for q2 in L.step(q,a):
                st=(q2,b or a>=6)
                if st not in seen: seen[st]=((q,b),a); dq.append(st)
    if L.acc(init): return ('empty',[])
    def advw(P,w):
        for a in w:
            P=frozenset(q2 for q in P for q2 in L.step(q,a))
        return P
    for nf in nfts:
        trs=collections.defaultdict(list)
        for (s,a,o,t) in nf['tr']: trs[s].append((a,o,t))
        st=(init,nf['init'],advw(frozenset([init]),nf['pre']))
        seen={st:None}; dq=collections.deque([st])
        while dq:
            q,s,P=dq.popleft()
            if L.acc(q) and s in nf['fin']:
                Pf=advw(P,nf['fin'][s])
                if not any(L.acc(p) for p in Pf):
                    w=[];c=(q,s,P)
                    while seen[c]: c,a=seen[c]; w.append(a)
                    return ('img',w[::-1])
            for (a,o,t) in trs[s]:
                for q2 in L.step(q,a):
                    c=(q2,t,advw(P,o))
                    if c not in seen: seen[c]=((q,s,P),a); dq.append(c)
    return None
if __name__=='__main__':
    N=int(sys.argv[1]); R=int(sys.argv[2]); steps=int(sys.argv[3]); iters=int(sys.argv[4])
    L=SLT(N,set())
    for start in ([1,2,1],[1,1]):
        x=list(start)
        for i in range(steps):
            L.G|=L.grams(x); k,x=stepL(x)
    print('N',N,'grams',len(L.G),flush=True)
    nfts=[round_nft(R),ovf_nft()]; t0=time.time()
    for it in range(iters):
        r=check(L,nfts,R)
        if r is None: print('CLOSED',it,len(L.G)); pickle.dump(L.G,open(f'G2_{N}.pkl','wb')); break
        kind,w=r
        if kind!='img': print('FAIL',kind,w); break
        k,y=stepL(w); z=y; ok=True
        for j in range(3000):
            kk,z=stepL(z)
            if kk=='X': ok=False; break
        if not ok or max(y)>R: print('BAD image',w,'->',y); break
        L.G|=L.grams(y)
        if it%20==0: print(it,len(L.G),round(time.time()-t0),'cex',w,'->',y,flush=True)
