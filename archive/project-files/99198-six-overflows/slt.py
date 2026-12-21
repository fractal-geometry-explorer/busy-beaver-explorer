import sys, collections, pickle
from nft import round_nft, ovf_nft, stepL
R=int(sys.argv[2]) if len(sys.argv)>2 else 8
N=int(sys.argv[1]) if len(sys.argv)>1 else 4
def grams(x,n=N):
    w=('^',)*(n-1)+tuple(x)+('$',)
    return {w[i:i+n] for i in range(len(w)-n+1)}
def samples(start,steps):
    G=set(); x=list(start)
    for i in range(steps):
        G|=grams(x); k,y=stepL(x)
        if k=='X': raise Exception('halt?')
        x=y
    return G
# SLT DFA: state = last n-1 symbols
def adv(G,q,a):
    g=q+(a,)
    if g not in G: return None
    return g[1:]
def acc(G,q): return q+('$',) in G
def check(G,nfts):
    init=('^',)*(N-1)
    # domain: L ∩ all-even-with-a-run>=6 ; BFS over (q, seen6) with even only
    seen={(init,0):None}; dq=collections.deque([(init,0)])
    while dq:
        q,b=dq.popleft()
        if b and acc(G,q):
            w=[];s=(q,b)
            while seen[s]: s,a=seen[s]; w.append(a)
            return ('dom',w[::-1])
        for a in range(2,R+1,2):
            q2=adv(G,q,a)
            if q2 is None: continue
            s=(q2,b or a>=6)
            if s not in seen: seen[s]=((q,b),a); dq.append(s)
    if acc(G,init): return ('empty',[])
    for nf in nfts:
        def advw(p,w):
            for a in w:
                if p is None: return None
                p=adv(G,p,a)
            return p
        trs=collections.defaultdict(list)
        for (s,a,o,t) in nf['tr']: trs[s].append((a,o,t))
        st=(init,nf['init'],advw(init,nf['pre']))
        seen={st:None}; dq=collections.deque([st])
        while dq:
            q,s,p=dq.popleft()
            if acc(G,q) and s in nf['fin']:
                pf=advw(p,nf['fin'][s])
                if pf is None or not acc(G,pf):
                    w=[];c=(q,s,p)
                    while seen[c]: c,a=seen[c]; w.append(a)
                    return ('img',w[::-1])
            for (a,o,t) in trs[s]:
                q2=adv(G,q,a)
                if q2 is None: continue
                p2=advw(p,o)
                if p2 is None:
                    # output already left L; need completion: keep a FAIL marker
                    p2='FAIL'
                c=(q2,t,p2)
                if c not in seen: seen[c]=((q,s,p),a); dq.append(c)
    return None
