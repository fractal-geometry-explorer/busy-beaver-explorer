import sys,collections,itertools
WORDS={'c':'1101010','b':'0011001','a':'10','e':'01','0':'0','1':'1'}
def toks(st,words):
    n=len(st); INF=10**9
    best=[(INF,0)]*(n+1); best[n]=(0,0); ch=[None]*(n+1)
    for i in range(n-1,-1,-1):
        for nm,w in words.items():
            if st.startswith(w,i):
                c=best[i+len(w)]; cand=(c[0]+(1 if len(w)==1 else 0), c[1]+1)
                if cand<best[i]: best[i]=cand; ch[i]=nm
    out=[];i=0
    while i<n: out.append(ch[i]); i+=len(words[ch[i]])
    return out
def collapse(t):
    r=[]
    for x in t:
        if not r or r[-1]!=x: r.append(x)
    return r
def grams(seq,k):
    s=['^']+seq
    G=set()
    for i in range(len(s)):
        G.add(tuple(s[max(0,i-k+1):i+1]))
    return G
def build_dfa(words,G,k):
    # NFA states: (ctx tuple of last <=k-1 collapsed tokens incl current, pos) ; pos = index within current token word; at boundary pos==len
    # start: ctx=('^',), boundary. Leading zeros: start loops on 0.
    start=('S',)
    def nxt_tokens(ctx):
        # tokens u allowed after ctx (u != ctx[-1] gives new run; u == ctx[-1] repeat)
        res=[]
        for u in words:
            if ctx[-1]==u: res.append((ctx,u)); continue
            g=tuple((ctx+(u,))[-k:])
            if g in G: res.append((tuple((ctx+(u,))[-(k-1):]) if k>1 else (u,),u))
        return res
    # NFA transitions on cells from state (ctx, u, j) meaning inside token u (ctx already includes u), next char words[u][j]
    def step(st,ch):
        out=set()
        if st==start:
            if ch=='0': out.add(start)
            for ctx,u in nxt_tokens(('^',)):
                if words[u][0]==ch: out.add(norm((ctx,u,1)))
            return out
        ctx,u,j=st
        if j<len(words[u]):
            if words[u][j]==ch: out.add(norm((ctx,u,j+1)))
            return out
        return out
    def norm(st):
        # if at end of token, epsilon to boundary: represent boundary as (ctx,u,len) and expand on next read
        return st
    def step2(st,ch):
        if st==start: return step(st,ch)
        ctx,u,j=st
        if j<len(words[u]): return step(st,ch)
        out=set()
        for c2,u2 in nxt_tokens(ctx):
            if words[u2][0]==ch: out.add((c2,u2,1))
        return out
    # subset construction
    S0=frozenset([start]); idx={S0:0}; Q=[S0]; trans=[]
    while Q:
        S=Q.pop(0); row=[]
        for ch in '01':
            T=set()
            for st in S: T|=step2(st,ch)
            T=frozenset(T)
            if not T: row.append(-1); continue
            if T not in idx: idx[T]=len(idx); Q.append(T)
            row.append(idx[T])
        trans.append(row)
    return trans
def minimize(trans):
    n=len(trans)
    # all states accepting (prefix closed); dead = -1. Moore partition refinement
    part=[0]*n
    while True:
        sig={}
        newp=[]
        for s in range(n):
            key=(part[s],)+tuple(part[t] if t>=0 else -1 for t in trans[s])
            newp.append(sig.setdefault(key,len(sig)))
        if len(sig)==len(set(part)): break
        part=newp
    m=len(set(part)); nt=[None]*m
    for s in range(n): nt[part[s]]=[part[t] if t>=0 else -1 for t in trans[s]]
    return nt,part[0]
def write(fn,trans,start):
    with open(fn,'w') as f:
        f.write(f"{len(trans)} {start}\n")
        for r in trans: f.write(f"{r[0]} {r[1]}\n")
if __name__=='__main__':
    k=int(sys.argv[1]); K=int(sys.argv[2]); files=sys.argv[3:]
    GL=set(); GR=set()
    rw={n:w[::-1] for n,w in WORDS.items()}
    for fn in files:
        for line in open(fn):
            i,s,h,t=line.split(); h=int(h)
            left=t[:max(0,h-K)]; right=t[h+K+1:][::-1]
            GL|=grams(collapse(toks(left.lstrip('0'),WORDS)),k)
            GR|=grams(collapse(toks(right.lstrip('0'),rw)),k)
    L=build_dfa(WORDS,GL,k); R=build_dfa(rw,GR,k)
    L,ls=minimize(L); R,rs=minimize(R)
    write('L.dfa',L,ls); write('R.dfa',R,rs)
    print('grams',len(GL),len(GR),'dfa',len(L),len(R))
