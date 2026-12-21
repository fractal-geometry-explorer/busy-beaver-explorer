"""Learn a 2-testable token language of each side (outward from the head) from sampled configurations."""
import sys, collections, json
def tokens(s, minrep=3, periods=(3,4)):
    out=[]; i=0; lit=''
    while i<len(s):
        best=None
        for p in periods:
            j=i+p
            while j<len(s) and s[j]==s[j-p]: j+=1
            n=(j-i)//p
            if n>=minrep and (best is None or n*p>best[1]*best[0]): best=(p,n)
        if best:
            p,n=best
            if lit: out.append(('L',lit)); lit=''
            out.append(('R',s[i:i+p],n%2)); i+=p*n
        else: lit+=s[i]; i+=1
    if lit: out.append(('L',lit))
    return out
def learn(files, K, maxlit=12, every=1, k=2):
    big={'L':collections.Counter(),'R':collections.Counter()}; first={'L':collections.Counter(),'R':collections.Counter()}
    longlit=collections.Counter()
    for f in files:
        for k,line in enumerate(open(f)):
            if k%every: continue
            p=line.split()
            if len(p)<3: continue
            for side,s in (('L',p[1]),('R',p[2])):
                if s=='-': continue
                t=tokens(s[K:])  # rest beyond the window... but tokens should come from the whole side
                t=tokens(s)
                t=[x if x[0]=='R' or len(x[1])<=maxlit else ('X',x[1]) for x in t]
                for x in t:
                    if x[0]=='X': longlit[x[1][:40]]+=1
                seq=[('^',)]*(k-1)+t+[('$',)]
                for j in range(len(seq)-k+1): big[side][tuple(seq[j:j+k])]+=1
    return big,longlit
def tok_rx(x):
    if x[0]=='L': return x[1]
    if x[0]=='R':
        w=x[1]; return '(%s(%s%s)*)'%(w*(3+ (x[2]!=1)) if False else w*(4 if x[2]==0 else 3), w, w) if True else ''
    raise ValueError(x)
def regex(bigrams):
    """2-testable language as an NFA-friendly regex is awkward; build an explicit NFA instead (see nfa_from_bigrams)."""
    pass
from fa import NFA, parse, reverse_dfa_nfa
def nfa_from_bigrams(bg):
    A=NFA(); start=A.new(); final=A.new(); ent={}; ex={}
    toks=set(a for a,b in bg)|set(b for a,b in bg)
    for t in toks:
        if t[0] in '^$': continue
        if t[0] in 'LX': rx=t[1]
        else:
            w=t[1]; rx='%s(%s)*'%(w*(3 if t[2]==1 else 4), w*2)
        ent[t],ex[t]=parse(rx,A)
    for a,b in bg:
        x=start if a[0]=='^' else ex[a]
        y=final if b[0]=='$' else ent[b]
        A.eps[x].add(y)
    return A,start,final
def side_dfa(bg):
    A,i,o=nfa_from_bigrams(bg)
    return reverse_dfa_nfa(A,i,o)

def nfa_kgram(gr, k):
    """k-testable: NFA states = last k-1 tokens (context); reading token b from context c allowed iff c+(b,) in gr."""
    A=NFA(); start=A.new(); final=A.new(); node={}
    def ctx(c):
        if c not in node: node[c]=A.new()
        return node[c]
    A.eps[start].add(ctx((('^',),)*(k-1)))
    for g in gr:
        c=g[:-1]; b=g[-1]
        if b[0]=='$': A.eps[ctx(c)].add(final); continue
        if b[0] in 'LX': rx=b[1]
        else:
            w=b[1]; rx='%s(%s)*'%(w*(3 if b[2]==1 else 4), w*2)
        i,o=parse(rx,A)
        A.eps[ctx(c)].add(i); A.eps[o].add(ctx(c[1:]+(b,)))
    return A,start,final
def side_dfa_k(gr,k):
    A,i,o=nfa_kgram(gr,k); return reverse_dfa_nfa(A,i,o)
