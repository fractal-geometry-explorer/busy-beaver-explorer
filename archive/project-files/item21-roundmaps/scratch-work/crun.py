import re,sys
from sim3 import parse,M3,M2
from trace import rle
def expand(s):
    # s like "0111^3 0 B> 100 10^3 1100" tokens: word^n, word, Q>
    toks=s.split(); cells=[]; head=None; q=None
    for t in toks:
        if t.endswith('>'): head=len(cells); q=t[0]; continue
        if '^' in t: w,n=t.split('^'); cells+= [int(c) for c in w]*int(n)
        else: cells+=[int(c) for c in t]
    return cells,head,q
def crun(m,s,stop,maxn=10**6,show=False):
    T=parse(m); cells,h,q=expand(s); tape={i:1 for i,c in enumerate(cells) if c}; n=0
    def st():
        lo=min(min(tape),h); hi=max(max(tape),h)
        return rle(''.join(('[%s>'%q if i==h else '')+str(tape.get(i,0)) for i in range(lo-1,hi+2)))
    while n<maxn:
        if n>0 and stop(q,h,tape): return n,st()
        s_=tape.get(h,0); t=T[(q,s_)]
        if t is None: return 'HALT',n,st()
        w,d,q=t
        if w: tape[h]=1
        else: tape.pop(h,None)
        h+=d; n+=1
    return 'timeout',st()
