import sys,collections
from build import WORDS,toks,collapse,grams,minimize,write
def cgrams(s,n):
    s='0'*n+s
    return {s[i:i+n] for i in range(len(s)-n+1)}
def build_dfa2(words,G,k,CG,n):
    def nxt_tokens(ctx):
        res=[]
        for u in words:
            if ctx[-1]==u: res.append((ctx,u)); continue
            g=tuple((ctx+(u,))[-k:])
            if g in G: res.append((tuple((ctx+(u,))[-(k-1):]) if k>1 else (u,),u))
        return res
    start=('S',)
    def tstep(st,ch):
        out=set()
        if st==start:
            if ch=='0': out.add(start)
            for ctx,u in nxt_tokens(('^',)):
                if words[u][0]==ch: out.add((ctx,u,1))
            return out
        ctx,u,j=st
        if j<len(words[u]):
            if words[u][j]==ch: out.add((ctx,u,j+1))
            return out
        for c2,u2 in nxt_tokens(ctx):
            if words[u2][0]==ch: out.add((c2,u2,1))
        return out
    S0=(frozenset([start]),'0'*(n-1)); idx={S0:0}; Q=[S0]; trans=[]
    while Q:
        S,win=Q.pop(0); row=[]
        for ch in '01':
            g=win+ch
            if g not in CG: row.append(-1); continue
            T=set()
            for st in S: T|=tstep(st,ch)
            if not T: row.append(-1); continue
            key=(frozenset(T),g[1:])
            if key not in idx: idx[key]=len(idx); Q.append(key)
            row.append(idx[key])
        trans.append(row)
        if len(trans)>400000: raise Exception('too big')
    return trans
