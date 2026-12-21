from tr import *
from functools import lru_cache
import sys
CODE={'1011':'w0','1101':'w1','1010':'w2','1100':'w3'}
TOK=dict(CODE)
TOK.update({'1111010':'g1','1111011':'g0','1111111010':'h','111010':'k'})
BR={'001100':'B1','001101':'B0','001111011':'Bw','001111010':'Bv'}
def parse(s,extra=()):
    toks=dict(TOK); 
    for x in extra: toks[x]='?'+x
    @lru_cache(None)
    def go(i):
        if len(s)-i<=6: return ('end'+s[i:],)
        for w,n in toks.items():
            if s.startswith(w,i):
                r=go(i+len(w))
                if r is not None: return (n,)+r
        return None
    for b,n in BR.items():
        if s.startswith(b):
            r=go(len(b))
            if r is not None: return (n,)+r
    return None
def rstr(tp,B):
    hi=max(c for c,v in tp.items() if v=='1'); return pr(tp,B,hi+1)
if __name__=='__main__':
    sys.setrecursionlimit(10000)
    from collections import Counter
    bad=Counter(); tot=0; ends=Counter(); ex={}
    for i,j in enumerate(J):
        if i<55: continue
        jj,tp=load(i); B=j['B']
        for e in range(int(sys.argv[1])):
            if e%2==0:
                s=rstr(tp,B); r=parse(s); tot+=1
                if r is None: bad[s[:14]]+=1; ex.setdefault(s[:14],(i,e,s[:90]))
                else: ends[r[-1]]+=1
            run(tp,B,'D',B,1)
    print('states',tot,'bad',sum(bad.values()))
    for k,v in bad.most_common(12): print(v,ex[k])
    print(ends.most_common(12))
