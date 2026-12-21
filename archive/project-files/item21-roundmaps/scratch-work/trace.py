import sys,re
from sim3 import *
def rle(s):
    # compress repeated 2-4 char words
    out=re.sub(r'((?:10){2,})', lambda m:'(10)^%d '%(len(m.group(1))//2), s)
    out=re.sub(r'((?:0111){2,})', lambda m:'(0111)^%d '%(len(m.group(1))//4), out)
    out=re.sub(r'((?:1011){2,})', lambda m:'(1011)^%d '%(len(m.group(1))//4), out)
    return out
def trace(m,word,maxn=10**6):
    T=parse(m); tape=dict((i,int(c)) for i,c in enumerate(word) if c=='1'); h=0;q='E';n=0;lastd=None
    while n<maxn:
        s=tape.get(h,0); t=T[(q,s)]
        if t is None: print('HALT',n); return
        w,d,q2=t
        if d!=lastd:
            lo=min(min(tape),h); hi=max(max(tape),h)
            st=''.join(('[%s>'%q if i==h else '')+str(tape.get(i,0)) for i in range(lo-1,hi+2))
            print(n, 'L' if d<0 else 'R', rle(st))
        lastd=d
        if w: tape[h]=1
        else: tape.pop(h,None)
        h+=d;q=q2;n+=1
        if q=='E' and h<min(tape): print('END',n,decode(''.join(str(tape.get(i,0)) for i in range(h,max(tape)+1)))); return
