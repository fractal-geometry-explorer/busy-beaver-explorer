import sys; sys.path.insert(0,__import__('os').path.dirname(__file__))
from rules import *
import ast
tm=sys.argv[1]; T=parse(tm)
lines=[l for l in open(sys.argv[2]) if l.startswith('3ary')]
def strip0(w):
    i=0
    while i<len(w) and w[i]==0: i+=1
    return w[i:]
for l in lines:
    p=l.split()
    QL,QR=p[1],p[2]
    import re
    tup=re.findall(r'\(([^)]*)\)',l)
    qL,qR,d0,d1,d2,d2p=[tuple(int(x) for x in t.split(',') if x.strip()) for t in tup]
    for d1a in words(7):
        r5=run(T,d1a+qL,len(d1a)-1,QL,lzero=True)
        if not r5 or r5[0]!='R' or r5[1]!=QR or r5[3]==0: continue
        w=r5[2]
        if w[len(w)-len(qR):]!=qR: continue
        d2a=strip0(w[:len(w)-len(qR)])
        r6=run(T,d2a+qL,len(d2a)-1,QL,lzero=True)
        if not r6 or r6[0]!='R' or r6[1]!=QR: continue
        w6=r6[2]
        if strip0(w6)!=strip0(d1a)+d0+qR: continue
        if strip0(d1a)!=d1a: continue
        print(l.strip(),'| d1a',d1a,'d2a',d2a); break
