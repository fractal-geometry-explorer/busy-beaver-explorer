# Visit-to-visit map on cells (uses model4.py) and the run-length view of a visit tape.  usage: visits.py NVISITS
import sys,collections
from model4 import *
def pairs(cells):
    out=[];i=0;n=len(cells)
    while i<n:
        a=0
        while i<n and cells[i]==1:a+=1;i+=1
        z=0
        while i<n and cells[i]==0:z+=1;i+=1
        out.append((a,z if i<n else 9))
    return out
def nextvisit(cur):
    r=post_E(cur)
    if isinstance(r,str): return r
    k,R=r
    if k%2==0: return 'EVENK'
    while k>=0: R=strip(trip(R)); k-=2
    return [0]+R
if __name__=="__main__":
    cur=[0]+[1]*11+[0,0]+[1]*3
    C=collections.Counter()
    for v in range(4,int(sys.argv[1])):
        p=pairs(cur[1:])
        if v<40 or v%50==0: print(v,' '.join(f'{a}' if z==2 else f'{a}_{z}' for a,z in p)[:230])
        for a,z in p[:-1]: C[(a%2 if a>3 else a, z)]+=1
        C['second',p[1] if len(p)>1 else None]+=1
        cur=nextvisit(cur)
        if isinstance(cur,str): print(cur);break
    for k_,v_ in sorted(C.items(),key=lambda x:-x[1]): print(k_,v_)
