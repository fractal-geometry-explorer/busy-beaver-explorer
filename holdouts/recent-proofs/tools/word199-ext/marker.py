"""Is the pass position intrinsic to W?  For each tick in phases with start >= lo, cursor c = first changed cell of
the next tick at index >= F.  Searches for a pattern s (len 3..10) and offset delta such that for (almost) every
tick the first occurrence of s at index >= F is at c + delta.  usage: marker.py MACHINE LOG10 lo F"""
import os, sys
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid
m=sys.argv[1]; lim=10**int(sys.argv[2]); lo=float(sys.argv[3]); F=int(sys.argv[4])
h=Hybrid(m); prev=None; data=[]
s=lambda W: ''.join(map(str,W))
for t,L,W in h.visits(lim):
    if t=="HALT": break
    if prev and prev[0]>=lo and L==prev[1]+h.c.g:
        a,b=s(prev[2]),s(W); n=max(len(a),len(b)); a=a.ljust(n,'0'); b=b.ljust(n,'0')
        d=[i for i in range(F,n) if a[i]!=b[i]]
        if d: data.append((a,d[0]))
    prev=(t,L,W)
print(len(data),'ticks')
best=[]
for ln in range(3,11):
    cnt=Counter()
    for a,c in data:
        pats=set()
        for i in range(F,len(a)-ln):
            p=a[i:i+ln]
            if p in pats: continue
            pats.add(p)
            cnt[(p,i-c)]+=1
    for (p,dl),v in cnt.most_common(3): best.append((v,ln,p,dl))
best.sort(reverse=True)
for v,ln,p,dl in best[:10]: print(f"{v}/{len(data)} ticks: first '{p}' after cell {F} is at cursor{dl:+d}")
