"""Print, for each tick inside phases starting at >= lo, the changed windows of W (front F cells excluded)."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid, sci
m=sys.argv[1]; lim=10**int(sys.argv[2]); lo=float(sys.argv[3]); hi=float(sys.argv[4]); F=int(sys.argv[5])
h=Hybrid(m); prev=None
s=lambda W: ''.join(map(str,W))
for t,L,W in h.visits(lim):
    if t=="HALT": break
    if t>hi: break
    if prev and t>=lo and L==prev[1]+h.c.g:
        a,b=s(prev[2]),s(W); n=max(len(a),len(b)); a=a.ljust(n,'0'); b=b.ljust(n,'0')
        d=[i for i in range(F,n) if a[i]!=b[i]]
        fr=[i for i in range(F) if a[i]!=b[i]]
        if d:
            x,y=d[0],d[-1]
            print(f"L{prev[1]:>4}->{L:<4} front{fr[:1]}..{fr[-1:]} win {x}..{y}  {a[x-6:x]}[{a[x:y+1]}]{a[y+1:y+7]} -> [{b[x:y+1]}]")
        else: print(f"L{prev[1]}->{L} front only {fr[:1]}..{fr[-1:]}")
    prev=(t,L,W)
