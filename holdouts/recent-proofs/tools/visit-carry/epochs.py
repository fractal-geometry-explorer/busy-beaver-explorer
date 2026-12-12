"""Snapshots at each overflow: letter words of the tails and the concrete parts, to look for an epoch map."""
import sys, json
from lazy5 import Batched
def spec(x):
    if x=='-': return None
    F,B,l=x.split(','); return (F,B,int(l))
tm,ls,rs,N=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4])
z=Batched(tm,spec(ls),spec(rs))
last=(0,0); out=[]
def rl(c):
    s=''.join(map(str,c)); return s
while len(out)<N:
    z.run_batched(200)
    o=(z.Ls.overflows,z.Rs.overflows)
    if o!=last:
        last=o
        w=lambda S:' '.join(''.join(map(str,c))+('^%d'%p.bit_length() if p else '') for c,p in S.tail)
        out.append(o)
        print(o,'q',z.q,'h',z.h,'| L',rl(reversed(z.Ls.C)),'[',w(z.Ls),'] | R',rl(z.Rs.C),'[',w(z.Rs),']',flush=True)
