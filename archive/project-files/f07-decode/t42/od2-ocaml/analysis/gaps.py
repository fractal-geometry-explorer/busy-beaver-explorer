import sys;sys.path.insert(0,'/tmp/bc/ex')
from rounds2 import *
import collections
import os
ev=load(os.environ.get('LOG','/tmp/bc/ex/full25k.txt')); R=rounds(ev)
def tape(r):
    k0=r['sw'][0]
    return [(w[1],w[2]) for w in parse_R(ev[k0-1][2]) if w[0]=='D']
def gaps(t):
    pos={}
    for q,(n,k) in enumerate(t):
        if n%3==0 and k>=2 and n//3 not in pos: pos[n//3]=q
    g={}
    for j in pos:
        if j-1 in pos and pos[j]<pos[j-1]:
            g[j]=[(n, k) for n,k in t[pos[j]+1:pos[j-1]]]
    return g,pos
def fmt(v,j):
    out=[]
    for a,k in v:
        s = 'h' if a==3*j-1 else ('h-' if a==3*j-2 else ('g' if a==3*j-4 else ('g-' if a==3*j-5 else str(a))))
        out.append(s+(f"^{k}" if k>1 else ''))
    return ' '.join(out)
T=[tape(r) for r in R]; G=[gaps(t)[0] for t in T]
if __name__=='__main__':
  for n in range(60,72):
    print(R[n]['i'], ' | '.join(f"{j}:{fmt(v,j)}" for j,v in sorted(G[n].items())))
