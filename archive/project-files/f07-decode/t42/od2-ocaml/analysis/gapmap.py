import sys;sys.path.insert(0,'/tmp/bc/ex')
from gaps import *
import collections
A=[analyse(ev,r) for r in R]
def rel(v,j):
    out=[]
    for q,(a,k) in enumerate(v):
        if a in (3*j-1,3*j-2) and q==0: s=f"h{a-3*j+1:+d}" if a!=3*j-1 else 'h'
        elif a==3*j-4: s='hb'   # header of the level below
        elif a==3*j-5: s='hb-'
        else: s=str(a)
        out.append(s+(f"^{k}" if k>1 else ''))
    return ' '.join(out)
tab=collections.defaultdict(collections.Counter)
for n in range(len(R)-1):
    g0=G[n]; g1=G[n+1]
    for j in g0:
        if j+1 in g1 and j in A[n] and j-1 in A[n]:
            key=(rel(g0[j],j), A[n][j]['x']%2, A[n][j-1]['x']%2)
            tab[key][rel(g1[j+1],j+1)]+=1
det=[k for k,v in tab.items() if len(v)==1]
print('keys',len(tab),'deterministic',len(det),'cases',sum(sum(v.values()) for v in tab.values()),'in det keys',sum(sum(tab[k].values()) for k in det))
pass

def check(name, keyf, valf):
    t=collections.defaultdict(collections.Counter)
    for n in range(len(R)-1):
        for j in G[n]:
            if j+1 in G[n+1] and j in A[n] and j-1 in A[n] and j+1 in A[n+1]:
                t[keyf(n,j)][valf(n,j)]+=1
    nd=[k for k,v in t.items() if len(v)>1]
    print(name,'keys',len(t),'nondet',len(nd),'cases',sum(sum(v.values()) for v in t.values()))
    for k in nd[:8]: print('   ',k,dict(t[k]))
