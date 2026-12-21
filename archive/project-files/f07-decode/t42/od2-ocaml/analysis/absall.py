import sys,re,collections,os;sys.path.insert(0,'/tmp/bc/ex')
from checkall import *
SM=4
def absg(v,j):
    out=[];vals=[]
    for q,(a,k) in enumerate(v):
        if q==0 and a==3*j-1: s='h'
        elif q==0 and a==3*j-2: s='h-1'
        elif a==3*j-4: s='hb'
        elif a==3*j-5: s='hb-'
        elif a<=SM: s=str(a)
        else: s='X%d'%(a%3); vals.append(a)
        out.append(s+(f"^{k}" if k>1 else ''))
    return ' '.join(out),vals
def ag(n,j): return absg(G[n].get(j,[]),j)
def gapout(n,j):
    g0,v0=ag(n,j); g1,v1=ag(n+1,j+1)
    return g1+' | '+','.join(('+%d'%(b-v0[0]) if (v0 and b-v0[0] in (0,3)) else '=%d'%b) for b in v1)
T3={}
T3['gap']=table(lambda n,j:(ag(n,j)[0],A[n][j]['x']%2,A[n][j-1]['x']%2), gapout,
             lambda n,j: j in G[n] and j+1 in G[n+1] and j-1 in A[n])
T3['eaten']=table(lambda n,j:(ag(n,j+1)[0],A[n][j+1]['x']%2), lambda n,j:A[n][j]['d'], lambda n,j: j+1 in G[n] and j+1 in A[n])
T3['loss']=table(lambda n,j:(A[n][j]['x']%2,A[n][j+1]['x']%2,ag(n,j+1)[0]), lambda n,j:A[n][j]['x']//2-cnt(n+1,j+1),
             lambda n,j: j>=1 and j+1 in A[n] and cnt(n+1,j+1) is not None)
print('rounds',len(R),'max level',max(max(a) for a in A if a))
for nm,(t,nd) in T3.items():
    print(nm,'keys',len(t),'cases',sum(sum(v.values()) for v in t.values()),'nondet',len(nd),sum(sum(t[k].values()) for k in nd))
    for k in nd[:5]: print('   ',k,dict(t[k]))
