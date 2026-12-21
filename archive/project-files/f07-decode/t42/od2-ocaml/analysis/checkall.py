import sys,re,collections,os;sys.path.insert(0,'/tmp/bc/ex')
from gapmap import *
def cnt(n,j):
    for a,k in T[n]:
        if a==3*j and k>=2: return k
def table(kf,vf,cond):
    t=collections.defaultdict(collections.Counter)
    for n in range(len(R)-1):
        for j in list(A[n]):
            try:
                if cond(n,j): t[kf(n,j)][vf(n,j)]+=1
            except KeyError: pass
    nd=[k for k,v in t.items() if len(v)>1]
    return t,nd
gr=lambda n,j: rel(G[n].get(j,[]),j)
tg,ndg=table(lambda n,j:(gr(n,j),A[n][j]['x']%2,A[n][j-1]['x']%2), lambda n,j:gr(n+1,j+1),
             lambda n,j: j in G[n] and j+1 in G[n+1] and j-1 in A[n])
td,ndd=table(lambda n,j:(gr(n,j+1),A[n][j+1]['x']%2), lambda n,j:A[n][j]['d'], lambda n,j: j+1 in G[n] and j+1 in A[n])
tl,ndl=table(lambda n,j:(A[n][j]['x']%2,A[n][j+1]['x']%2,gr(n,j+1)), lambda n,j:A[n][j]['x']//2-cnt(n+1,j+1),
             lambda n,j: j>=1 and j+1 in A[n] and cnt(n+1,j+1) is not None)
print('rounds',len(R))
for nm,t,nd in [('gap',tg,ndg),('eaten',td,ndd),('loss',tl,ndl)]:
    print(nm,'keys',len(t),'cases',sum(sum(v.values()) for v in t.values()),'nondet keys',len(nd),'cases in them',sum(sum(t[k].values()) for k in nd))
    for k in nd[:6]: print('   ',k,dict(t[k]))
