import sys,time; sys.path.insert(0,'.')
from learn import *; from pctl import *
from run1 import wrap
k=int(sys.argv[1])
big,ll=learn(['d2e6.txt','d2e8.txt','d1e9.txt'],12,k=k)
t=time.time(); RL=side_dfa_k(big['L'],k); RR=side_dfa_k(big['R'],k); print('dfa',RL[0],RR[0],round(time.time()-t,1),flush=True)
DL=wrap(RL); DR=wrap(RR)
for K in map(int,sys.argv[2:]):
    t=time.time(); r,seen,h,par=search(DL,DR,K,limit=3_000_000)
    print(K,r,len(seen),round(time.time()-t,1), flush=True)
    if r=='HALT':
        c=h[0]; path=[]
        while c: path.append(c); c=par[c]
        for c in path[::-1][-12:]: print('  ','ABCDEF'[c[0]], show(c[1])[::-1], '|', show(c[2]))
