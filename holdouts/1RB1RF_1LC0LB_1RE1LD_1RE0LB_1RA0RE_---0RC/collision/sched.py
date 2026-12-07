import os; HERE = os.path.dirname(os.path.abspath(__file__))
"""Schedule-aware check of the normal shape: from every clean state (standard 3-word phase p, tail of <= L digits
with at most one mark right after a 0), a burst of c carries, then visits until the state is clean again."""
import sys, itertools
sys.path.insert(0, HERE)
exec(open(os.path.join(HERE, 'bfs.py')).read().split('from collections import deque')[0].replace('LMAX=int(sys.argv[1])','LMAX=12'))
import re
W={'0':'1000','1':'1001','2':'1011','0*':'0000','1*':'0001','2*':'0011'}
DEC={v:k for k,v in W.items()}
def clean(X):
    if X[:12] not in PH: return False
    ws=[DEC.get(X[k:k+4]) for k in range(12,len(X),4)]
    if None in ws: return False
    st=[i for i,w in enumerate(ws) if '*' in w]
    if len(st)>1: return False
    if st and (st[0]==0 or ws[st[0]-1]!='0'): return False
    return True
L=int(sys.argv[1]); CMAX=int(sys.argv[2]); NV=int(sys.argv[3])
from collections import Counter
res=Counter(); ex={}
tails=[]
for n in range(0,L+1):
    for ds in itertools.product('012',repeat=n):
        tails.append(list(ds))
        for i in range(1,n):
            if ds[i-1]=='0': t=list(ds); t[i]=t[i]+'*'; tails.append(t)
for p in PH:
  for tl in tails:
    X0=p+''.join(W[w] for w in tl)
    X=X0
    for c in range(1,CMAX+1):
        X=send(X,'A')
        if not isinstance(X,str) or X in ('HALT','LONG','ZERO') or X.startswith('RET'): res['burst '+str(X)]+=1; break
        Y=X; ok=False
        for v in range(NV):
            Y=send(Y,'E')
            if Y in ('HALT','LONG','ZERO') or Y.startswith('RET'): res['visit '+Y]+=1; ex.setdefault(Y,(X0,c,v)); break
            if v>=9 and clean(Y): ok=True; break
        else:
            res['not clean, c=%d'%min(c,5)]+=1; ex.setdefault('nc',(X0,c))
        if ok: res['ok']+=1
print(res); print(ex)
