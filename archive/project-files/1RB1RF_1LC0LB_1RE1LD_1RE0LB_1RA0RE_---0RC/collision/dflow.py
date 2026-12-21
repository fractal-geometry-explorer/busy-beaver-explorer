import sys, itertools
sys.path.insert(0,'/tmp/col')
from scaled import sendS, show, Halt
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
DA={0:'1000',1:'1001',2:'1011'}
STDP={}
for k,(c,d) in CYC.items():
    for i,x in enumerate(c): STDP[x]=(k,i)
def benign(X):
    for x,(k,i) in STDP.items():
        if X==x: return (k,i,'clean')
        if X.startswith(x+'1001'*3): return (k,i,'defect')
    return None
def eflow(X, N=3000):
    m=10**9; seen={}
    for j in range(N):
        b=benign(X)
        if b: return ('ok',b,j)
        if X in seen: return ('cyc',show(X,0),j-seen[X])
        seen[X]=j
        try: X,m,st=sendS(X,m,'E')
        except (Halt,AssertionError) as h: return ('BAD',show(X,0),repr(h)[:50])
    return ('open',show(X,0)[:80])
from collections import Counter
res=Counter(); ex={}
SAT3='110011001101'
for L in range(0,7):
    for D in itertools.product(range(3),repeat=L):
        X=SAT3+''.join(DA[d] for d in D)
        r=eflow(X)
        key=r[0] if r[0]!='ok' else 'ok'
        res[key]+=1
        if key!='ok' and key not in ex: ex[key]=(D,r)
        if key=='ok': res[('ok',r[1][0])]+=1
print(res); print(ex)
