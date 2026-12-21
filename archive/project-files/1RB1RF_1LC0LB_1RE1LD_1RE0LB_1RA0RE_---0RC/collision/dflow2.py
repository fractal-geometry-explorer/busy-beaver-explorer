import sys, itertools
sys.path.insert(0,'/tmp/col')
exec(open('/tmp/col/dflow.py').read().split('from collections import Counter')[0])
from collections import Counter
def eflow2(X,N=3000):
    m=10**9; seen={}
    for j in range(N):
        while X.startswith('0110'): X=X[4:]
        b=benign(X)
        if b: return ('ok',b,j)
        if X in seen: return ('cyc',show(X,0),j-seen[X])
        seen[X]=j
        try: X,m,st=sendS(X,m,'E')
        except (Halt,AssertionError) as h: return ('BAD',show(X,0),repr(h)[:50])
    return ('open',show(X,0)[:80])
res=Counter(); ex={}
SAT3='110011001101'
for L in range(0,7):
    for D in itertools.product(range(3),repeat=L):
        X='11100010'+SAT3+''.join(DA[d] for d in D)
        r=eflow2(X)
        key=r[0] if r[0]!='ok' else ('ok',r[1][0],r[1][2])
        res[key]+=1
        if r[0]!='ok' and r[0] not in ex: ex[r[0]]=(D,r)
print(res); print(ex)
