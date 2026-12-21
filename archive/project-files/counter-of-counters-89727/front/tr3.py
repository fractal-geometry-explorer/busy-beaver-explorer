import sys, os
os.environ.update(ZMAX='4', ETAIL='1', LAYER='1', ABS='1', ABSC='1', CHAINZ='1')
sys.path.insert(0,'/mnt/project-files/counter-of-counters-89727/front')
import explore7 as X
from explore2 import NEST, key
seen,bad,viol = X.explore(X.STARTS, 10**6)   # round 1 only: '00010' is frozen there
print('round1', len(seen), len(NEST))
target = (0,0,0,1,0)
ks = [k for k in seen if k[0] == ('OVF',) and k[1] == key(target)]
print('ovf frames', len(ks))
k = ks[0]
for i in range(40):
    print(i, str(k)[:300])
    pr = X.PARENT.get(k)
    if pr is None: break
    print('   via u', str(pr[1])[:200]); k = pr[0]
