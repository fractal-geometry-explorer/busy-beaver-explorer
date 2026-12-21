import sys, os, pickle
os.environ.setdefault('ZMAX','4'); os.environ.setdefault('ETAIL','1'); os.environ['ABS']='1'; os.environ['ABSC']='1'
sys.path.insert(0,'/mnt/project-files/counter-of-counters-89727/front')
import explore7 as X
from explore2 import NEST, key
rd, nest = pickle.load(open('/tmp/ck14/state.pkl','rb'))
# rebuild round-1 NEST: rerun round 1 then round 2
for rdn in (1,2):
    for _ in range(2):
        for k,(u,after) in NEST.items(): X.add_chain2('N%d'%abs(hash(k)), u, after)
    X.PARENT.clear()
    seen,bad,viol = X.explore(X.STARTS, 10**6)
    print('round', rdn, len(seen), len(bad), len(viol), flush=True)
vv = [v for v in viol if v[0] == 'reframe' and v[1][0] == 'SW' and v[1][1] == 1 and 'B1' in str(v[-1])]
v = min(vv, key=lambda v: len(str(v)))
print('VIOL', v)
w = v[1]; kk = (w[0], w[1], key(w[2]), w[3])
cands = [k for k in seen if k[0] == kk and k[1] == key(())]
print(len(cands)); k = cands[0]
for i in range(30):
    print(i, str(k)[:400])
    pr = X.PARENT.get(k)
    if pr is None: break
    print('   via move with u', str(pr[1])[:300])
    k = pr[0]
