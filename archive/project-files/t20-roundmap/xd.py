import sys, random
sys.path.insert(0,'.')
from qweight import *
random.seed(int(sys.argv[1])); B={}
def orbit_starts():
    for it in range(int(sys.argv[2])):
        k=random.randint(1,30)
        yield nxt('V'*random.randint(1,8)+''.join(c if c=='V' else random.choice('KQ') for c in random_dyck(k)))
for u in orbit_starts():
    if u is None: continue
    for r in range(10):
        nu=nxt(u)
        if nu is None: break
        wq,wk,p=weights(u); X=float(wk+p)
        try: _,G,d=round_data(nu); d=float(d)
        except AssertionError: d=9
        b=min(int(-__import__('math').log2(X)) if X>0 else 40,40)
        B[b]=max(B.get(b,0),d)
        u=nu
        if len(u)>2500: break
for b in sorted(B): print("X ~ 2^-%d : max delta_end of the next round %.4f"%(b,B[b]))
