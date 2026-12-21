import sys, itertools
sys.path.insert(0,'.')
from qweight import *
L=int(sys.argv[1]); imgs={}
for k in range(1,L+1):
    for t in itertools.product('VKQ',repeat=k):
        u=''.join(t)
        if not is_dyck_prefix(u): continue
        v=nxt(u)
        if v is not None: imgs.setdefault(v,u)
mx={}; arg={}
for v in imgs:
    a=lead(v)
    try: _,G,d=round_data(v); d=float(d)
    except AssertionError: d=9.0
    if d>mx.get(a,-1): mx[a]=d; arg[a]=(imgs[v],v)
for a in sorted(mx): print("a",a,"max delta_end %.4f"%mx[a], arg[a])
