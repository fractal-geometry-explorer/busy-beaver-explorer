import sys; sys.path.insert(0,'/home/user/eqv/rp')
from rpr import *
import rp
M=sys.argv[1]; N=int(sys.argv[2])
T=rp.parse_tm(M)
def cells_of(b):
    if isinstance(b,Region):
        out=[]
        for x,c in b.ents: out.extend(cells_of(x)*c)
        return out
    return list(b.t)
def tape(s):
    left=[]
    for b,c in s.L: left.extend(cells_of(b)*c)
    right=[]
    for b,c in reversed(s.R): right.extend(cells_of(b)*c)
    cells={}
    for i,x in enumerate(left): cells[i-len(left)]=x
    for i,x in enumerate(right): cells[i]=x
    return cells,(0 if s.d==1 else -1),s.q
def norm(cells,h):
    ks=[k for k,v in cells.items() if v]
    if not ks: return ()
    return tuple(cells.get(k,0) for k in range(min(ks),max(ks)+1)), h-min(ks)
s=SimR(M); s.K=6; s.G=3
for i in range(N):
    if i%5==2: s.canon(s.L,0); s.canon(s.R,1)
    c0,h0,q0=tape(s)
    try: s.step()
    except rp.Halted as e: print('halt at',i,e.args[0][0]); break
    c1,h1,q1=tape(s); target=(norm(c1,h1),q1)
    cells=dict(c0); h=h0; q=q0; found=False
    for t in range(int(float(sys.argv[3])) if len(sys.argv)>3 else 400000):
        if (norm(cells,h),q)==target: found=True; break
        tr=T[(q,cells.get(h,0))]
        if tr is None: break
        cells[h]=tr[0]; h+=tr[1]; q=tr[2]
    if not found: print('MISMATCH at',i); break
else: print('ok',N)
import rpr; print('regions',len(rpr._rtab))
