import sys; sys.path.insert(0,'/home/user/eqv/rp')
from rpw import *
import rp
M='1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA'
T=rp.parse_tm(M)
def tape(s):
    # returns (cells dict, head pos, state) : head reads top of ahead stack; position 0 = first cell ahead
    left=[];
    for b,c in s.L: left.extend(list(b.t)*c)      # bottom..top = left-to-right
    right=[]
    for b,c in reversed(s.R): right.extend(list(b.t)*c)  # top..bottom = left-to-right
    cells={}
    for i,x in enumerate(left): cells[i-len(left)]=x
    for i,x in enumerate(right): cells[i]=x
    h=0 if s.d==1 else -1
    return cells,h,s.q
def norm(cells,h):
    ks=[k for k,v in cells.items() if v]
    if not ks: return ()
    return tuple(cells.get(k,0) for k in range(min(ks),max(ks)+1)), h-min(ks)
s=SimW(M)
orig=s.apply_rule
def wrapped(rule,L,R,limL,limR):
    if L is not s.L: return orig(rule,L,R,limL,limR)
    c0,h0,q0=tape(s); before=(dict(c0),h0,q0)
    ok=orig(rule,L,R,limL,limR)
    return ok
s.apply_rule=wrapped
# instead: check each step() against direct sim
import copy
for i in range(400):
    c0,h0,q0=tape(s); d0=s.d
    napp=s.napply
    if i%7==3: s.canon(s.L,0); s.canon(s.R,1)
    try: s.step()
    except rp.Halted as e: print('halt at',i,e.args[0][:1]); break
    c1,h1,q1=tape(s); target=(norm(c1,h1),q1)
    # direct sim from (c0,h0,q0) up to 10^5 steps looking for target
    cells=dict(c0); h=h0; q=q0; found=False
    for t in range(200000):
        if (norm(cells,h),q)==target: found=True; break
        tr=T[(q,cells.get(h,0))]
        if tr is None: break
        cells[h]=tr[0]; h+=tr[1]; q=tr[2]
    if not found:
        print('MISMATCH at macro',i,'rule applied' if s.napply>napp else 'basic'); break
else: print('ok 400')
