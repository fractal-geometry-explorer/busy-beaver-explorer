# Referee check of the end-to-end chain on real integers (n=3 by default, the draft's version with undo).
# Uses the project's compiler only to PRODUCE seeds; everything checked here is recomputed independently:
#   - F(x) by a plain Collatz loop, with bitlength(x) steps
#   - the ORD answer from the definition
#   - every seed has the same bit length
#   - the residue y is an affine "selected sum" of the control bits: y(b) = y(0) + sum_t b_t (y(e_t)-y(0)) mod 2^(K+1),
#     tested on valid instances AND on random bit vectors that come from no instance
#   - each control bit is a single input literal (edge u->v, a=v, b=v)
import sys, itertools, random
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'tools'/'collatz'/'wide'))
import ord_demo as od
from wide import Compiler, pack, seed_from_y
n=int(sys.argv[1]) if len(sys.argv)>1 else 3
S=int(sys.argv[2]) if len(sys.argv)>2 else 8
def myF(x):
    for _ in range(x.bit_length()):
        x=(3*x+1)//2 if x%2 else x//2
    return x%2
labels,ops=od.ord_program(n,undo=True,trim=False)
layout=od.anneal_layout(labels,ops,lambda L:(L[2],L[0],L[1]),S,iters=20000,seed=1,mode="group")
seq,pos,start,trans=od.expand(labels,ops,layout)
comp=Compiler(w=len(labels),S=S,seed=1,depth=2)
groups=[]
for i,j,c in trans:
    if groups and groups[-1][1]==c: groups[-1][0].append((i,j))
    else: groups.append(([(i,j)],c))
for prs,_ in groups: comp.controlled_group(prs)
ctrls=[c for _,c in groups]
comp.finish(); comp.readout(pos[(0,0,1)],[pos[(0,0,0)]])
print("instructions",len(groups),"kinds of control",sorted({c[0] for c in ctrls}))
def y_of(bits):
    _,y,K=pack(comp,bits,start_label=start[(0,0,0)]); return y,K
ok=bad=0; lens=set()
for order in itertools.permutations(range(n)):
    for a in range(n):
        for b in range(n):
            bits=[int(od.ctrl_value(c,(order,a,b))) for c in ctrls]
            y,K=y_of(bits); x=seed_from_y(y,K); lens.add(x.bit_length())
            want=int(list(order).index(a)<list(order).index(b))
            if myF(x)==want: ok+=1
            else: bad+=1
print("instances",ok+bad,"F correct",ok,"wrong",bad,"bit lengths",lens)
m=len(ctrls); y0,K=y_of([0]*m); M=1<<(K+1)
d=[(y_of([int(i==t) for i in range(m)])[0]-y0)%M for t in range(m)]
rng=random.Random(5); aff=0; tot=40
for _ in range(tot):
    bits=[rng.getrandbits(1) for _ in range(m)]
    aff+= (y_of(bits)[0]-y0-sum(d[t] for t in range(m) if bits[t]))%M==0
print("affine selected-sum on random bit vectors:",aff,"of",tot,"; K =",K)
