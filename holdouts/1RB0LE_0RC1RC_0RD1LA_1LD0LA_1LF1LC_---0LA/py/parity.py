# Check that the parity invariant Inv of lean/Parity.lean is kept by DeepMind's next on every state with counters < 14.
# Check: the parity invariant I is preserved by DeepMind's next for every state with counters < R.
from dm_map import nxt
from itertools import product
def I(s):
    t=s[0]; v=s[1:]
    if t=='D1': return (v[0]+v[1])%2==1
    if t=='B': return (v[0]+v[1]+v[2])%2==0
    if t=='A_pos': return (v[0]+v[1]+v[2])%2==1
    if t=='A_zero': return (v[0]+v[1])%2==1
    if t=='D0': return v[0]%2==0 and v[1]%2==0 and v[2]!=0
    if t=='H': return v[0]%2==1 and v[1]%2==1
R=14; bad=0; halts=set()
for t,n in [('D1',3),('B',4),('A_pos',4),('A_zero',3),('D0',3),('H',3)]:
    for v in product(range(R),repeat=n):
        s=(t,)+v
        if not I(s): continue
        u=nxt(s)
        if u is None: halts.add((t,)+tuple(x if x<2 else 'n' for x in v[:2])); continue
        if not I(u):
            bad+=1; print("broken:",s,"->",u)
print("broken",bad); print("halting states satisfying I (first two counters):",sorted(halts,key=str))
print("start",I(('D0',0,0,4)))
