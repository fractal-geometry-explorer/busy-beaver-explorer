import sys,os
os.environ['KE']='4'
sys.argv=['x','0']
from sea2 import Sea, fmt, S
from dbg2 import P, F
sea=Sea(0)
y=P('S 3_2 1 3_0 1$'); sea.G(y); sea.solve()
for g1 in sorted(sea.memo[y],key=F):
    sea.G(g1); sea.solve()
    bad=[g for g in sea.memo[g1] if len(g)>1 and g[1]==(3,0)]
    if bad: print(F(g1),' -> ',[F(b) for b in bad][:4])
