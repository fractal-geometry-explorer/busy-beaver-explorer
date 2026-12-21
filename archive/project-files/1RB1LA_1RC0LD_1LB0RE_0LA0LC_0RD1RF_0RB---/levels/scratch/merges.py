import re, collections
from macro2 import run
from macro import fmt
seqs=collections.OrderedDict(); cur=None; prevr=None
def lg(r,s,g):
    global cur, prevr
    f=fmt(g)
    # wall region: last bare-cell cluster
    idx=None
    for i in range(len(g)-1,-1,-1):
        if g[i][0]=='c': idx=i; break
    if idx is None: return
    j=idx
    while j>0 and g[j-1][0]=='c': j-=1
    left=g[max(0,j-4):j]
    # merge-ish: the item left of the cell cluster is a tiny run (<=1) or another cell cluster within 2 items
    near = any(x[0]=='c' for x in left[-2:]) or (left and left[-1][0]=='t' and left[-1][1]<=2 and len(left)>1 and left[-2][0]=='c')
    if near:
        key=re.sub(r'\d+','#',fmt(g[max(0,j-4):idx+2]))
        if key not in seqs: seqs[key]=(r, fmt(g[max(0,j-5):idx+3]))
run(2e11, log=lg, wall=300)
for k,v in seqs.items(): print(v[0],'|',k,'|',v[1])
