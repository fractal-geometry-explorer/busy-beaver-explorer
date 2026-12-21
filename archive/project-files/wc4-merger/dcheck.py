"""Check on the exact digit model that Delta (drift.py) is unchanged by every plain sweep, for every neighbour pair."""
import sys; sys.path.insert(0,'/mnt/project-files/wc4-merger')
from trace import SP, D
from drift import analyse, PH
start=int(float(sys.argv[1])); N=int(float(sys.argv[2]))
last=None
for step,cells in D.direct_samples(SP,start): last=(step,cells)
a=SP.parse_cells(last[1]); st=(a[0],list(a[1]),a[2],a[3])
def full(s): return s[1]+[('S0',None)]  # last digit has no right neighbour; ignore
pairs=0; bad=0; plain=0
for i in range(N):
    r=SP.sweep(st); new=r[1]
    if len(new[1])==len(st[1]) and all(w in PH or w=='S' for w,_ in new[1]+st[1]):
        plain+=1
        A={x[0]:x[5] for x in analyse(st[1])}; B={x[0]:x[5] for x in analyse(new[1])}
        for k in A:
            if k in B:
                pairs+=1
                if A[k]!=B[k]: bad+=1
                if bad and bad<4 and A[k]!=B[k]: print('change',i,k,A[k],B[k],D.show(st)[:200])
    st=new
print(f'{plain} plain sweeps, {pairs} pair-sweeps, Delta changed in {bad}')
