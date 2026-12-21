# generic pass simulation for the 69-type regime: entries from the lead landing y and the previous pass P
import sys, os; sys.path.insert(0,'.')
from logs import L
from law import runs
Np=int(os.environ['NP']); R0=int(os.environ['R0']); R1=int(os.environ['R1']); ST=int(os.environ['ST'])
X=4**Np
def entries(k):
    lg=L[k-1]; idx=[i for i,e in enumerate(lg) if e[0]=='over' and e[1][0]==Np]
    if not idx: return None,None,None
    j=idx[0]-1
    while lg[j][0] in ('gap','inc'): j-=1
    return [X-lg[i][3][1] for i in idx], lg[j][0], lg[j][1][1]
prev=None
for k in range(R0,R1,ST):
    us,kd,y=entries(k)
    if us is None: print(k,'no pass'); prev=None; continue
    if prev is not None and kd in ('odd','even'):
        ws=list(prev)+([-2, -(X//4)-2] if kd=='odd' else [])
        e=4*y+(10 if kd=='odd' else 0)-3*ws[0]; out=[e]; why='list end'
        for w in ws[1:]:
            u=4*e-3*w
            if u<0: why='u<0 (round ends)'; break
            if u>X: why='u>X (no overflow)'; break
            if u>X-(2*Np+5): why='DANGER'; break
            out.append(u); e=u
        print(k,kd,'len',len(us),'pred',len(out),'OK' if out==us else 'DIFF', why)
    else: print(k,kd,'len',len(us),'(no prediction)')
    prev=us
