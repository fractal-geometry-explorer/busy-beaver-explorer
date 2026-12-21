import re
from sim import T
def run_cross(left,right,bounds,maxsteps=10**6):
    n=len(left); tape={i-n:int(c) for i,c in enumerate(left)}; tape[0]=0
    for i,c in enumerate(right[1:]): tape[i+1]=int(c)
    p=0;s='C';t=0; cs={b:[] for b in bounds}
    while t<maxsteps:
        if t>0 and p==0: return s,cs
        r=tape.get(p,0); tr=T[(s,r)]
        if tr is None: return 'HALT',cs
        tape[p]=tr[0]; q=p+tr[1]
        for b in bounds:  # boundary b = between cell b-1 and b
            if p==b and q==b-1: cs[b].append('L'+tr[2])
            if p==b-1 and q==b: cs[b].append('R'+tr[2])
        p=q;s=tr[2];t+=1
    return 'TO',cs
if __name__=='__main__':
    from collections import Counter
    L=open('p2lines.txt').read().split('\n')
    C=Counter()
    for i in range(0,len(L),2):
        m=re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)',L[i])
        t,a,lo,left,right=m.groups()
        if left.endswith('001'): continue
        s,cs=run_cross(left,right,[-3,-4,-8,-12])
        C[(s,)+tuple(' '.join(cs[b]) for b in [-3,-4,-8,-12])]+=1
    for k,v in C.most_common(): print(v,k)
