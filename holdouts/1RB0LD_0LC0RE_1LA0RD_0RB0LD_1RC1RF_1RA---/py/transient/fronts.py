"""The out-of-step cell (slip) on the right after each overflow, and the long P2s.
usage: PREOV=preov.txt python3 fronts.py FIRST LAST TRANSIENT_OUT   (TRANSIENT_OUT: output of c/transient.c)
At every C-visit of the engine (position from c/transient.c) until the transient ends: where the right counter
stops parsing (the slip, relative to the engine) and the cells there, each time it changes; then the long P2s
(time after the overflow, cell relative to the engine)."""
import sys,re,collections
from sim import *
from parse import *
lset={}
for i,line in enumerate(open(sys.argv[3])):
    d=dict(re.findall(r'(\w+)=([+-]?\d+)',line)); lset[int(line.split()[0])]=(int(d['lset']),int(d['B0'])+int(d['B']))
i0,i1=int(sys.argv[1]),int(sys.argv[2])
for li in range(i0,i1):
    if li not in lset or lset[li][0]<0: continue
    ls,B=lset[li]
    tape,p,s,lo,hi=load(li); mx=hi
    t=0; ov=None; hist=[]; lastf=None; lps=[]
    while True:
        c=tape.get(p,0); tr=T[(s,c)]
        if ov is not None and s=='C' and c==0 and tape.get(p+1,0) and tape.get(p+2,0) and tape.get(p-1,0) and not tape.get(p-2,0) and tape.get(p-3,0): lps.append((t-ov,p-B))
        if tr[0]: tape[p]=1
        else: tape.pop(p,None)
        p+=tr[1]; s=tr[2]; t+=1; mx=max(mx,p)
        if ov is None and p<lo: ov=t
        if ov is not None and s=='C' and p==B:
            rr,ri=rparse(tape,B+3,mx)
            f=ri-B if rr>1 else None
            if f!=lastf:
                hist.append((t-ov,f, s_of(tape,ri-4,ri+7) if f else '')); lastf=f
        if ov is not None and t-ov>=ls: break
    print(li,'lset',ls,'fronts',' '.join(f'{a}:{b}:{c}' for a,b,c in hist),'LP2',lps)
