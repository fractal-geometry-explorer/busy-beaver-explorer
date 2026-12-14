"""How long after an overflow's cascade the long P2 comes (README "The overflow resets the top run"; computed).
For each overflow of results/transient_5.4e279.txt with a long P2: start at the engine (head in C on an engine word,
chain to the left end, right counter to its end), run through the overflow until the head is back at the engine
cell ('back'), then to the long P2. usage: PREOV=preov_5.4e279.txt python3 lp2_after.py"""
import sys,collections,os
sys.path.insert(0,'.')

from sim import *
from parse import *
def run(tape,p,s,n):
    for _ in range(n):
        c=tape.get(p,0); tr=T[(s,c)]
        if tr[0]: tape[p]=1
        else: tape.pop(p,None)
        p+=tr[1]; s=tr[2]
    return p,s
def find_start(li):
    tape,p,s,lo,hi=load(li)
    t=0; cand=None; lo0=lo; p0=p
    while True:
        c=tape.get(p,0)
        if s=='C' and abs(p-p0)<150 and tape.get(p-1,0)==1 and (c,tape.get(p+1,0),tape.get(p+2,0)) in ((0,1,0),(1,1,0),(0,0,0),(1,0,0)):
            r,_=wf_tokens(tape,lo0,p-2,0)
            hi0=max(tape) if tape else p
            rr,_i=rparse(tape,p+3,hi0)
            if r<=4 and rr<=1: return (t,p)
        tr=T[(s,c)]
        if tr[0]: tape[p]=1
        else: tape.pop(p,None)
        p+=tr[1]; s=tr[2]; t+=1
        if p<lo0: return cand
lis=[int(l.split()[0]) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'results','transient_5.4e279.txt')) if 'LP2@' in l]
gaps=[]
for li in lis:
    cand=find_start(li)
    if cand is None: print(li,'no engine start found'); continue
    tape,p,s,lo,hi=load(li); p,s=run(tape,p,s,cand[0]); B0=p
    t=0; ov=None; back=None; lp2=None
    while t<400000:
        c=tape.get(p,0); tr=T[(s,c)]
        if back is not None and s=='C' and c==0 and tape.get(p+1,0) and tape.get(p+2,0) and tape.get(p-1,0) and not tape.get(p-2,0) and tape.get(p-3,0):
            lp2=t; break
        if tr[0]: tape[p]=1
        else: tape.pop(p,None)
        p+=tr[1]; s=tr[2]; t+=1
        if p<lo: lo=p; ov=ov or t
        if ov is not None and back is None and p==B0: back=t
    gaps.append(lp2-back)
    print(li,'overflow at',ov,'back at engine',back,'long P2 at',lp2,'steps after back',lp2-back)
print('long P2s: %d; steps from the cascade back at the engine to the long P2: %d to %d'%(len(gaps),min(gaps),max(gaps)))
