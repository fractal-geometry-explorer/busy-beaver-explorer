"""Number of times the head runs past the chain's original right end before the next full event (or a halt)."""
import os, sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py'))

from wordchain import ptab, Sim, tape_left, tape_right
M='1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---'
TR=ptab(M)
def outs(n,nw,w,maxsteps=10**9):
    s=Sim(TR,1<<20); s.load(tape_left(n,nw),tape_right(w))
    t,tr=s.t,s.tr; p,st=s.p,s.st; base=p; end=base+len(tape_right(w)); out=False; cnt=0; k=0
    while k<maxsteps:
        x=tr.get((st,t[p]))
        if x is None: return cnt,'halt',k
        t[p]=x[0]; p+=x[1]; st=x[2]; k+=1
        if p>=end and not out: out=True; cnt+=1
        if p<end-2: out=False
        if st==0 and t[p]==0 and t[p+1:p+5] in (b'\x00\x00\x01\x00', b'\x01\x00\x01\x00'):
            s.p,s.st=p,st; s.lo=min(s.lo,p); s.hi=max(s.hi,end+8)
            if s.full_event(): return cnt,'event',k
    return cnt,'limit',k
