"""Inside one change of era: every time the head crosses the chain's original right end going right ('out') and
comes back to the event cell ('back'), record the state at the event cell. Also the full-event boundary."""
import os, sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py'))

import sys
from wordchain import tape_left, tape_right, ptab
M='1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---'
T=ptab(M)
def passes(n,nw,w,limit=10**7):
    L=tape_left(n,nw); R=tape_right(w); tape={}
    for i,c in enumerate(L): tape[i-len(L)]=int(c)
    for i,c in enumerate(R): tape[i]=int(c)
    end=len(R); p=0; s=0; out=False; seq=[]; lo=-len(L); minp=0
    for k in range(limit):
        bb=tape.get(p,0)
        if (s,bb) not in T: return seq+['HALT@%d'%(p)],k
        x=T[(s,bb)]; tape[p]=x[0]; p+=x[1]; s=x[2]
        if p>=end and not out: out=True; seq.append('out')
        if out and p==0 and x[1]<0: seq.append('back:'+'ABCDEF'[s]); out=False
        if p<lo-1: seq.append('Nend'); lo=p
        if s==0 and tape.get(p,0)==0 and k>5 and len(seq)>40: break
    return seq,k
if __name__=='__main__':
    seq,k=passes(int(sys.argv[1]),int(sys.argv[2]),eval(sys.argv[3]))
    print(' '.join(seq[:40]),k)
