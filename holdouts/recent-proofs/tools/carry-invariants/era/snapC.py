"""Tape around the event cell at the second return ('back' after the second pass past the chain end)."""
import os, sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py'))

from passes import T
from wordchain import tape_left, tape_right
def snap(n,nw,w,which=2,left=None,right=40):
    L=tape_left(n,nw); R=tape_right(w); tape={}
    for i,c in enumerate(L): tape[i-len(L)]=int(c)
    for i,c in enumerate(R): tape[i]=int(c)
    end=len(R); p=0; s=0; out=False; cnt=0; left=left or len(L)+2
    for k in range(10**7):
        bb=tape.get(p,0)
        if (s,bb) not in T: return None
        x=T[(s,bb)]; tape[p]=x[0]; p+=x[1]; s=x[2]
        if p>=end and not out: out=True
        if out and p==0 and x[1]<0:
            cnt+=1; out=False
            if cnt==which: return 'ABCDEF'[s], ''.join(str(tape.get(i,0)) for i in range(-left,0))+'|'+''.join(str(tape.get(i,0)) for i in range(0,right))
    return None
if __name__=='__main__':
    import sys
    print(snap(int(sys.argv[1]),int(sys.argv[2]),eval(sys.argv[3])))
