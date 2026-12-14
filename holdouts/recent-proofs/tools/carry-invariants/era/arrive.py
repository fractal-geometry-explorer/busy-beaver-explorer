import sys
import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py'))
from wordchain import tape_left,tape_right
def arrival(M,n,nw,words,limit=3*10**6):
    """state of the wave when it first comes back to the event cell (cell 0) after the carry has left the chain's
    original right end; and the outcome ('halt' or None)"""
    T={}
    for s,row in enumerate(M.split('_')):
        for b in (0,1):
            t=row[3*b:3*b+3]
            if t[2]!='-': T[(s,b)]=(int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    L=tape_left(n,nw); R=tape_right(words); tape={}
    for i,c in enumerate(L): tape[i-len(L)]=int(c)
    for i,c in enumerate(R): tape[i]=int(c)
    end=len(R); p=0; s=0; past=False; arr=None
    for k in range(limit):
        b=tape.get(p,0)
        if (s,b) not in T: return arr,'halt'
        w,d,ns=T[(s,b)]; tape[p]=w; p+=d; s=ns
        if p>=end: past=True
        if past and arr is None and p==0: arr='ABCDEF'[s]
        if arr is not None and k>0 and p>3: return arr,None
    return arr,None
