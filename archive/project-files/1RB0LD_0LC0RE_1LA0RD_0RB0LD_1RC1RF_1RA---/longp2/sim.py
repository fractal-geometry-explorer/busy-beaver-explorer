import re
T={('A',0):(1,1,'B'),('A',1):(0,-1,'D'),('B',0):(0,-1,'C'),('B',1):(0,1,'E'),('C',0):(1,-1,'A'),('C',1):(0,1,'D'),
   ('D',0):(0,1,'B'),('D',1):(0,-1,'D'),('E',0):(1,1,'C'),('E',1):(1,1,'F'),('F',0):(1,1,'A'),('F',1):None}
def excursion(left, right='111', maxsteps=10**6):
    """left: string of cells left of a (nearest last). Start: C at a reading 0 (a,a+1.. = 0+right[1:])."""
    tape={}
    n=len(left)
    for i,ch in enumerate(left): tape[i-n]=int(ch)
    tape[0]=0
    for i,ch in enumerate(right[1:]): tape[i+1]=int(ch)
    p=0; s='C'; t=0; mn=0
    while t<maxsteps:
        r=tape.get(p,0)
        if p==0 and t>0: return s,t,mn,tape
        tr=T[(s,r)]
        if tr is None: return 'HALT',t,mn,tape
        tape[p]=tr[0]; p+=tr[1]; s=tr[2]; t+=1; mn=min(mn,p)
    return 'TIMEOUT',t,mn,tape
