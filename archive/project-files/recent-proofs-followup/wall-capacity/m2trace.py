import sys
from itertools import groupby
T={('A',0):(1,1,'B'),('A',1):(1,1,'A'),('B',0):(1,-1,'C'),('B',1):(0,1,'B'),('C',0):(1,-1,'D'),('C',1):(0,-1,'B'),
   ('D',0):(1,1,'A'),('D',1):(0,-1,'E'),('E',1):(1,-1,'F'),('F',0):(1,-1,'B'),('F',1):(0,-1,'A')}
def rle(P): return ' '.join(f"{k}{len(list(g))}" for k,g in groupby(P))
def run(P,z,verbose=True):
    tape={}
    for i,c in enumerate(P): tape[i]=int(c)
    n=len(P); h=n+z; q='B'; steps=0; inside=False; events=[]
    while True:
        s=tape.get(h,0)
        if (q,s) not in T: return 'HALT',events
        w,d,q2=T[(q,s)]; tape[h]=w; h+=d; q=q2; steps+=1
        if h<n and not inside: inside=True; events.append(('in',q,steps))
        if h>=n and inside: inside=False; events.append(('out',q,steps))
        if q=='B' and tape.get(h,0)==0 and all(tape.get(h-1-j,0)==0 for j in range(7)) and h>=max(tape)+1 and steps>10:
            lo=min(tape); hi=max(k for k,v in tape.items() if v==1)
            Pn=''.join(str(tape.get(i,0)) for i in range(lo,hi+1))
            return Pn,events
P=sys.argv[1]
for res in (1,3):
    base=4*len(P)+40; zs=base+res-(base%4)
    Pn,ev=run(P,zs)
    print(res, rle(P),'->',rle(Pn) if Pn!='HALT' else Pn, [(e[0],e[1]) for e in ev])
