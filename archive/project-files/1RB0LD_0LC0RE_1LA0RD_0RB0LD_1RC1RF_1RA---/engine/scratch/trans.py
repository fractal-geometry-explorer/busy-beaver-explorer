"""trans.py LI [B] [MAXT] [EVERY]: run pre-overflow tape LI (line LI of /tmp/w/preov.txt) past its overflow; print the right side
(from B+3) in triples each time the head is at B in state C (start of an engine cycle), plus the left-call/right-call
pattern. B defaults to settle_4.2e1397.txt's value."""
import sys
T={('A',0):(1,1,'B'),('A',1):(0,-1,'D'),('B',0):(0,-1,'C'),('B',1):(0,1,'E'),('C',0):(1,-1,'A'),('C',1):(0,1,'D'),
   ('D',0):(0,1,'B'),('D',1):(0,-1,'D'),('E',0):(1,1,'C'),('E',1):(1,1,'F'),('F',0):(1,1,'A'),('F',1):None}
li=int(sys.argv[1]); lines=open('/tmp/w/preov.txt').read().split('\n')
f=lines[li].split(); lo=int(f[2]); p=int(f[3]); s=f[4]; cells=f[6]
tape={lo+i:int(c) for i,c in enumerate(cells)}
B=int(sys.argv[2]) if len(sys.argv)>2 and sys.argv[2]!='-' else None
if B is None:
    for l in open(sys.argv[0].rsplit('/',2)[0]+'/../busy-beaver-explorer/holdouts/x','r') if False else []: pass
MAXT=int(sys.argv[3]) if len(sys.argv)>3 else 100000; EVERY=int(sys.argv[4]) if len(sys.argv)>4 else 1
t=0; ov=None; minp=lo; k=0
def rstr():
    hi=max(c for c,v in tape.items() if v) if any(tape.values()) else B
    w=''.join(str(tape.get(c,0)) for c in range(B+3,hi+1))
    return ' '.join(w[i:i+3] for i in range(0,len(w),3))
while t<MAXT:
    if p<minp:
        minp=p
        if ov is None and p<lo: ov=t; print('overflow at',t, 'head',p,s)
    if ov is not None and p==B and s=='C':
        k+=1
        if k%EVERY==0: print(f'{t-ov:8d} e={tape.get(B,0)}{tape.get(B+1,0)}{tape.get(B+2,0)} | {rstr()}')
    tr=T[(s,tape.get(p,0))]
    if tr is None: print('halt'); break
    tape[p]=tr[0]; p+=tr[1]; s=tr[2]; t+=1
