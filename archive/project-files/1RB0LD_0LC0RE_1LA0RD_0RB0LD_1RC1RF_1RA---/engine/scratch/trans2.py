"""trans2.py LI X0 MAXT: after LI's overflow, print the tape right of cell X0 (tokenised: X=1010, T 0=010 1=110 2=100, other
cells in brackets) each time the head steps right across X0 (a call into the right side), with the entry state, and when it returns."""
import sys
T={('A',0):(1,1,'B'),('A',1):(0,-1,'D'),('B',0):(0,-1,'C'),('B',1):(0,1,'E'),('C',0):(1,-1,'A'),('C',1):(0,1,'D'),
   ('D',0):(0,1,'B'),('D',1):(0,-1,'D'),('E',0):(1,1,'C'),('E',1):(1,1,'F'),('F',0):(1,1,'A'),('F',1):None}
li=int(sys.argv[1]); X0=int(sys.argv[2]); MAXT=int(sys.argv[3])
f=open('/tmp/w/preov.txt').read().split('\n')[li].split(); lo=int(f[2]); p=int(f[3]); s=f[4]; cells=f[6]
tape=[0]*(len(cells)+4000); OFF=1000
for i,c in enumerate(cells): tape[OFF+lo+i]=int(c)
p+=OFF; X=X0+OFF; LO=lo+OFF
def tok(a):
    hi=max(i for i,v in enumerate(tape) if v); w=''.join(map(str,tape[a:hi+1])); out=[]; i=0
    D={'010':'0','110':'1','100':'2'}
    while i<len(w):
        if w[i:i+4]=='1010': out.append('X'); i+=4
        elif w[i:i+3] in D: out.append(D[w[i:i+3]]); i+=3
        else: out.append('['+w[i]+']'); i+=1
    return ''.join(out)
t=0; ov=None; inside=False; calls=0
while t<MAXT:
    if ov is None and p<LO: ov=t; print('overflow at',t)
    tr=T[(s,tape[p])]
    if tr is None: print('halt'); break
    tape[p]=tr[0]; np_=p+tr[1]; s=tr[2]; t+=1
    if ov is not None:
        if p==X and np_==X+1:
            calls+=1; print(f'{t-ov:7d} call {s} | {tok(X+1)}')
        if p==X+1 and np_==X: print(f'{t-ov:7d}  ret {s} | {tok(X+1)}')
    p=np_
