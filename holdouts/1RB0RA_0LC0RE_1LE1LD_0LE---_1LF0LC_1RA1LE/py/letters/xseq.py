"""Crossing-sequence view of a phase end.  From the visit at t1 (a phase's last visit, block L) to t2 (next phase
start): at every letter boundary of W (letters at t1), the crossing sequence after the last normal B/E pair
(compressed), and each letter's content at t1 and at t2."""
import sys, collections
from call import T
from parse import parse, fmt
S='ABCDEF'
def run(t1,t2):
    tape=collections.defaultdict(int); pos=0; st=0
    for t in range(t1):
        r=T[(st,tape[pos])]; tape[pos]=r[0]; pos+=r[1]; st=r[2]
    hi=max(tape); i=pos+1
    while tape[i]==1: i+=1
    w0=i+1; W=''.join(str(tape[k]) for k in range(w0,hi+1)); L,rest=parse(W)
    bounds=[w0]; x=w0
    for j,_ in L: x+=2*j+2; bounds.append(x)
    bset=set(bounds); logs={b:[] for b in bounds}
    for t in range(t1,t2):
        r=T[(st,tape[pos])]; old=pos; tape[pos]=r[0]; pos+=r[1]; st=r[2]
        if r[1]==1 and pos in bset: logs[pos].append('>'+S[st])
        elif r[1]==-1 and old in bset: logs[old].append('<'+S[st])
    W2=''.join(str(tape[k]) for k in range(w0,max(tape)+1))
    res=[]
    for k,b in enumerate(bounds):
        lg=logs[b]; pairs=[lg[i]+lg[i+1] if i+1<len(lg) else lg[i] for i in range(0,len(lg),2)]
        f=next((i for i,p in enumerate(pairs) if p!='>B<E'), len(pairs))
        res.append((k,f,' '.join(pairs[f:])))
    return W,L,rest,bounds,res,W2,w0
if __name__=="__main__":
    t1,t2=int(sys.argv[1]),int(sys.argv[2])
    W,L,rest,bounds,res,W2,w0=run(t1,t2)
    for k,(kk,f,tr) in enumerate(res):
        c0=W[bounds[k]-w0:bounds[k+1]-w0] if k<len(L) else W[bounds[k]-w0:]
        c1=W2[bounds[k]-w0:bounds[k+1]-w0] if k<len(L) else W2[bounds[k]-w0:]
        print(f"{k:3d} {c0:>12s} -> {c1:<12s} normal {f:7d} | {tr}")
