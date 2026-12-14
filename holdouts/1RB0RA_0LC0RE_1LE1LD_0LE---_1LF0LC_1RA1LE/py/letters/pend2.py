"""At a phase end of T45: for each letter boundary of W (letters at the last visit of the phase), the crossing
pairs after the last normal B/E pair, and the letter contents at the moment the C-cascade passes it."""
import sys, collections
from call import T
from parse import parse, fmt
S='ABCDEF'
t1=int(sys.argv[1]); t2=int(sys.argv[2])
tape=collections.defaultdict(int); pos=0; st=0
for t in range(t1):
    r=T[(st,tape[pos])]; tape[pos]=r[0]; pos+=r[1]; st=r[2]
hi=max(tape)
i=pos+1
while tape[i]==1: i+=1
w0=i+1
W=''.join(str(tape[k]) for k in range(w0,hi+1))
L,rest=parse(W)
bounds=[w0]; x=w0
for j,xx in L: x+=2*j+2; bounds.append(x)
bset=set(bounds)
logs={b:[] for b in bounds}
snaps={}
for t in range(t1,t2):
    r=T[(st,tape[pos])]
    if r is None: print('HALT'); break
    old=pos; tape[pos]=r[0]; pos+=r[1]; st=r[2]
    if r[1]==1 and pos in bset: logs[pos].append(('>'+S[st],t))
    if r[1]==-1 and old in bset:
        logs[old].append(('<'+S[st],t))
        if S[st]=='C' and old not in snaps:
            snaps[old]=''.join(str(tape[k]) for k in range(w0,hi+1))
print('W at last visit:', fmt(L), '|', rest)
for k,b in enumerate(bounds):
    lg=logs[b]; 
    # index of first non B/E
    f=next((i for i,(s,_) in enumerate(lg) if s not in ('>B','<E')), None)
    tail=[s for s,_ in lg[f:]] if f is not None else []
    tc=[tt for s,tt in lg if s=="<C"]
    print(k, b-w0, "normal pairs", (f or len(lg))//2, "C at", tc[:3], "then", " ".join(tail))
print('final W', ''.join(str(tape[k]) for k in range(w0,hi+1)))
