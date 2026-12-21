"""Crossing log at the letter boundaries of W during a phase end of T45 (plain run)."""
import sys, collections
from call import T
from parse import parse
S='ABCDEF'
t1=int(sys.argv[1]); t2=int(sys.argv[2])
tape=collections.defaultdict(int); pos=0; st=0
for t in range(t1):
    r=T[(st,tape[pos])]; tape[pos]=r[0]; pos+=r[1]; st=r[2]
lo=min(tape); hi=max(tape)
cells=''.join(str(tape[i]) for i in range(lo,hi+1))
print('at',t1,S[st],pos-lo,cells)
# find W: after the block: cells from pos: 0 1^L 0 W
i=pos+1
while tape[i]==1: i+=1
w0=i+1
W=''.join(str(tape[k]) for k in range(w0,hi+1))
L,rest=parse(W)
bounds=[w0]; x=w0
for j,xx in L: x+=2*j+2; bounds.append(x)
print('letters',L,'rest',rest)
logs={b:[] for b in bounds}
for t in range(t1,t2):
    r=T[(st,tape[pos])]
    if r is None: print('HALT'); break
    old=pos; tape[pos]=r[0]; pos+=r[1]; st=r[2]
    if r[1]==1 and pos in logs: logs[pos].append('>'+S[st])
    if r[1]==-1 and old in logs: logs[old].append('<'+S[st])
for b in bounds:
    c=collections.Counter(zip(logs[b][::2],logs[b][1::2]))
    print(b-w0, len(logs[b]), dict(c), logs[b][-6:])
lo=min(tape); hi=max(tape)
print('end',S[st],pos-lo,''.join(str(tape[i]) for i in range(lo,hi+1)))
