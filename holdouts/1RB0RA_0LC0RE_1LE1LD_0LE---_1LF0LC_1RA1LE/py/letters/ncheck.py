"""Count the normal B-calls into W (from the visit at t1, block L, to the first C-return at W's front boundary)
and compare with N(W) of the gear model."""
import sys, collections
from call import T
from cap import N
S='ABCDEF'
t1=int(sys.argv[1])
tape=collections.defaultdict(int); pos=0; st=0
for t in range(t1):
    r=T[(st,tape[pos])]; tape[pos]=r[0]; pos+=r[1]; st=r[2]
hi=max(tape); i=pos+1
while tape[i]==1: i+=1
w0=i+1; W=''.join(str(tape[k]) for k in range(w0,hi+1))
n=0; t=t1
while True:
    r=T[(st,tape[pos])]; old=pos; tape[pos]=r[0]; pos+=r[1]; st=r[2]; t+=1
    if r[1]==-1 and old==w0:
        if S[st]=='E': n+=1
        else: break
print('t1',t1,'N(W)',N(W),'normal B-calls before the C',n,'C at',t)
