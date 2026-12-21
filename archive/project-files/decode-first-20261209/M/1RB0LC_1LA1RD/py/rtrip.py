from trip import *
import sys
step=int(sys.argv[1])
h,s,tape=load(step)
tape=tape+[0,0]
L=len(tape)
starts=[p for p in range(1,L) if tape[p-1]==0 and tape[p]==0]
orig=tape[:]
first={}
n=0
# run until head reaches new right end
while True:
    b=tape[h]; a,d,s2=T[(s,b)]; tape[h]=a; h+=d; s=s2; n+=1
    if h>=len(tape)-1: break
    if h in starts and h not in first: first[h]=(S[s],n)
print('steps',n)
sts=sorted(first)
rows=[]
for i,p in enumerate(sts[:-1]):
    q=sts[i+1]
    rows.append((first[p][0], ''.join(map(str,orig[p:q])), ''.join(map(str,tape[p:q])), first[q][0]))
from collections import Counter
c=Counter(rows)
for r,k in sorted(c.items(),key=lambda x:-x[1]): print(k,*r)
print('--- with next token length')
c2=Counter()
for i,p in enumerate(sts[:-2]):
    q=sts[i+1]; r=sts[i+2]
    c2[(len(orig[p:q])//2, ''.join(map(str,tape[q-1:q])), len(orig[q:r])//2)]+=1
for r,k in sorted(c2.items()): print(k,r)
