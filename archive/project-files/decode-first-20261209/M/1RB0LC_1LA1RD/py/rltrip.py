from trip import *
from collections import Counter
import sys
step=int(sys.argv[1])
h,s,tape=load(step)
pad=50
tape=[0]*pad+tape+[0]*pad; h+=pad
L=len(tape)
orig=tape[:]
starts=[p for p in range(1,L) if tape[p-1]==0 and tape[p]==0 and p>pad]
n=0;firstR={}
while True:
    b=tape[h]; a,d,s2=T[(s,b)]; tape[h]=a; h+=d; s=s2; n+=1
    if h>=L-pad: break
    if h in starts and h not in firstR: firstR[h]=(S[s],n)
mid=tape[:]; nR=n
firstL={}
ends=set(p-1 for p in starts)
while True:
    b=tape[h]; a,d,s2=T[(s,b)]; tape[h]=a; h+=d; s=s2; n+=1
    if h<pad-1 or (h<=min(starts)+0 and False): break
    if h in ends and h not in firstL: firstL[h]=(S[s],n)
    if n>10**6: break
print('right steps',nR,'left steps',n-nR, 'final state',S[s],'head',h-pad)
sts=sorted(set(firstR)&set(p+1 for p in firstL))
rows=Counter()
for i,p in enumerate(sts[:-1]):
    q=sts[i+1]
    rows[(firstL[q-1][0] if q-1 in firstL else '?', ''.join(map(str,orig[p:q])),''.join(map(str,mid[p:q])),''.join(map(str,tape[p:q])), firstL[p-1][0] if p-1 in firstL else '?')]+=1
for r,k in sorted(rows.items(),key=lambda x:-x[1]): print(k,*r)
