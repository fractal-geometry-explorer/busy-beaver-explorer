import sys; from tm import *; from collections import Counter
m=sys.argv[1]; N=int(sys.argv[2]); W=int(sys.argv[3])
M=TM(m); cnt=Counter()
T=M.T; tape=M.tape
h=M.h;q=0;t=0
while t<N:
    r=tape[h]
    if t>N-W and q==0 and r==0: cnt[h]+=1
    w,d,q=T[(q,r)]; tape[h]=w; h+=d; t+=1
nz=[i for i in range(len(tape)) if tape[i]]
lo=min(nz)
print('lo',lo,'hi',max(nz),'head',h)
for p,c in cnt.most_common(8): print(p-lo,c)
