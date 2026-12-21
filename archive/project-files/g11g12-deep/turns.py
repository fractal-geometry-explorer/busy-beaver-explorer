import sys; from tm import *
m=sys.argv[1]; N=int(sys.argv[2]); K=int(sys.argv[3])
M=TM(m); T=M.T; tape=M.tape; h=M.h;q=0;t=0;pd=0;out=[]
while t<N+K:
    r=tape[h]; w,d,nq=T[(q,r)]
    if t>=N and d!=pd: out.append((t,h,'ABCDEF'[q],r))
    tape[h]=w; h+=d; q=nq; pd=d; t+=1
nz=[i for i in range(len(tape)) if tape[i]]; lo=min(nz)
print(' '.join(f"{h-lo}{s}{r}" for t,h,s,r in out))
