import sys
from tmplib import parse
def turns(M,n,side):
    T=parse(M); tape={};h=0;q=0;prev=None;out=[]
    for t in range(n):
        s=tape.get(h,0);r=T[(q,s)]
        if r is None: out.append((t,'HALT',''));break
        if side=='R' and prev==1 and r[1]==-1 and h>=max(tape):
            lo=min(c for c in tape if tape[c]); out.append((t,chr(65+q)+str(s),''.join(str(tape.get(c,0)) for c in range(lo,h+1))))
        prev=r[1]; tape[h]=r[0];h+=r[1];q=r[2]
    return out
A=turns(sys.argv[1],int(sys.argv[3]),'R'); B=turns(sys.argv[2],int(sys.argv[3]),'R')
for i in range(min(len(A),len(B),int(sys.argv[4]))):
    print(A[i][0],A[i][1],A[i][2]); print(B[i][0],B[i][1],B[i][2]); print()
