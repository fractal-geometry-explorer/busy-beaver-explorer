import sys
from tmplib import *
T=parse(Y if sys.argv[1]=='Y' else X); n=int(sys.argv[2]); k=0
tape={};h=0;q=0;hi=0;prev=None
for t in range(n):
    s=tape.get(h,0);r=T[(q,s)]
    if r is None: print("halt",t);break
    if h>hi: hi=h
    if prev==1 and r[1]==-1 and h>=hi-1 and h==max(tape)+ (0 if tape.get(h,0) else 0) or (prev==1 and r[1]==-1 and h>=max(tape)):
        lo=min(c for c in tape if tape[c]); 
        w=''.join(str(tape.get(c,0)) for c in range(lo,h+1))
        print(t,chr(65+q),w); k+=1
    prev=r[1]
    tape[h]=r[0];h+=r[1];q=r[2]
