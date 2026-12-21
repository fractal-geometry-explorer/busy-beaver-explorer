import sys; from tm import *
m=sys.argv[1]; N=int(sys.argv[2]); K=int(sys.argv[3]); P=int(sys.argv[4]); Q='ABCDEF'.index(sys.argv[5]); R=int(sys.argv[6]); a,b=int(sys.argv[7]),int(sys.argv[8]); pat=sys.argv[9] if len(sys.argv)>9 else None
M=TM(m); T=M.T; tape=M.tape; h=M.h;q=0;t=0
while t<N:
    r=tape[h]; w,d,q=T[(q,r)]; tape[h]=w; h+=d; t+=1
nz=[i for i in range(len(tape)) if tape[i]]; lo=min(nz)
n=0; last=t; tl=t
while n<K:
    r=tape[h]
    if h-lo==P and q==Q and r==R:
        s=''.join('.#'[tape[lo+i]] for i in range(a,b))
        if pat is None or s.endswith(pat) or s.startswith(pat):
            print(f"{t:10d} {t-last:7d} {s}"); n+=1; last=t
    w,d,q=T[(q,r)]; tape[h]=w; h+=d; t+=1
    if h<lo: lo=h; print('new lo',t)
