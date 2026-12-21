import sys; from tm import *
# print cells [a,b) relative to lo at every tick-start (P,Q,R) whose cells [c1,c2) equal pattern
m=sys.argv[1]; N=int(sys.argv[2]); K=int(sys.argv[3]); P=int(sys.argv[4]); Q='ABCDEF'.index(sys.argv[5]); R=int(sys.argv[6]); a,b=int(sys.argv[7]),int(sys.argv[8]); c1,c2=int(sys.argv[9]),int(sys.argv[10]); pat=sys.argv[11]
M=TM(m); T=M.T; tape=M.tape; h=M.h;q=0;t=0
while t<N:
    r=tape[h]; w,d,q=T[(q,r)]; tape[h]=w; h+=d; t+=1
nz=[i for i in range(len(tape)) if tape[i]]; lo=min(nz)
n=0; last=t; ticks=0
while n<K:
    r=tape[h]
    if h-lo==P and q==Q and r==R:
        ticks+=1
        if ''.join('.#'[tape[lo+i]] for i in range(c1,c2))==pat:
            print(f"{t:10d} {ticks:6d} {t-last:7d} {''.join('.#'[tape[lo+i]] for i in range(a,b))}"); n+=1; last=t; ticks=0
    w,d,q=T[(q,r)]; tape[h]=w; h+=d; t+=1
    if h<lo: lo=h; print('new lo',t); break
