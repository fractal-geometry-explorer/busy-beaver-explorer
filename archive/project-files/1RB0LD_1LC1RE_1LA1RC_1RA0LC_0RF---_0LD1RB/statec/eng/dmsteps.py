from driver import *
from check_run import flat
c=CFGS[0]
SZ=1<<22; tape=bytearray(SZ); h=SZ//2; st=0; total=0
for j,cmd in enumerate(CHUNKS[0][:160]):
    c=exec_cmd(cmd,c)
    l,r,q,_=qk('R',c); L=flat(l); R=flat(r)
    n=0
    while True:
        if st==q and tape[h:h+len(R)]==R and bytes(tape[h-len(L):h][::-1])==L and not any(tape[h+len(R):]) and not any(tape[:h-len(L)]): break
        b=tape[h]; q2,w,d=QI[(st,b)]; tape[h]=w; h+=1 if d=='R' else -1; st=q2; n+=1
        if n>5*10**7: print('MISMATCH',j); raise SystemExit
    total+=n
    if j%20==0: print(j,total,size(c))
