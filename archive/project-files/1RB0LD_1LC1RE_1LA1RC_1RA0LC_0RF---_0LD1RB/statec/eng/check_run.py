# check a driver run against raw simulation (small counts only)
from driver import *
import sys
def flat(xs):
    out=bytearray()
    for w,n in xs: out.extend(bytes(w)*n)
    return bytes(out).rstrip(b'\x00')
def check(c0, ncmds, raw_limit=5*10**7):
    SZ=1<<22; tape=bytearray(SZ); h=SZ//2
    l,r,q,_=qk('R',c0); L=flat(l); R=flat(r)
    tape[h:h+len(R)]=R
    for i,b in enumerate(L): tape[h-1-i]=b
    st=q; c=c0; total=0
    for j in range(ncmds):
        res,cm,c2=drive(c,maxcmds=1)
        if not cm: print('stop',res); return
        l,r,q,_=qk('R',c2); L=flat(l); R=flat(r)
        n=0
        while True:
            if st==q and tape[h:h+len(R)]==R and bytes(tape[h-len(L):h][::-1])==L and not any(tape[h+len(R):h+len(R)+64]) and not any(tape[h-len(L)-64:h-len(L)]):
                # full check of zeros beyond
                if not any(tape[h+len(R):]) and not any(tape[:h-len(L)]): break
            b=tape[h]; tr=QI[(st,b)]
            if tr is None: print('HALT raw'); return
            q2,w,d=tr; tape[h]=w; h+=1 if d=='R' else -1; st=q2; n+=1
            if n>raw_limit: print("MISMATCH at cmd",j,cm); return c
        total+=n; c=c2
    print("ok",ncmds,"raw steps",total)
if __name__=="__main__":
    check(CFGS[0], int(sys.argv[1]))
