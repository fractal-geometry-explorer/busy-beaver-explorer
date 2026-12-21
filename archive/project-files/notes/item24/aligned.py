import sys
from sim import tm
def run(n,a,b,L,R,filt):
    tape={};p=0;s='A'
    for i in range(n):
        r=tape.get(p,0);tr=tm[(s,r)]
        if tr is None: print("HALT",i);return
        w,d,ns=tr
        if (s,r) in filt and a<=i<=b:
            out=''.join((s.lower() if tape.get(x,0)==0 else s) if x==p else '.#'[tape.get(x,0)] for x in range(L,R+1))
            print('%7d %4d %s'%(i,p,out))
        tape[p]=w
        p+=d;s=ns
a,b,L,R=map(int,sys.argv[1:5]); f=[(x[0],int(x[1])) for x in sys.argv[5].split(',')]
run(b+1,a,b,L,R,f)
