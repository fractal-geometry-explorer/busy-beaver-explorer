import sys
from sim import tm
def run(n,a,b):
    tape={};p=0;s='A';lo=hi=0;lastd=0
    for i in range(n):
        r=tape.get(p,0);tr=tm[(s,r)]
        if tr is None: print("HALT",i);return
        w,d,ns=tr;tape[p]=w
        if d!=lastd and a<=i<=b:
            out=''.join(('['+s+'>'+str(tape.get(x,0))+']') if x==p else str(tape.get(x,0)) for x in range(lo,hi+1))
            print(i,p,out)
        lastd=d
        p+=d;s=ns;lo=min(lo,p);hi=max(hi,p)
run(int(sys.argv[2]),int(sys.argv[1]),int(sys.argv[2]))
