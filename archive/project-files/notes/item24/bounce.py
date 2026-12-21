import sys,re
from sim import tm
def rle(s):
    # compress runs of '10' as a^k
    return re.sub(r'(10){3,}',lambda m:' a^%d '%(len(m.group(0))//2),s)
def run(n,a,b):
    tape={};p=0;s='A';lo=hi=0;lastd=0
    for i in range(n):
        r=tape.get(p,0);tr=tm[(s,r)]
        if tr is None: print("HALT",i);return
        w,d,ns=tr
        if s=='B' and r==0 and a<=i<=b:
            out=''.join(('['+s+'>'+str(tape.get(x,0))+']') if x==p else str(tape.get(x,0)) for x in range(lo,hi+1))
            print(i,p,lo,rle(out))
        tape[p]=w
        p+=d;s=ns;lo=min(lo,p);hi=max(hi,p)
run(int(sys.argv[2]),int(sys.argv[1]),int(sys.argv[2]))
