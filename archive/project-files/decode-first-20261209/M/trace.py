import sys
from sim import T
def show(tape,p,s,lo,hi):
    out=''
    for i in range(lo,hi+1):
        if i==p: out+='['+s+']'
        out+=str(tape.get(i,0))
    return out
tape={};p=0;s='A';lo=hi=0
a,b=int(sys.argv[1]),int(sys.argv[2])
for t in range(b):
    c=tape.get(p,0);w,d,ns=T[(s,c)];tape[p]=w;p+=d;s=ns
    lo=min(lo,p);hi=max(hi,p)
    if t+1>=a: print(t+1,show(tape,p,s,-8,60))
