import sys
from sim import T
from rl import rle
tape={};p=0;s='A';lo=hi=0
a,b=int(sys.argv[1]),int(sys.argv[2]); st=sys.argv[3] if len(sys.argv)>3 else 'B'
for t in range(b):
    c=tape.get(p,0);w,dd,ns=T[(s,c)];tape[p]=w;p+=dd;s=ns
    lo=min(lo,p);hi=max(hi,p)
    if t+1>=a and s in st: print(t+1,p,rle(tape,p,s,lo,hi))
