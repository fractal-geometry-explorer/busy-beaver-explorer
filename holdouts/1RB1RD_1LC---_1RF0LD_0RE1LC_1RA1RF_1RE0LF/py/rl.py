import sys
from sim import T
def rle(tape,p,s,lo,hi):
    out=[];i=lo
    cells=[tape.get(j,0) for j in range(lo,hi+1)]
    # print run-length of 1s separated by 0s, head marked
    res='';run=0
    for j in range(lo,hi+1):
        if j==p:
            if run: res+=str(run); run=0
            res+='['+s+']'
        c=tape.get(j,0)
        if c==1: run+=1
        else:
            if run: res+=str(run);run=0
            res+='.'
    if run: res+=str(run)
    return res
if __name__=='__main__':
    tape={};p=0;s='A';lo=hi=0;d=0
    a,b=int(sys.argv[1]),int(sys.argv[2])
    for t in range(b):
        c=tape.get(p,0);w,dd,ns=T[(s,c)];tape[p]=w;p+=dd;s=ns
        lo=min(lo,p);hi=max(hi,p)
        if t+1>=a and dd!=d: print(t+1,p,rle(tape,p,s,lo,hi))
        d=dd
