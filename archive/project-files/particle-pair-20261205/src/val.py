import sys,subprocess
from pm2 import *
from pm import runcycle
# get a sweep-start config from raw sim at step >= S0
def fmt(g,rest):
    s=str(g) if g<10 else "[%d]"%g
    for b in rest:
        if b<0: s+= "." if b==-1 else "(%d)"%(-b)
        else: s+= str(b) if b<10 else "[%d]"%b
    return s
if __name__=="__main__":
    start=int(sys.argv[1]); n=int(sys.argv[2])
    # start config: from raw sim dump
    lines=subprocess.run(["./sim","0",str(start),"0","1"],capture_output=True,text=True)
    # re-simulate cells to the first sweep start after 'start'
    from pm import W
    N=1<<16; t=[0]*N; p=N//2; s=int(sys.argv[3]) if len(sys.argv)>3 else 0; lo=p; k=0
    while True:
        x=t[p]
        if k>=start and s==5 and t[p-1]==1 and not any(t[lo-1:p-1]): break
        tr=W[(s,x)]; t[p]=tr[0]; p+=tr[1]; s=tr[2]; lo=min(lo,p); k+=1
    hi=N
    while t[hi-1]==0: hi-=1
    cells=t[p-1:hi]+[0]
    g,rest=parse(cells)
    bad=0
    for it in range(n):
        out,steps,shift,mp=runcycle(tocells(g,rest))
        gt,rt=parse(out)
        try:
            gm,rm=cycle(g,rest)
        except Exception as e:
            print("model error at",it,fmt(g,rest)[:200],repr(e)); bad+=1; gm,rm=None,None
        if (gm,rm)!=(gt,rt):
            bad+=1
            if bad<10: print("MISMATCH",it,"\n  in ",fmt(g,rest)[:200],"\n  tm ",fmt(gt,rt)[:200],"\n  pm ",fmt(gm,rm)[:200] if gm is not None else None)
        g,rest=gt,rt
    print("cycles",n,"mismatches",bad,"memo",len(MEMO))
