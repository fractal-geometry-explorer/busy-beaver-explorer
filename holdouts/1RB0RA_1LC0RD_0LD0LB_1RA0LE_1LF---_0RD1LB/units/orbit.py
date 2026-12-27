import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from prefix import *
snap=sys.argv[1]; start=float(sys.argv[2]); mmax=int(sys.argv[3])
for line in open(snap):
    f=line.split()
    if int(f[0])>=start: U,G=parse(f[1:]); break
print("start step",f[0],"units",len(U))
for m in range(1,mmax+1):
    c=['11']+[ustr(u) for u in U[:m]]; g=[G[0]-1]+G[1:m]
    seen={}; hist=[]; used={}
    try:
        for k,(cc,gg) in enumerate(run_prefix(c,g,400000,used)):
            key=(cc,tuple(x%4 for x in gg))
            if key in seen:
                k0=seen[key]; P=k-k0; d=[a-b for a,b in zip(gg,hist[k0][1])]
                # min of each gap within the period relative to its start
                print("m=%d: preperiod %d bounces, period %d bounces (%d visits); gap drift per period %s; entries used %d"%(m,k0,P,P//2,d,len(used)))
                break
            seen[key]=k; hist.append((cc,gg))
        else: print("m=%d: no cycle found"%m)
    except GapClosed as e: print("m=%d: stopped: %s after %d bounces"%(m,e,len(hist)))
