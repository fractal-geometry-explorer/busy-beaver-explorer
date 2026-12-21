from driver import *
import sys,time
c=CFGS[0] if sys.argv[1]=='A' else step(([],[],2,'R'))
t0=time.time(); tot=0
for it in range(int(sys.argv[2])):
    res,cmds,c=drive(c,maxcmds=int(sys.argv[3]))
    tot+=len(cmds)
    kinds={}
    for x in cmds: kinds[x[0]]=kinds.get(x[0],0)+1
    print(it,res,tot,'size %.3e'%size(c),kinds,'new',len(NEW),'%.0fs'%(time.time()-t0),flush=True)
    if res!='MAXCMDS': break
