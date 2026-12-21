import sys,collections,time,resource
sys.path.insert(0,'/tmp/w/abs'); sys.path.insert(0,'/tmp/w/mac')
sys.argv=['x']+sys.argv[1:]
import absint as A
from macro import Mac
A.GR=A.learn(int(sys.argv[5]),13); A.build_index()
m=Mac()
while not (m.mode[0]=='mac'): m.step()
for _ in range(50): m.step()
while m.mode[0]!='mac': m.step()
zL=('$',)*(A.GS['L']-1); zR=('$',)*(A.GS['R']-1)
md=m.mode[1]
JL,JR=[int(x) for x in sys.argv[7].split(',')]
def key(md,ls,rs): return (md,ls,rs) if ("$" in ls[1] or "$" in rs[1]) else (md,ls[0][:JL],rs[0][:JR])
SL=collections.defaultdict(list); SR=collections.defaultdict(list)
inL=set(); inR=set()
PAR={}
CURP=[None]
def addL(md,s):
    if (md,s) not in inL: inL.add((md,s)); SL[md].append(s); PAR[('L',md,s)]=CURP[0]; return True
def addR(md,s):
    if (md,s) not in inR: inR.add((md,s)); SR[md].append(s); PAR[('R',md,s)]=CURP[0]; return True
l0=A.side_from_cells(list(reversed(m.L)),zL,'L')[0]; r0=A.side_from_cells(list(reversed(m.R)),zR,'R')[0]; k0=key(md,l0,r0); addL(k0,l0); addR(k0,r0)
done=collections.defaultdict(lambda:[0,0])  # per mode: processed prefix lengths (i,j) -- process all pairs once
pairs=0; t0=time.time(); LIM=int(sys.argv[6]); stuckn=0
proc=collections.defaultdict(lambda:(0,0))
changed=True
while changed and pairs<LIM:
    changed=False
    for kk in list(SL.keys()):
        md=kk[0]; i0,j0=proc[kk]; nL=len(SL[kk]); nR=len(SR[kk])
        if (i0,j0)==(nL,nR): continue
        changed=True
        todo=[(i,j) for i in range(nL) for j in range(nR) if i>=i0 or j>=j0]
        proc[kk]=(nL,nR)
        for i,j in todo:
            pairs+=1
            CURP[0]=(kk,SL[kk][i],SR[kk][j])
            s,stk=A.succ((md,SL[kk][i],SR[kk][j]))
            if stk:
                stuckn+=1
                if stuckn<=1:
                    print('STUCK',stk[0],flush=True)
                    x=('L',kk,SL[kk][i]); d=0
                    while x and d<30:
                        p=PAR.get(x); print('  ',x[0],x[1][0],'L=',x[2] if x[0]=='L' else '', 'R=',x[2] if x[0]=='R' else ''); 
                        if not p: break
                        print('     from',p[0][0],'L=',p[1],'R=',p[2]); x=('L',p[0],p[1]); d+=1
                    sys.exit()
                if stuckn>=200: print('too many stuck'); sys.exit()
            for (m2,ls,rs) in s:
                k2=key(m2,ls,rs); addL(k2,ls); addR(k2,rs)
            if pairs%20000==0:
                print(pairs,(len(SL),len(inL),len(inR)),len(A.GR),'%.0fs'%(time.time()-t0),flush=True)
                A.build_index()
print('END pairs',pairs,(len(SL),len(inL),len(inR)),'stuck',stuckn,'CLOSED' if not changed else 'LIMIT')
