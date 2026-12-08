# What the runner after each near miss did: blocks around the frozen "2 0" at every sweep start up to the next emission.
import json,sys
sys.path.insert(0,'/mnt/project-files/runner-wall-page')
W=[[1,0],[1,-1],[0,0],[1,1],[1,0],[1,1]]; Mv=[[1,1],[-1,0],[1,-1],[-1,-1],[1,-1],[1,1]]; Nx=[[1,4],[2,-1],[0,3],[2,3],[5,0],[2,4]]
def tok2cells(tok):
    c=[]
    for b in tok: c+= [1,1,1,0]*(-b) if b<0 else [1]*b+[0]
    return c
def blocks(t,lo,hi):
    out=[];k=0;st=lo
    for i in range(lo,hi):
        if t[i]: k+=1; continue
        out.append((st,k)); k=0; st=i+1
    return out
def frames(start,ncyc):
    PAD=6000; c=tok2cells(start); t=[0]*PAD+c+[0]*3000; base=PAD; p=base+1; lo=base; s=5; k=0
    yield k,t,lo-base,base
    n=1
    while n<ncyc:
        x=t[p]; nx=Nx[s][x]
        if nx<0: yield k,'HALT',0,base; return
        t[p]=W[s][x]; p+=Mv[s][x]; s=nx; k+=1; lo=min(lo,p)
        if s==5 and t[p-1]==1 and not any(t[lo-1:p-1]): lo=p-1; n+=1; yield k,t,lo-base,base
D=json.load(open('/mnt/project-files/runner-wall-page/nearmiss.json'))
for d in D:
    em=d['emissions']; nm=d['nmcycle']; nxt=[e for e in em if e>nm][0]
    print('==',d['run'],d['nmstep'],'next emission +%d'%(nxt-nm))
    for i,(k,t,lo,base) in enumerate(frames(d['start'],nxt+3)):
        if i<nm-1 or t=='HALT': continue
        a=base+d['nmcell']; B=blocks(t,base+lo,a+40); B=[(st-a,b) for st,b in B if st>=a-60]
        w=' '.join(('(%d)'%b if False else str(b)) for st,b in B)
        g=blocks(t,base+lo,a)[:1]
        print('%4d %s%s'%(i-nm,'E ' if i in em else '  ',w))

def summary():
    res=[]
    for d in D:
        em=d['emissions']; nm=d['nmcycle']; E=[e for e in em if e>nm][0]; m=None; short=None
        for i,(k,t,lo,base) in enumerate(frames(d['start'],E+1)):
            if i<=nm: continue
            a=base+d['nmcell']
            if m is None:
                BB=[(x-a,b) for x,b in blocks(t,a-8,a+12)]
                if any(BB[j][1]==1 and BB[j+1]==(3,0) and -2<=BB[j][0]<=2 for j in range(1,len(BB)-1)): m=i
            if i==E:
                B=blocks(t,base+lo,a+2)
                # blocks strictly between the new runner and the 2: count those after the frozen runner
                ev=[j for j,(st,b) in enumerate(B) if j>=2 and b%2==0 and st<a]
                if m is None and ev:
                    j=ev[0]; short=sum(1 for st,b in B[j+1:] if st<a)
        res.append(dict(run=d['run'],nmstep=d['nmstep'],E=E-nm,m=None if m is None else m-nm,short=short))
    return res
if __name__=='__main__' and len(sys.argv)>1:
    for r in summary(): print(r)
