import sys
import sweepmap as S
M=sys.argv[1]; T=S.parse(M); rt=S.MACHINES[M]['rt']
def bsim(e,popped,j,maxsteps=10**7):
    blocks=list(reversed(popped))  # popped order: m then x ; tape order x, m
    cells=[1]*(3*e)+[0]
    for k in blocks: cells+=[1]*(3*k+2)+[0]
    cells+=[1]*(3*j+1)
    off=50; t={i+off:c for i,c in enumerate(cells)}; p=len(cells)+off; start=p; st=rt; n=0; minp=p
    while True:
        tr=T[(st,t.get(p,0))]
        if tr is None: return ('HALT',n)
        w,d,st=tr; t[p]=w; p+=d; n+=1; minp=min(minp,p)
        if n>maxsteps: return ('timeout',)
        if st==rt and p>start and t.get(p,0)==0 and t.get(p+1,0)==0 and t.get(p+2,0)==0 and t.get(p-1,0)==1:
            break
    s=''.join(str(t.get(i,0)) for i in range(min(t),p))
    s=s.lstrip('0'); lead=len(''.join(str(t.get(i,0)) for i in range(min(t),p)))-len(s)
    parts=s.split('0')
    return ('ret', p-start, n, 'left moved %d'%(minp-off), [len(x) for x in parts])
keys=[(1,(0,),0),(3,(),0),(1,(),1),(1,(0,),3),(3,(),1),(3,(4,),0),(1,(),3),(1,(4,),4),(1,(),2),(1,(0,),1),(3,(0,),0),(5,(),2),(1,(0,),2),(3,(),3),(1,(),5),(3,(0,),3),(5,(0,),3),(7,(),1),(3,(2,),0),(1,(4,),2),(7,(4,),0)]
for e,pp,j in keys:
    print(e,pp,j,'->',bsim(e,pp,j))
