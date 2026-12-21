"""Passes of one transducer step with their windows: the cells a pass visits, before and after, between phases."""
import sys
import famtrace as F
def run_step(X,suf,H,V,nv,maxpass=10**6):
    c=F.build(X,suf,H,V,nv); first=True; out=[]
    tab=c.tab
    def cur(): return c.pos
    while True:
        # one pass: step until next D-visit that is a phase start (match tick with >0 ticks) or a clean visit
        lo=hi=c.pos; before={}; startpos=c.pos; startstate=c.state; n=0
        while True:
            i=c.pos+c.off
            if i<1 or i>=len(c.c)-1: c.grow(); i=c.pos+c.off
            if c.pos not in before: before[c.pos]=c.c[i]
            tr=tab[2*c.state+c.c[i]]
            if tr is None: return out,'HALT'
            c.c[i]=tr[0]; c.pos+=tr[1]; c.state=tr[2]; c.steps+=1; n+=1
            c.lo=min(c.lo,c.pos); c.hi=max(c.hi,c.pos)
            lo=min(lo,c.pos); hi=max(hi,c.pos)
            if c.state!=3: continue
            cl=F.clean(c)
            if cl and cl[0]==X[len(X)-len(cl[0]):]:
                out.append(('pass',n,lo,hi,startpos,startstate,before,{p:c.get(p) for p in range(lo,hi+1)},c.pos))
                return out,cl
            mt=c.match()
            if mt and mt[0]=='tick':
                _,lc,key,VV,nb=mt
                k=min((1<<lc[0])-1-lc[1],VV)
                if k>0:
                    out.append(('pass',n,lo,hi,startpos,startstate,before,{p:c.get(p) for p in range(lo,hi+1)},c.pos))
                    j=c.jump(lc,key,VV,nb); out.append(('phase',lc[0],lc[1],j,VV))
                    break
            if n>maxpass: return out,'LONG'
def show(out):
    for e in out:
        if e[0]=='phase': print(f"   PHASE w={e[1]} u={e[2]} ticks={e[3]}"); continue
        _,n,lo,hi,sp,ss,b,a,ep=e
        s1="".join(str(b.get(p,a.get(p,0))) for p in range(lo,hi+1)); s2="".join(str(a.get(p,b.get(p,0))) for p in range(lo,hi+1))
        mark=lambda s,p: s[:p-lo]+"["+s[p-lo]+"]"+s[p-lo+1:]
        print(f"   pass {n:>5} steps, cells {hi-lo+1}: {mark(s1,sp)} -> {mark(s2,ep)}")
if __name__=="__main__":
    suf=sys.argv[1]; H=F.HD[int(sys.argv[2])]; digs=sys.argv[3]
    X=[d=='1' for d in reversed(digs)]+[True,False,True,True,False,True,False,False,True,True]
    V=int(sys.argv[4],0) if len(sys.argv)>4 else 0x5a5a5a5a5a5a5a5b; nv=V.bit_length()+3
    out,cl=run_step(X,suf,H,V,nv); show(out); print(cl[1:3] if isinstance(cl,tuple) else cl)
