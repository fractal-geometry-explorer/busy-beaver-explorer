"""Passes of a transducer family, fitted in s (the run length) and in i (trailing zero pairs of V at the pass), and
proved with symtm for all values."""
import sys, random
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import prove
import famtrace as F, passwin as PW, fit as FT
M="1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB"
X0=[True,False,True,True,False,True,False,False,True,True,True]
def windows(suf,H,digs,V,nv):
    X=[d=='1' for d in reversed(digs)]+X0
    out,cl=PW.run_step(X,suf,H,V,nv)
    ps=[];ph=[]
    for e in out:
        if e[0]=='phase': ph.append(e[1:4]); continue
        _,n,lo,hi,sp,ss,b,a,ep,tz=e
        s1="".join(str(b.get(p,a.get(p,0))) for p in range(lo,hi+1)); s2="".join(str(a.get(p,b.get(p,0))) for p in range(lo,hi+1))
        readsV = hi > sp+6
        ps.append(dict(b=s1[:sp-lo]+"|"+s1[sp-lo:], a=s2[:ep-lo]+"|"+s2[ep-lo:], n=n, tz=tz, rv=readsV))
    return ps,ph,cl
def search(suf,H,digs,i):
    """V with exactly i trailing zero bits"""
    V=((random.getrandbits(110)|(1<<110)|1)<<i); nv=124
    return windows(suf,H,digs,V,nv)
def sym(t,var):
    P,W,a,b,Q=t
    if W:
        # count a*s+b with s = var+1 -> a*var + (a+b)
        c=a+b
        ex=(f"{a}*{var}" if a!=1 else var)+(f"+{c}" if c>0 else "")
        if c<=0: raise ValueError("count may be 0")
        s=f"{P} ({W})^{ex} {Q}"
    else: s=P+Q
    l,r=s.split("|")
    return f"L {l} D> {r} R"
def family(suf,H,digf,svals=(1,2,3,4),i=0):
    data=[search(suf,H,digf(s),i) for s in svals]
    assert all(d is not None for d in data)
    npass=len(data[0][0])
    res=[]
    for k in range(npass):
        B=FT.fit([d[0][k]['b'] for d in data],svals[0]); A=FT.fit([d[0][k]['a'] for d in data],svals[0])
        res.append(dict(B=B,A=A,n=[d[0][k]['n'] for d in data],rv=data[0][0][k]['rv']))
    return res,data
if __name__=="__main__":
    random.seed(1)
    suf=sys.argv[1]; H=F.HD[int(sys.argv[2])]
    pre,one,post=sys.argv[3].split(","); a,b=map(int,sys.argv[4].split(","))
    digf=lambda s: pre+one*(a*s+b)+post
    i=int(sys.argv[5]) if len(sys.argv)>5 else 0
    res,data=family(suf,H,digf,svals=tuple(range(int(sys.argv[6]),int(sys.argv[6])+4)) if len(sys.argv)>6 else (1,2,3,4),i=i)
    for k,r in enumerate(res):
        print("pass",k,"steps",r['n'],"readsV",r['rv'])
        if r['B'] is None or r['A'] is None: print("  no fit"); continue
        sb,sa=sym(r['B'],'t'),sym(r['A'],'t'); print("  ",sb,"\n  ->",sa)
        try:
            prove(M,f"p{k}",sb,sa,rotate=True,max_seg=30); print("   PROVED")
        except Exception as ex: print("   FAIL",type(ex).__name__,str(ex)[:300])
    print("phases",[d[1] for d in data])
