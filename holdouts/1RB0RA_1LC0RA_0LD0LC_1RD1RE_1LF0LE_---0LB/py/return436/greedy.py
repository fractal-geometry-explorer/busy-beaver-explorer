import sys as _s
if hasattr(_s,'set_int_max_str_digits'): _s.set_int_max_str_digits(0)
from ev import *
import ev
INF=1<<100000
J=1<<60
def G(w, depth=0):
    """run as far as possible; returns (count, w) with power count w0 w, and next return not certified"""
    cnt=0
    it=0
    while True:
        it+=1
        if depth<=3 and it%2000==0:
            import time as _t
            print('D',depth,'it',it,'cntdigits',len(str(cnt)),'wlen',wlen(w),'t',int(_t.time()),flush=True)
        p=plan_for(INF,w)
        if p[0]=='direct' and p[1]>0:
            cnt+=p[1]; w=p[2]; continue
        if p[0]=='nested':
            c,k,inp,res=p[1:]
            if c>=INF//4:   # X-prefix: transparent prefix
                c2,w2=G(inp,depth+1)
                return cnt+c2, res(w2)
            if c>0:
                t=S(J,k,inp)
                if t is not None:
                    cnt+=c; w=res(t); continue
                cin,_=G(inp,depth+1)
                m2=cin//2
                if m2>0:
                    q=plan_for(4*m2,w)
                    assert q[0]=='nested' and q[2]==2*m2, (q[:3],m2)
                    t=S(J,q[2],q[3]); assert t is not None
                    cnt+=q[1]; w=q[4](t)
                    print('  partial carry',depth,'m=',m2,flush=True)
        t=single(w)
        if t is None: return cnt,w
        cnt+=1; w=t
def plan_inner(cap,w):
    # replicate plan_for(INF,...) path but with given cap at the carry site: emulate by calling plan_for with n chosen
    # simplest: plan_for(n,w) with n such that its caps are <= cap. caps derive from n//2, n//4,... so use n=cap*16
    return plan_for(cap,w)

def wlen(w):
    n=0
    while w[0]!='N':
        n+=1; w=w[-1]
    return n
