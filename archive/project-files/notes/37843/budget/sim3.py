import sys; sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
from tok import PEng, Need, norm, show, walking, predict
U=[0,[1],1,0,[1]]
def cp(t): return [x[:] if type(x) is list else x for x in t]
class Sim3:
    def __init__(s):
        s.main=[]; s.K=0; s.steps=0; s.rounds=0; s.halted=False; s.jumps=0
    def full(s): return s.main+cp(U)*s.K
    def compress(s, toks):
        K=0; n=len(toks)
        while n>=5*(K+1)+5 and toks[n-5*(K+1):n-5*K]==U: K+=1
        keep=min(K,8); K2=K-keep
        s.main=toks[:n-5*K2]; s.K=K2
    def round_(s):
        mat=0; p=8
        while True:
            view=s.main+cp(U)*mat
            if p>=len(view) and mat<s.K:
                mat=min(s.K,max(8,2*mat)); continue
            whole = p>=len(view)
            e=PEng(); e.whole=whole
            for x in reversed(view[:p]): e.R.append([x[0]] if type(x) is list else x)
            try: ok=e.run_event()
            except Need: p*=2; continue
            if not ok: return None,e.steps
            new=[([x[0]] if type(x) is list else x) for x in reversed(e.R)]
            rest=view[p:]
            return norm(new+rest)+cp(U)*(s.K-mat), e.steps
    def explicit(s):
        new,st=s.round_(); s.steps+=st; s.rounds+=1
        if new is None: s.halted=True; return False
        s.compress(new); return True
    def jump_if(s, margin=6):
        t=s.main
        w=walking(t)
        if not w: return False
        m=t[0][0]; b=t[w[3]][0]
        j=(b-margin)//2
        if w[0]=='sep': j=min(j,(m-margin)//2)
        if j<3: return False
        pred1=predict(t,w,1); pred2=predict(t,w,2); K0=s.K
        s0=s.steps
        for _ in range(2): s.explicit()
        c1=s.steps-s0
        if s.main!=pred1 or s.K!=K0: raise AssertionError('dr1')
        for _ in range(2): s.explicit()
        c2=s.steps-s0-c1
        if s.main!=pred2 or c2-c1!=32 or s.K!=K0: raise AssertionError('dr2')
        k=j-2
        s.main=predict(s.main,walking(s.main),k)
        s.steps+=k*(c2+32)+32*k*(k-1)//2; s.rounds+=2*k; s.jumps+=1
        return True
    def pure_jump(s):
        t=s.main
        if not t or type(t[0]) is not list or t[0][0]<12: return False
        if '"' in show(t): return False
        m0=t[0][0]; rest0=cp(t[1:]); K0=s.K
        st=s.steps; s.explicit(); c1=s.steps-st
        st=s.steps; s.explicit(); c2=s.steps-st
        st=s.steps; s.explicit(); c3=s.steps-st
        ok = s.main[0][0]==m0-3 and s.main[1:]==rest0 and s.K==K0+3 and c3-c2==c2-c1
        if not ok: return True
        d=c2-c1; k=s.main[0][0]-6
        if k<=0: return True
        s.main[0][0]-=k; s.K+=k
        s.steps+=k*c3+d*k*(k+1)//2; s.rounds+=k; s.jumps+=1
        return True
    def step_any(s):
        if s.pure_jump(): return
        if not s.jump_if(): s.explicit()

def usplit(t):
    """t -> (A, k) with t = A + U*k, k maximal."""
    n=len(t); k=0
    while n>=5*(k+1) and t[n-5*(k+1):n-5*k]==U: k+=1
    return t[:n-5*k], k

def rel(A2, A1):
    """A2 = A1 with a block V inserted at some point: return (s, V) or None (closest to the end)."""
    lv=len(A2)-len(A1)
    if lv<=0 or lv>60: return None
    l=0; n1=len(A1)
    while l<n1 and A2[l]==A1[l]: l+=1
    for s in range(l, max(-1,l-80), -1):
        if A2[s+lv:]==A1[s:]: return (s, A2[s:s+lv])
    return None

class Sim4(Sim3):
    def __init__(s):
        Sim3.__init__(s); s.hist=[]; s.tjumps=0
    def state(s):
        A,k=usplit(s.main[1:]) if s.main and type(s.main[0]) is list else (None,0)
        return (s.rounds, s.steps, s.main[0][0] if A is not None else None, A, k+s.K)
    def tail_jump(s):
        st=s.state()
        if st[3] is None: s.hist=[]; return False
        s.hist.append(st)
        if len(s.hist)>400: s.hist=s.hist[-400:]
        r,stp,m,A,k=st
        if k<12 or m is None or m<40: return False
        # find previous with k+1
        for h1 in reversed(s.hist[:-1]):
            du=h1[4]-k
            if du<1 or du>4: continue
            x=rel(A,h1[3])
            if not x: continue
            p=r-h1[0]; d=h1[2]-m
            if d<=0: continue
            c2=[h for h in s.hist if h[4]==k+2*du and h[0]==h1[0]-p]
            if not c2: continue
            h2=c2[0]; x2=rel(h1[3],h2[3])
            if not x2 or x2[1]!=x[1]: continue
            if h2[2]-h1[2]!=d: continue
            s1=stp-h1[1]; s2=h1[1]-h2[1]; dd=s1-s2
            sidx,V=x
            pred_A=A[:sidx]+V+A[sidx:]
            m0=m
            for _ in range(p): s.explicit()
            st2=s.state()
            s3=st2[1]-stp
            if st2[2]!=m0-d or st2[4]!=k-du or st2[3]!=pred_A or s3-s1!=dd:
                s.hist=[]; return True
            k2=k-du; m2=m0-d
            n=min((k2-8)//du, (m2-20)//d)
            if n<1: s.hist=[]; return True
            A2=pred_A[:sidx]+V*n+pred_A[sidx:]
            full_main=[[m2-n*d]]+A2+cp(U)*(k2-n*du)
            s.K=0; s.compress(full_main)
            s.steps=st2[1]+n*s3+dd*n*(n+1)//2
            s.rounds=st2[0]+n*p; s.tjumps+=1; s.hist=[]
            return True
        return False
    def cpstate(s): return None
    def step_any(s):
        if s.pure_jump(): s.hist=[]; return
        if s.jump_if(): s.hist=[]; return
        s.explicit()
        s.tail_jump()
