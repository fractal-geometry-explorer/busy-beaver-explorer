M="1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---"
def parse(m):
    T={}
    for s,g in enumerate(m.split('_')):
        for b in range(2):
            x=g[3*b:3*b+3]
            T[(s,b)]=None if x[2]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)
    return T
T=parse(M)
TT=[[T[(s,b)] for b in range(2)] for s in range(6)]
def build(r,ds,end="P"):
    t=[0]*4+[1]*r
    for d in ds: t+= [0]+[1]*(3*d+2)
    t+= [0,1] if end=="P" else [0,1,1,1,1]
    p=len(t); t+=[0]*8
    return t,p,1
class Tape:
    def __init__(s,t,p,st): s.t=t; s.p=p; s.st=st; s.n=0
    def run(s,maxn,hook=None):
        t=s.t;p=s.p;st=s.st;n=0
        lastmv=1
        while n<maxn:
            if p<0: t[:0]=[0]*1000; p+=1000
            if p>=len(t): t.extend([0]*1000)
            b=t[p]; x=TT[st][b]
            if x is None: s.t,s.p,s.st=t,p,st; s.n+=n; return "HALT"
            w,mv,ns=x
            if hook and mv!=lastmv and lastmv==1:
                s.t,s.p,s.st=t,p,st
                if hook(s,n): s.n+=n; return "HOOK"
            t[p]=w;p+=mv;st=ns;n+=1;lastmv=mv
        s.t,s.p,s.st=t,p,st; s.n+=n; return "MAX"
def show(t,p,st,lo=None,hi=None):
    lo=0 if lo is None else max(0,lo); hi=len(t) if hi is None else min(len(t),hi)
    return "".join(("ABCDEF"[st]+">" if i==p else "")+str(t[i]) for i in range(lo,hi))
