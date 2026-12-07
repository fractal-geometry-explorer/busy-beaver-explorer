import subprocess,sys,os
from codec import CODE,INV
MAXC={'w':'1100','b':'0'}; MINC={'w':'1011','b':'1'}
NEARCNT={}; CTX=[]
def seg(tape,org,head,state,B,maxev,maxsteps=10**13,quiet=1,near=False):
    if near and os.environ.get('SEGNEAR'):
        r=subprocess.run([os.environ['SEGNEAR'],tape,str(org),str(head),state,str(B),str(maxev),str(maxsteps),str(quiet)],capture_output=True,text=True,env=dict(os.environ,NEAR='1'))
        for l in r.stderr.split('\n'):
            if l.startswith('CTX'): CTX.append(l)
            elif l.strip(): k,v=l.split(); NEARCNT[k]=NEARCNT.get(k,0)+int(v)
        return r.stdout.split()
    o=subprocess.run([os.environ.get('SEG','./seg'),tape,str(org),str(head),state,str(B),str(maxev),str(maxsteps),str(quiet)],capture_output=True,text=True).stdout.split()
    return o  # kind steps state head org tape
class Cfg:
    def __init__(s,tape,org): s.tape=tape; s.org=org
    def get(s,c): i=c-s.org; return s.tape[i] if 0<=i<len(s.tape) else '0'
    def norm(s,lo,hi):
        # return copy covering [lo,hi]
        pre='0'*max(0,s.org-lo); t=pre+s.tape; org=min(lo,s.org)
        t=t+'0'*max(0,hi-(org+len(t)-1)); return Cfg(t,org)
    def setc(s,c,v):
        s2=s.norm(c,c); i=c-s2.org; s2.tape=s2.tape[:i]+v+s2.tape[i+len(v):]; return s2
    def seg(s,c,w): return ''.join(s.get(x) for x in range(c,c+w))
def count(X,B,maxsteps=10**9):
    """from D event X (head B state D) to the next D event; returns (Cfg, steps) or (None,kind,...)"""
    o=seg(X.tape,X.org,B,'D',B,1,maxsteps)
    tot=0
    if o[0]!='EV': return None,o
    tot+=int(o[1])
    if o[2]=='D': return Cfg(o[5],int(o[4])),tot
    o2=seg(o[5],int(o[4]),int(o[3]),o[2],B,1,maxsteps)
    if o2[0]!='EV' or o2[2]!='D': return None,o2
    return Cfg(o2[5],int(o2[4])),tot+int(o2[1])
def digval(X,d):
    t,p=d
    if t=='b': return 1 if X.get(p)=='0' else 0
    return CODE.get(X.seg(p,4))
def dmax(d): return 1 if d[0]=='b' else 3
def dbits(d): return 1 if d[0]=='b' else 2
def parse_chain(b,a,p,end):
    """b,a: Cfg before/after; parse digits from cell p: max->min* then v->v+1. returns list or None"""
    out=[]
    while p<=end+4:
        opts=[]
        w=b.seg(p,4)
        if w in CODE and a.seg(p,4) in CODE and a.seg(p,4)!=w: opts.append(('w',p))
        if b.get(p) in '01' and a.get(p)!=b.get(p): opts.append(('b',p))
        if not opts: return None
        ok=None
        for d in opts:
            vb=digval(b,d); va=digval(a,d)
            if vb==dmax(d) and va==0:
                q=p+(1 if d[0]=='b' else 4)
                nxt=[c for c in range(q,end+1) if b.get(c)!=a.get(c)]
                starts=[q] if (nxt and nxt[0]==q) else ([q]+[x for x in (nxt[0]-1,nxt[0]-2,nxt[0],nxt[0]-3) if x>q] if nxt else [q])
                for q2 in starts:
                    rest=parse_chain(b,a,q2,end)
                    if rest is not None: return [d]+rest
            elif va==vb+1:
                # final digit: nothing changed beyond
                q=p+(1 if d[0]=='b' else 4)
                if all(b.get(c)==a.get(c) for c in range(q,end+1)): return [d]
        return None
    return None
def writez(X,digits,z):
    for d in digits:
        nb=dbits(d); v=z&((1<<nb)-1); z>>=nb
        X=X.setc(d[1], ('0' if v else '1') if d[0]=='b' else INV[v])
    return X,z  # z leftover = overflow
def readz(X,digits):
    z=0;sh=0
    for d in digits:
        v=digval(X,d)
        if v is None: return None
        z|=v<<sh; sh+=dbits(d)
    return z
def probe(X,B,zlo,maxdig=200):
    digits=[]; first=True
    while len(digits)<maxdig:
        Xp=X
        for d in digits: Xp=Xp.setc(d[1],MAXC[d[0]])
        r=count(Xp,B,maxsteps=10**8)
        if r[0] is None: return digits,'fail'
        X1=r[0]
        lo=min(Xp.org,X1.org); hi=max(Xp.org+len(Xp.tape),X1.org+len(X1.tape))
        ch=[c for c in range(max(lo,zlo),hi) if Xp.get(c)!=X1.get(c)]
        known=set()
        for d in digits: known|=set(range(d[1],d[1]+(1 if d[0]=='b' else 4)))
        new=[c for c in ch if c not in known]
        if not new: return digits,'nochange'
        start=digits[-1][1]+(1 if digits[-1][0]=='b' else 4) if digits else None
        cands=([start] if start is not None else [])+([new[0]-1,new[0]-2,new[0],new[0]-3] if start is None or new[0]>start else [])
        got=None
        for p in cands:
            if p is None: continue
            if start is not None and p>start and any(Xp.get(c)!=X1.get(c) for c in range(start,p)): continue
            ch2=parse_chain(Xp,X1,p,max(new))
            if ch2: got=ch2; break
        if not got: return digits,('noparse',new[:10])
        digits+=got
    return digits,'max'
