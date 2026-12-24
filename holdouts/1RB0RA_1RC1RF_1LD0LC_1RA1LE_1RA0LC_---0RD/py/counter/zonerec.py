"""Recursive closed form for everything beyond the first frozen block: a chain of ternary runs.
zoneR(Z,c): Z (tape after a run, starting with its boundary token) after c carries into it."""
import sys,re,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fast import BIN, run, INNER
from verify2 import rundigits, OUT
K=14
DUMP=os.environ.get('ZDUMP')
EXACT=200000
def NP(c,mp=1):
    ep=-((-c*3**mp)//2); return 1+(-((-27*ep)//2))
def zs(Z0,cs):
    Sp=INNER[0]+'1001'+Z0
    want={NP(c):c for c in cs if c>0}
    res={0:Z0}
    if not want: return res
    out=run([BIN+'rs2',Sp,str(max(want)),str(max(want)) if len(want)==1 else '1','100000'])
    for l in out:
        p=l.split()
        if len(p)==2 and p[0].isdigit() and int(p[0]) in want: res[want[int(p[0])]]=p[1][24:].ljust(len(Z0),'0')
    assert len(res)==len(set(cs)|{0}), 'surrogate ran off: '+out[-1][:80]
    return res
def urun(i):
    d,_=rundigits(i); return ''.join(OUT[x] for x in d)
def fit(Z0):
    r=zs(Z0,range(K+1))
    for Lp in range(0,60):
        for c0 in range(0,K-5):
            pre=r[K][:Lp]; u=urun(K-c0)
            if r[K][Lp:Lp+len(u)]!=u: continue
            rest=r[K][Lp+len(u):]; nt=0
            while rest[4*nt:4*nt+4]=='1001': nt+=1
            ntok=nt+len(u)//4; tail=rest[4*nt:]
            if nt<3: continue
            if all(r[c]==pre+urun(c-c0)+'1001'*(ntok-len(urun(c-c0))//4)+tail for c in range(K-5,K+1)):
                return pre,c0,ntok,tail
    return None
CHECKED={}
def check_boundary(Z0,pre,c0,ntok,tail,m=(2,3),omax=8):
    """the run law hands floor(2(c-c0)/3^ntok) hits on to the tail. For some tails the last copy of the run takes part
    in the hand-over: then the run is one copy shorter and that copy belongs to the tail. Returns the number j of copies
    (0, 1 or 2) that must be moved for the hand-over to agree with exact reflections on copies of the zone with the run
    shortened to 2 and 3 copies, at 1..omax carries; refuses if none does."""
    key=(Z0,ntok)
    if key not in CHECKED:
        msg=None; Lp=len(pre); res=None
        if c0 and Z0[Lp:Lp+4*ntok]!='1001'*ntok:
            # the boundary of the run may only settle during the first c0 hits: decide on the zone after them
            Zb=zs(Z0,[c0])[c0]
            if Zb[Lp:Lp+4*ntok]!='1001'*ntok: msg='run not empty at the start'
            else:
                try: res=check_boundary(Zb,pre,0,ntok,tail,m=m,omax=omax)
                except AssertionError as e: msg=str(e)[6:]
            CHECKED[key]=(msg,res)
        elif Z0[Lp:Lp+4*ntok]!='1001'*ntok: msg='run not empty at the start'
        else:
            for j in (0,1,2):
                ok=True; tj='1001'*j+tail; tz=zs(tj,list(range(omax+2)))
                for mm in m:
                    Zm=Z0[:Lp]+'1001'*(mm+j)+Z0[Lp+4*ntok:]     # the first c0 hits may still change the tail once
                    cs=[c0+(-(-(o*3**mm)//2)) + i for o in range(1,omax+1) for i in (0,1,2)]+[c0+1,c0+2]
                    ex=zs(Zm,cs)
                    for cc in cs:
                        dd,oo=rundigits(cc-c0,mm)
                        if ex[cc]!=pre+''.join(OUT[x] for x in dd)+tz[oo]: ok=False; break
                    if not ok: break
                if ok: res=j; break
            if res is None: msg='the tail does not take the carries as on its own, with 0, 1 or 2 copies of the run added to it'
        CHECKED[key]=(msg,res)
    msg,res=CHECKED[key]
    if msg: raise AssertionError('NOFIT '+msg)
    return res
def zoneR(Z0,c,info=None):
    if c<=K: return zs(Z0,[c])[c]
    f=fit(Z0)
    if f is None: return zoneG(Z0,c)
    pre,c0,ntok,tail=f
    d,out=rundigits(c-c0,ntok)
    if out:
        j=check_boundary(Z0,pre,c0,ntok,tail)
        if j: ntok-=j; tail='1001'*j+tail; d,out=rundigits(c-c0,ntok)
    if info is not None: info.append((ntok,len(rundigits(c-c0)[0]),out))
    if out: tail=zoneR(tail,out,info)
    return pre+''.join(OUT[x] for x in d)+tail

UN2=['0110','0010','1110']
TOK2={'0110':0,'0010':1,'1110':2}
TOKA=({'1001':0,'1000':1,'1011':2},{'0110':0,'0010':1,'1110':2})
def numeral(x,a):
    """the longest run of tokens of alignment a that reaches the right end (up to 3 cells): prefix, digits, tail"""
    best=None
    for tl in range(4):
        p=len(x)-tl; D=[]
        while p>=4 and x[p-4:p] in TOKA[a]: p-=4; D.append(TOKA[a][x[p:p+4]])
        if len(D)>=12 and (best is None or len(D)>len(best[1])): best=(x[:p],D[::-1],x[len(x)-tl:])
    return best
def value(D):
    v=0
    for d in reversed(D): v=3*v+d
    return v
def zoneG(Z0,c,M=700):
    """a zone whose last long part already holds a number: hits come in periods of P, each adding dN to that number
    (read as a plain base-3 number, low digit first, in one of the two alignments); P and dN are read off M hits and
    checked on three periods"""
    if DUMP: open(DUMP,'w').write('%s %d\n'%(Z0,c))
    if c<=EXACT: return zs(Z0,[c])[c]          # small counts: exact reflections
    r=zs(Z0,range(1,M+1))
    for a in (0,1):
        q={}
        for n in range(M-600,M+1):
            u=numeral(r[n],a)
            if u is None: break
            q[n]=(u[0],value(u[1]),len(u[1]),u[2])
        if len(q)<601: continue
        for P in range(1,200):
            ok=True; dN=q[M][1]-q[M-P][1]
            for n in range(M-min(2*P,600-P),M+1):
                x,y=q[n],q[n-P]
                if x[0]!=y[0] or x[2:]!=y[2:] or x[1]-y[1]!=dN: ok=False; break
            if ok and dN>=0:
                n=M-(M-c)%P if (c-M)%P==0 else M-P+(c-M)%P
                pre,v,nd,tl=q[n]; v+=(c-n)//P*dN; assert (c-n)%P==0
                assert v<3**(nd-2),'NOFIT the number has used up the zone'
                o=[]
                inv={b:t for t,b in TOKA[a].items()}
                for _ in range(nd): o.append(inv[v%3]); v//=3
                return pre+''.join(o)+tl
    try: return zoneW(Z0,c,r,M)
    except AssertionError:
        if c<=EXACT_BIG: return zs(Z0,[c])[c]     # no rule found, but few enough hits to reflect exactly
        raise

TOKV1={'1001':0,'1000':1,'1011':2}
def _run(x,lo,hi,o,T):
    s=lo-((lo-o)%4)
    if s<0: return None
    e=s
    while e<hi:
        if x[e:e+4] not in T: return None
        e+=4
    while s>=4 and x[s-4:s] in T: s-=4
    while x[e:e+4] in T: e+=4
    return s,e
def _plain(x,s,e,T):
    v=0
    for q in range(e-4,s-4,-4): v=3*v+T[x[q:q+4]]
    return v
def _runlaw(x,s,e):
    L=[]
    for q in range(s,e,4): L.append('ABC'[TOKV1[x[q:q+4]]])
    while len(L)>1 and L[-1]=='A': L.pop()
    r=0
    for d in reversed(L[1:]): r=3*r+'ABC'.index(d)
    for i in (3*r//2,3*r//2+1,3*r//2+2):
        if i>=1 and (2*i)//3==r and 'ACB'[i%3]==L[0]: return i
    return None
_DEPTH=0
EXACT_BIG=3000000
def zoneW(Z0,c,r,M):
    """hits change only one window, which holds a number (plain base 3 in the other alignment, or a run by the run
    law) growing by dN every P hits; read off the last 300 hits, checked over them, extrapolated to c hits"""
    for P in range(1,150):
        a,b,d=r[M],r[M-P],r[M-2*P]
        if not len(a)==len(b)==len(d): continue
        df=[i for i in range(len(a)) if not a[i]==b[i]==d[i]]
        if not df: continue
        lo,hi=df[0],df[-1]+1
        for enc in ('plain','run'):
            T=TOK2 if enc=='plain' else TOKV1
            val=(lambda x,s,e:_plain(x,s,e,TOK2)) if enc=='plain' else _runlaw
            for o in range(4):
                w=_window((a,b,d),lo,hi,o,T,'0110' if enc=='plain' else '1001')
                if w is None: continue
                s_,e_=w
                if not (a[:s_]==b[:s_]==d[:s_] and a[e_:]==b[e_:]==d[e_:]): continue
                va,vb,vd=(val(x,s_,e_) for x in (a,b,d))
                if None in (va,vb,vd) or not va-vb==vb-vd>0: continue
                dN=va-vb; ok=True
                for q in range(3,max(4,300//P)):
                    x=r[M-q*P]
                    if len(x)!=len(a) or x[:s_]!=a[:s_] or x[e_:]!=a[e_:] or not all(x[q_:q_+4] in T for q_ in range(s_,e_,4)) or val(x,s_,e_)!=va-q*dN: ok=False; break
                if not ok: continue
                n0=M-((M-c)%P) if c>=M else None
                n0=M-((P-(c-M)%P)%P)        # an index = c mod P, at most M
                x=r[n0]; v=val(x,s_,e_)+(c-n0)//P*dN; nd=(e_-s_)//4
                fits=(v<3**(nd-1)) if enc=='plain' else (len(urun(v))//4<=nd-1)
                if not fits:
                    # the number reaches the top of its window before c hits: stop two periods short of that, and
                    # read the zone afresh from there (every hit acts the same way on the zone, so hits compose)
                    v0=val(x,s_,e_); lo_,hi_=0,(c-n0)//P
                    while lo_<hi_:
                        mid=(lo_+hi_+1)//2; vm=v0+mid*dN
                        if ((vm<3**(nd-1)) if enc=='plain' else (len(urun(vm))//4<=nd-1)): lo_=mid
                        else: hi_=mid-1
                    j=lo_-2; c1=n0+j*P
                    if c1<=M and c<=EXACT_BIG: return zs(Z0,[c])[c]     # the carry leaves the window: exact reflections (about 1 s per 100,000)
                    if c1<=M:               # already at the top: pass the next carry exactly, then read the zone again
                        global _DEPTH
                        _DEPTH+=1
                        try:
                            assert _DEPTH<=20,'NOFIT the number has outgrown its window'
                            return zoneG(r[M],c-M,M)
                        finally: _DEPTH-=1
                    vm=v0+j*dN
                    if enc=='plain':
                        o_=[]
                        for _ in range(nd): o_.append(UN2[vm%3]); vm//=3
                        Z1=x[:s_]+''.join(o_)+x[e_:]
                    else: u=urun(vm); Z1=x[:s_]+u+'1001'*(nd-len(u)//4)+x[e_:]
                    return zoneG(Z1,c-c1,M)
                if enc=='plain':
                    assert v<3**(nd-1),'NOFIT the number has outgrown its window'
                    o_=[]
                    for _ in range(nd): o_.append(UN2[v%3]); v//=3
                    body=''.join(o_)
                else:
                    u=urun(v); assert len(u)//4<=nd-1,'NOFIT the run has outgrown its window'
                    body=u+'1001'*(nd-len(u)//4)
                return x[:s_]+body+x[e_:]
    raise AssertionError('NOFIT zone is not periodic in the hits')

def _window(xs,lo,hi,o,T,zero):
    """the token run at offset o that covers [lo,hi) in every x of xs, cut above after the first run of three or more zero digits beyond
    the part that changes (what lies further up is other structure)"""
    w=[_run(x,lo,hi,o,T) for x in xs]
    if None in w or len(set(w))!=1: return None
    s,e=w[0]
    # the number's own digits, then its padding (a run of zero digits), then other structure: cut after the padding
    q=hi+((o-hi)%4)
    while q<e:
        if all(x[q:q+4]==zero for x in xs):
            r=q
            while r<e and all(x[r:r+4]==zero for x in xs): r+=4
            if (r-q)//4>=3: return s,r
            q=r
        else: q+=4
    # no padding: the whole token run is the number (a carry past its top is caught by zoneW, which then passes it
    # exactly and reads the zone again)
    return s,e
