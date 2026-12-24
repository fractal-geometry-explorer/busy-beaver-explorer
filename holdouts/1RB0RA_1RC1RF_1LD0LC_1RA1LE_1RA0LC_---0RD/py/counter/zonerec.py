"""Recursive closed form for everything beyond the first frozen block: a chain of ternary runs.
zoneR(Z,c): Z (tape after a run, starting with its boundary token) after c carries into it."""
import sys,re,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fast import BIN, run, INNER
from verify2 import rundigits, OUT
K=14
def NP(c,mp=1):
    ep=-((-c*3**mp)//2); return 1+(-((-27*ep)//2))
def zs(Z0,cs):
    Sp=INNER[0]+'1001'+Z0
    want={NP(c):c for c in cs if c>0}
    res={0:Z0}
    if not want: return res
    out=run([BIN+'rs2',Sp,str(max(want)),'1'])
    for l in out:
        p=l.split()
        if len(p)==2 and p[0].isdigit() and int(p[0]) in want: res[want[int(p[0])]]=p[1][24:].ljust(len(Z0),'0')
    assert len(res)==len(set(cs)|{0}), 'surrogate ran off'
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
def zoneR(Z0,c,info=None):
    if c<=K: return zs(Z0,[c])[c]
    f=fit(Z0)
    assert f is not None,'NOFIT zone does not fit the run law'
    pre,c0,ntok,tail=f
    d,out=rundigits(c-c0,ntok)
    if info is not None: info.append((ntok,len(rundigits(c-c0)[0]),out))
    if out: tail=zoneR(tail,out,info)
    return pre+''.join(OUT[x] for x in d)+tail
