# Digit-level model of the lone-top counter for 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA.
# All local behaviour is obtained by memoised finite simulation (so it is exact for the local windows);
# the model composes them the way busycoq's pass lemmas do. validate.py compares with the real TM.
import functools
SRC='/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/gen/chk.py'
exec(open(SRC).read().split("def rules(SA)")[0])
tm=parse(TMS['ours'])
def rlg(n,f): return [1]*n+[0]+[1]*f+[0]
def erg(n,f): return [0]*(f+1)+[1,1,1]+[0]*(n-2)+[1,1,1]
def erpg(n,f): return [0]*(f-2)+[1,1,1]+[0]*(n-2)+[1,1,1]
def btg(n,f): return [1,1]+[0]*(f-2)+[1,1,1]+[0]*(n-2)
def decg(n,f): return [1]*(n-1)+[0]+[1]*f+[0,1]
STDN={(3,2):'m',(2,2):'0',(3,3):'1',(2,3):'2',(3,4):'3'}
NUM={(3,2):-1,(2,2):0,(3,3):1,(2,3):2,(3,4):3}
def val(d): return 2*(d[1]-2)-(d[0]-2)
TB_TL=[1,1,0,0]
DEEPS=[[1,0,1,1,1,0,1]+TB_TL+[1]*6, [1,1,0,1,1,0,1,1,0,1,1,1,0,1]+TB_TL+[1]*6]
TAILS=[[0,0,0,0,0,1,0,1,1,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], [0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def step_run(L,R,q,stop,maxs=200000):
    L=list(L); R=list(R)+[0]*60
    for s in range(maxs):
        c=stop(L,q,R)
        if c is not None: return c
        x=tm[(q,R[0])]
        if x is None: return ('HALT',)
        w,d,n=x; R[0]=w
        if d=='R':
            L.insert(0,R.pop(0))
            if len(R)<5: return ('escR',)
        else:
            if not L: return ('escL',)
            R.insert(0,L.pop(0))
        q=n
    return ('timeout',)
def parse_er(rest,first):
    out=[]; i=0
    while True:
        found=None
        for n in range(2,9):
            for f in range(2,9):
                c=erg(n,f) if (first and not out) else erpg(n,f)
                if rest[i:i+len(c)]==c and (found is None or len(c)>len(found[1])): found=((n,f),c)
        if not found: return out, rest[i:]
        out.append(found[0]); i+=len(found[1])
def parse_rl0(P):
    if P[:2]!=[1,0]: return None
    out=[]; i=2
    while i<len(P):
        found=None
        for n in range(1,10):
            for f in range(1,10):
                c=rlg(n,f)
                if P[i:i+len(c)]==c: found=((n,f),c)
        if not found: return None
        out.append(found[0]); i+=len(found[1])
    return out
def parse_rlP(P):
    # P near-first; [1,0] + Rl(a) + Rl(b) + ... + [1]  -> digits near-first
    if P[:2]!=[1,0]: return None
    out=[]; i=2
    while i<len(P):
        if P[i:]==[1]: return out
        found=None
        for n in range(1,10):
            for f in range(1,10):
                c=rlg(n,f)
                if P[i:i+len(c)]==c: found=((n,f),c)
        if not found: return ('?',P[i:])
        out.append(found[0]); i+=len(found[1])
    return ('noglue',out)
def parse_decX(X):
    out=[]; i=0
    while i<len(X):
        if X[i:]==[1,1,0,0]: out.append('TB'); break
        EXT=[1,1,0,1,1,0,1,1,1]
        if X[i:i+4]==[1,1,0,0] and X[i+4:i+4+len(EXT)]==EXT and len(X)==i+4+len(EXT): out.append('DETACH'); break
        if X[i:]==[1,1,1,0,0]: out.append('TB+'); break
        found=None
        for n in range(2,9):
            for f in range(1,9):
                c=decg(n,f)
                if X[i:i+len(c)]==c: found=((n,f),c)
        if not found: return ('?',tuple(X[i:]))
        out.append(found[0]); i+=len(found[1])
    return tuple(out)
LDEEPS=[[1,1,0,1,1,1,0,1,1,0,1,1,0]+[1,1,1,0,0]+[1]*6,[1,1,1,0,1,1,0]+[1,1,1,0,0]+[1]*6]
TLDEEPS=[[1,1,1]+[1]*15,[1,1,1]+[1]*9]
def generic(Lc,Rc,mode,prefixes):
    outs=set()
    for D in (LDEEPS if mode=='rl0' else TLDEEPS if mode=='decTL' else DEEPS):
        for T in TAILS:
            outs.add(one(Lc+D,Rc+T,len(D),T,mode,prefixes))
    return outs.pop() if len(outs)==1 else ('UNSTABLE',tuple(sorted(map(str,outs))))
def one(L0,R0,nd,T,mode,prefixes):
    L=list(L0); R=list(R0)+[0]*60; q='C'; pad=60
    for s in range(200000):
        k=len(R)-pad-len(T)
        if k>=0 and q=='C' and R[k:k+len(T)]==T and L[len(L)-nd:]==L0[len(L0)-nd:] and tuple(R[:k]) in prefixes:
            P=L[:len(L)-nd]
            if mode=='rl0':
                pr=parse_rl0(P)
                if pr is not None: return ('done',tuple(pr),k)
            elif mode=='rl':
                pr=parse_rlP(P)
                if pr is not None and not isinstance(pr,tuple): return ('done',tuple(pr),k)
            else:
                return ('inplace',parse_decX(P),tuple(R[:k]))
        if mode!='decTL' and q=='A' and len(L)==nd+1 and k>=0 and R[k:k+len(T)]==T and R[0]==0:
            ds,rest=parse_er(R[1:k],True)
            return ('left',tuple(ds),tuple(rest))
        if mode!='decTL' and q=='A' and len(L)==nd and k>=0 and R[:4]==[0,0,0,0] and R[k:k+len(T)]==T:
            return ('start',tuple(R[4:k]))
        if len(L)<nd: return ('deep',)
        if k<0: return ('tail',)
        x=tm[(q,R[0])]
        if x is None: return ('HALT',)
        w,d,n=x; R[0]=w
        if d=='R': L.insert(0,R.pop(0))
        else: R.insert(0,L.pop(0))
        q=n
        if len(R)<pad: R+= [0]*pad
    return ('timeout',)
@functools.lru_cache(None)
def dec_rule(p,x):
    if p=='TL': return generic(TB_TL,btg(*x)+[1]+[1,1],'decTL',{(1,1)})
    return generic(decg(*p),btg(*x)+[1]+[1,1],'dec',{(1,1)})
@functools.lru_cache(None)
def exit_rule(e,Z,marker=False):
    return generic(decg(*e),[1,1]+list(Z),'rl',{(1,1,1,1,1,1)} if marker else {()})
@functools.lru_cache(None)
def low_rule(d0,rpre):
    return generic([1,0]+rlg(*d0),list(rpre),'rl0',{()})

class Flag(Exception): pass
def first_er(rest):
    rest=list(rest)
    for n in range(2,9):
        for f in range(2,9):
            c=erg(n,f)
            if rest[:len(c)]==c: return (n,f), tuple(rest[len(c):])
    return None
def do_pass(ws,Z,marker,stats):
    inputs=list(ws); out=[]; i=0
    while i<len(inputs):
        x=inputs[i]; p=out[-1] if out else 'TL'
        r=dec_rule(p,x)
        if r[0]=='inplace':
            ds=r[1]
            if p=='TL':
                if isinstance(ds,tuple) and len(ds)==2 and ds[1]=='TB': out.append(ds[0]); i+=1; continue
                if ds==('DETACH',): stats['detach']=stats.get('detach',0)+1; i+=1; continue
                raise Flag(('TL-inplace',x,r))
            if isinstance(ds,tuple) and len(ds)==2 and ds[0]!='?':
                out[-1]=ds[1]; out.append(ds[0]); i+=1
            else: raise Flag(('dec-parse',p,x,r))
        elif r[0]=='left':
            if p=='TL': raise Flag(('TL-left',x,r))
            ds,junk=r[1],r[2]
            if len(ds)!=2 or junk!=(): raise Flag(('left-shape',p,x,r))
            stats['restarts']+=1
            inputs=out[:-1]+[ds[0],ds[1]]+inputs[i+1:]; out=[]; i=0
            if stats['restarts']>200: raise Flag('loop')
        else: raise Flag(('dec',p,x,r))
    if not out: raise Flag('empty-after-detach')
    e=out[-1]
    r=exit_rule(e,tuple(Z),marker)
    if r[0]=='done':
        ds=r[1]
        return ('done', out[:-1]+list(reversed(ds[1:])), ds[0])
    if r[0]=='left':
        fe=first_er([0]*0+list(erg(*r[1][0]))+[] ) if False else None
        # recompute: exit left raw = Er(x) + Z'
        x=r[1][0]
        # rebuild Z' from raw: the parse in one() may have eaten junk as digits; recompute from tuple
        raw=list(erg(*x))
        rest=list(r[1][1:])
        Zp=[]
        for d in rest: Zp+=erpg(*d)
        Zp+=list(r[2])
        stats['passes']+=1
        return do_pass(out[:-1]+[x],Zp,marker,stats)
    raise Flag(('exit',e,Z,r))
def event(ws,d0,rpre,marker=False):
    stats={'restarts':0,'passes':1}
    r=low_rule(d0,tuple(rpre))
    if r[0]=='done':
        ds=r[1]; return ('done', list(ws)+list(reversed(ds[1:])), ds[0], stats)
    if r[0]=='start':
        res=do_pass(ws,list(r[1]),marker,stats)
        return res+(stats,)
    raise Flag(('low',d0,rpre,r))
