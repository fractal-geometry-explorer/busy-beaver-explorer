"""Rule-proving macro simulator (own implementation, in the style of block macro machines with proven rules).
Tape: L and R stacks of [block, count], top at end; head between blocks, in state q facing dir d (+1 right: reads top of R).
Counts are ints or Lin (linear expressions over variables) during proofs."""
import sys,traceback
class Amb(Exception): pass
class Lin:
    __slots__=('c','k')
    def __init__(s,k=0,c=None): s.k=k; s.c=c or {}
    @staticmethod
    def of(x): return x if isinstance(x,Lin) else Lin(x)
    def __add__(s,o):
        o=Lin.of(o); c=dict(s.c)
        for v,a in o.c.items():
            c[v]=c.get(v,0)+a
            if c[v]==0: del c[v]
        return Lin(s.k+o.k,c)
    __radd__=__add__
    def __neg__(s): return Lin(-s.k,{v:-a for v,a in s.c.items()})
    def __sub__(s,o): return s+(-Lin.of(o))
    def __rsub__(s,o): return Lin.of(o)-s
    def scale(s,m):
        if isinstance(m,Lin):
            if not m.c: m=m.k
            elif not s.c: return m.scale(s.k)
            else: raise Amb('nonlinear')
        return Lin(s.k*m,{v:a*m for v,a in s.c.items() if a*m})
    def ge0(s):
        if all(a>=0 for a in s.c.values()) and s.k>=0: return True
        if all(a<=0 for a in s.c.values()) and s.k<0: return False
        raise Amb('cmp')
    def is_const(s): return not s.c
    def subst(s,vals):
        r=Lin(s.k)
        for v,a in s.c.items(): r=r+Lin.of(vals[v]).scale(a)
        return r
    def __repr__(s): return '%s%s'%(s.k,''.join('%+d*%s'%(a,v) for v,a in s.c.items()))
def norm(x):
    if isinstance(x,Lin) and not x.c: return x.k
    return x
def ge(x,y):
    if isinstance(x,int) and isinstance(y,int): return x>=y
    return (Lin.of(x)-y).ge0()
def eqc(x,y):  # exact equality decision
    if isinstance(x,int) and isinstance(y,int): return x==y
    d=Lin.of(x)-y
    if not d.c: return d.k==0
    raise Amb('eq')
def add(x,y): return norm(Lin.of(x)+y) if (isinstance(x,Lin) or isinstance(y,Lin)) else x+y
def parse_tm(M):
    T={}
    for s,g in enumerate(M.split('_')):
        for y in range(2):
            t=g[3*y:3*y+3]
            T[(s,y)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
class Halted(Exception): pass
class Stk(list):
    def __init__(s,it,side): list.__init__(s,it); s.side=side
class Sim:
    def __init__(s,M,k,mwin=(2,3,4,6),verbose=False):
        s.T=parse_tm(M); s.k=k; s.cache={}; s.L=Stk([],0); s.R=Stk([],1); s.q=0; s.d=1; s.zero=(0,)*k
        s.rules={}; s.hist={}; s.mwin=mwin; s.nmacro=0; s.nrules=0; s.napply=0; s.verbose=verbose; s.result=None
        s.failed=set(); s.compose=None; s.failcnt={}; s.fullrules_on=False; s.occ={}; s.debug=False; s.prevd=0; s.fullmax=40000; s.fhist={}; s.nfull=0; s.maxsteps=300; s.fullsteps=60000
    def blocktrans(s,q,d,b):
        key=(q,d,b)
        if key in s.cache: return s.cache[key]
        c=list(b); h=0 if d==1 else s.k-1; n=0; lim=s.k*12*(2**s.k)+10
        while 0<=h<s.k:
            tr=s.T[(q,c[h])]
            if tr is None: r=('H',tuple(c),q,h); s.cache[key]=r; return r
            c[h]=tr[0]; h+=tr[1]; q=tr[2]; n+=1
            if n>lim: r=('LOOP',); s.cache[key]=r; return r
        r=(tuple(c),q,1 if h>=s.k else -1,n); s.cache[key]=r; return r
    # stack ops (stack = list of [block,count])
    def push(s,st,b,n):
        if st and st[-1][0]==b: st[-1]=[b,add(st[-1][1],n)]
        else: st.append([b,n])
        side=getattr(st,'side',None)
        if side is not None and s.compose is not None: s.compose(st,side)
    def popone(s,st,lim):
        """pop one block; lim = index below which the stack is opaque (symbolic mode); returns block"""
        if not st or len(st)<=lim:
            if lim>0: raise Amb('opaque')
            return s.zero
        b,n=st[-1]
        if isinstance(n,int):
            if n>1: st[-1]=[b,n-1]
            else: st.pop()
        else:
            n2=norm(Lin.of(n)-1)
            if isinstance(n2,int):
                if n2>0: st[-1]=[b,n2]
                else: st.pop()
            else:
                if not n2.ge0(): raise Amb('neg')
                if n2.k<1: raise Amb('maybe0')
                st[-1]=[b,n2]
        return b
    def basic(s,L,R,q,d,limL=0,limR=0):
        """one macro step on given stacks; returns (q,d) ; raises Halted / Amb"""
        ahead,behind=(R,L) if d==1 else (L,R)
        lim=limR if d==1 else limL
        if not ahead or len(ahead)<=lim:
            if lim>0: raise Amb('opaque')
            b=s.zero; n=None
        else: b,n=ahead[-1]
        tr=s.blocktrans(q,d,b)
        if tr[0]=='H': raise Halted(tr+(b,))
        if tr[0]=='LOOP': raise Halted(('LOOP',))
        nb,nq,nd,_=tr
        if nq==q and nd==d:
            if n is None: raise Halted(('RUNAWAY',q,d))
            ahead.pop(); s.push(behind,nb,n); return q,d
        s.popone(ahead,lim)
        s.push(L if nd==1 else R,nb,1); return nq,nd
    def key(s,L,R,q,d,m):
        if len(L)<m and len(R)<m: pass
        return (m,q,d,tuple(b for b,_ in L[-m:]),len(L)>=m,tuple(b for b,_ in R[-m:]),len(R)>=m)
    def try_rule(s,L,R,q,d,limL=0,limR=0):
        for m in s.mwin:
            kk=s.key(L,R,q,d,m)
            rule=s.rules.get(kk)
            if rule is None: continue
            r=s.apply_rule(rule,L,R,limL,limR)
            if r: return True
        return False
    def apply_rule(s,rule,L,R,limL,limR):
        m,mins,resL,resR,additive,dl=rule
        cur=[c for _,c in L[-m:]]+[c for _,c in R[-m:]]
        if len(L)-m<limL or len(R)-m<limR:
            if limL or limR: return False
        nL=min(m,len(L)); nR=min(m,len(R))
        vals={}
        for i,(kind,v) in enumerate(mins):
            c=cur[i]
            if kind=='const':
                try:
                    if not eqc(c,v): return False
                except Amb: raise
            else:
                if not ge(c,v): return False
                vals[i]=add(c,-v)
        if additive:
            dec=[(i,-dl[i]) for i in dl if dl[i]<0]
            if not dec: raise Halted(('INFRULE',))
            if all(isinstance(vals[i],int) for i,_ in dec):
                times=min(vals[i]//dd for i,dd in dec)+1
            else:
                if len(dec)!=1 or dec[0][1]!=1: raise Amb('symtimes')
                times=add(vals[dec[0][0]],1)
            new=[]
            for i in range(len(cur)):
                if i in dl: new.append(norm(Lin.of(cur[i])+Lin.of(times).scale(dl[i])) if not(isinstance(times,int) and isinstance(cur[i],int)) else cur[i]+times*dl[i])
                else: new.append(cur[i])
            blocksL=[b for b,_ in L[-m:]]; blocksR=[b for b,_ in R[-m:]]
            for c in new:
                c=norm(c)
                if isinstance(c,int):
                    if c<0: raise Amb('negcount')
                elif not c.ge0(): raise Amb('neg')
            del L[len(L)-nL:]; del R[len(R)-nR:]
            for b,c in zip(blocksL,new[:nL]): s.pushx(L,b,c)
            for b,c in zip(blocksR,new[nL:]): s.pushx(R,b,c)
        else:
            nl=[(b,norm(e.subst(vals)) if isinstance(e,Lin) else e) for b,e in resL]
            nr=[(b,norm(e.subst(vals)) if isinstance(e,Lin) else e) for b,e in resR]
            for _,c in nl+nr:
                if isinstance(c,int):
                    if c<0: raise Amb('negcount')
                elif not c.ge0(): raise Amb('neg')
            del L[len(L)-nL:]; del R[len(R)-nR:]
            for b,e in nl: s.pushx(L,b,e)
            for b,e in nr: s.pushx(R,b,e)
            s._newq=rule_q_after=None
        s.napply+=1
        return True
    def pushx(s,st,b,c):
        c=norm(c)
        if isinstance(c,int):
            if c<0: raise Amb('negcount')
            if c==0: return
        elif not c.ge0(): raise Amb('neg')
        s.push(st,b,c)
    FULL=10**9
    def step(s):
        """one concrete macro step incl. rule application and rule discovery"""
        L,R=s.L,s.R
        if s.fullrules_on and s.d!=s.prevd and len(L)<=30 and len(L)+len(R)<=s.fullmax:
            s.prevd=s.d
            kk=s.key(L,R,s.q,s.d,s.FULL)
            rule=s.rules.get(kk)
            if rule is not None:
                q2,d2=rule[6]
                if s.apply_rule(rule[:6],L,R,0,0):
                    s.q,s.d=q2,d2; s.nmacro+=1; s.nfull+=1; return
            snap=(s.nmacro,[list(x) for x in L],[list(x) for x in R],len(L),len(R))
            prev=s.fhist.get(kk); s.fhist[kk]=snap
            if prev and (kk,prev[0]) not in s.failed and s.failcnt.get(kk,0)<3:
                s.maxsteps=s.fullsteps; s.prove(kk,prev,snap,s.FULL); s.maxsteps=2000
        s.prevd=s.d
        for m in s.mwin:
            kk=s.key(L,R,s.q,s.d,m)
            rule=s.rules.get(kk)
            if rule is not None:
                q2,d2=rule[6]
                if s.apply_rule(rule[:6],L,R,0,0):
                    s.q,s.d=q2,d2; s.nmacro+=1; return
        # rule discovery
        for m in s.mwin:
            if len(L)<1 and len(R)<1: break
            kk=s.key(L,R,s.q,s.d,m)
            snap=(s.nmacro,[list(x) for x in L[-m:]],[list(x) for x in R[-m:]],len(L),len(R))
            prev=s.hist.get(kk)
            s.hist[kk]=snap
            s.occ[kk]=s.occ.get(kk,0)+1
            if prev and kk not in s.rules and (kk,prev[0]) not in s.failed and (s.failcnt.get(kk,0)<3 or s.occ[kk]%64==0):
                s.prove(kk,prev,snap,m)
        s.q,s.d=s.basic(L,R,s.q,s.d); s.nmacro+=1
    def prove(s,kk,prev,now,m):
        for base in (2,None):
            if s.prove1(kk,prev,now,m,base): return
        s.failed.add((kk,prev[0])); s.failcnt[kk]=s.failcnt.get(kk,0)+1
    def prove1(s,kk,prev,now,m,base):
        steps=now[0]-prev[0]
        if steps<=0 or steps>s.maxsteps: return True
        pL,pR=prev[1],prev[2]; cL,cR=now[1],now[2]
        allp=[c for _,c in pL]+[c for _,c in pR]; allc=[c for _,c in cL]+[c for _,c in cR]
        if allp==allc: return True
        mins=[]; L=Stk([],0); R=Stk([],1)
        for i,c in enumerate(allp):
            if c!=allc[i]:
                b0=c if base is None or not isinstance(c,int) else min(c,base)
                mins.append(('var',b0)); e=Lin(b0,{'x%d'%i:1})
            else: mins.append(('const',c)); e=c
            (L if i<len(pL) else R).append([ (pL+pR)[i][0], e])
        limL=0; limR=0
        # opaque bottoms: represent by a sentinel count of entries below
        L2=Stk([['OPAQUE',0]]+L,0) if now[3]>=m or prev[3]>=m else L
        R2=Stk([['OPAQUE',0]]+R,1) if now[4]>=m or prev[4]>=m else R
        limL=1 if L2 is not L else 0; limR=1 if R2 is not R else 0
        shapeL=[b for b,_ in L]; shapeR=[b for b,_ in R]
        q,d=s.key_qd(kk)
        try:
            tq=s.key_qd(kk)
            for it in range(2*steps+4):
                done=False
                for mm in s.mwin:
                    rule=s.rules.get(s.key(L2,R2,q,d,mm))
                    if rule is not None:
                        try: ok=s.apply_rule(rule[:6],L2,R2,limL,limR)
                        except Amb: ok=False
                        if ok:
                            q,d=rule[6]; done=True; break
                if not done: q,d=s.basic(L2,R2,q,d,limL,limR)
                if (q,d)==tq and [b for b,_ in L2[limL:]]==shapeL and [b for b,_ in R2[limR:]]==shapeR: break
            else: raise Amb('nomatch')
            body_L=L2[limL:]; body_R=R2[limR:]
            if [b for b,_ in body_L]!=shapeL or [b for b,_ in body_R]!=shapeR: raise Amb('shape')
            res=[norm(c) for _,c in body_L]+[norm(c) for _,c in body_R]
            additive=True; dl={}
            for i,(kind,v) in enumerate(mins):
                r=res[i]
                if kind=='const':
                    if not (isinstance(r,int) and r==v): raise Amb('constchanged')
                else:
                    e=Lin.of(r)-Lin(v,{'x%d'%i:1})
                    if e.c: additive=False
                    else: dl[i]=e.k
            if additive and not dl: raise Amb('nochange')
            # result expressions in terms of x_i (value above the min)
            resL=[(b,c) for b,c in body_L]; resR=[(b,c) for b,c in body_R]
            def fix(e):
                return e if not isinstance(e,Lin) else Lin(e.k,{int(v[1:]):a for v,a in e.c.items()})
            resL=[(b,fix(c)) for b,c in resL]; resR=[(b,fix(c)) for b,c in resR]
            # in apply_rule vals keyed by index -> Lin.subst uses keys directly
            s.rules[kk]=(m,mins,resL,resR,additive,{i:dl[i] for i in dl},(q,d))
            s.nrules+=1
            if s.verbose: print('rule',s.nrules,'m',m,'steps',steps,'additive',additive,dl if additive else [str(c) for _,c in resL+resR],file=sys.stderr)
            return True
        except (Amb,Halted) as e:
            s.lastexc=(e,traceback.format_exc()) if s.debug else None
            return False
    @staticmethod
    def key_qd(kk): return kk[1],kk[2]
    def run(s,maxmacro):
        try:
            while s.nmacro<maxmacro: s.step()
            return 'max'
        except Halted as e:
            s.result=e.args[0]; return s.result
def ones(s):
    return sum(sum(b)*c for b,c in s.L+s.R)
