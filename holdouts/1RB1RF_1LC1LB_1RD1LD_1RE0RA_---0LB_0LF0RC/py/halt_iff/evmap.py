"""Symbolic event-to-event map for 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC.
Items: ('r', Lin) a single run; ('rep', pattern tuple of ints, Lin count)."""
import os, sys
_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(_HERE, "..", "..", "..", "..", "tools", "py"))
sys.path.insert(0, _HERE)
import sys, re
import bbtools.symtm as T
T.MAX_CARRY=8
from bbtools.symtm import Lin, Rep, Config, canon, lin
import explore as EX
from tmpl import decode

def R(v): return ('r', lin(v))
def REP(pat, k): return ('rep', tuple(pat), lin(k))
def g(f): return {3:2, 4:3}[f]

def subst_lin(x, v, e):
    if v not in x.c: return x
    a=x.c[v]; rest=Lin(x.k,{y:b for y,b in x.c.items() if y!=v})
    return rest + a*e
def subst_items(items, v, e):
    out=[]
    for it in items:
        if it[0]=='r': out.append(('r', subst_lin(it[1],v,e)))
        else: out.append(('rep', it[1], subst_lin(it[2],v,e)))
    return out
def item_vars(items):
    s=set()
    for it in items: s |= (it[1] if it[0]=='r' else it[2]).vars()
    return s

def to_tape(items):
    parts=[]
    for it in items:
        if it[0]=='r':
            v=it[1]
            if v.is_const(): parts.append('1'*v.k+'0')
            else: parts.append(f"1^{v} 0")
        else:
            w=''.join('1'*r+'0' for r in it[1]); parts.append(f"({w})^{it[2]}")
    return "0^inf D> 0 "+' '.join(parts)+" 0^inf"

def is_pass(it):
    if it[0]=='r': return it[1].is_const() and it[1].k in (2,3)
    return all(x in (2,3) for x in it[1])

class Split(Exception):
    def __init__(self, v, kind): self.v=v; self.kind=kind

_fresh=[0]
def fresh(v):
    _fresh[0]+=1
    base=re.sub(r'[_\d]+$','',v)
    return f"{base}_{_fresh[0]}"

def split_branches(v, kind):
    """kind 'zs': v=0 | v=v'+1 ; 'par': v=2v' | v=2v'+1"""
    v2=fresh(v)
    if kind=='zs': return [(f"{v}=0", Lin(0)), (f"{v}={v2}+1", Lin(v2)+1)]
    return [(f"{v}=2*{v2}", 2*Lin(v2)), (f"{v}=2*{v2}+1", 2*Lin(v2)+1)]

def need_ge(x, n):
    """x surely >= n, else raise a split on one variable"""
    if x.surely_ge(n): return
    vs=[v for v,a in x.c.items()]
    if not vs: raise ValueError(f"constant {x} < {n}")
    raise Split(vs[0],'zs')

def consume(f, P, Rest, log):
    """apply local visits until an event. Returns ('EV', f, P, Z) or ('HALT',). raises Split."""
    P=list(P); Rest=list(Rest)
    while True:
        # drop empty reps, pass passable items
        while Rest:
            it=Rest[0]
            if it[0]=='rep' and it[2].is_zero(): Rest.pop(0); continue
            if is_pass(it): P.append(Rest.pop(0)); continue
            break
        if not Rest: return ('HALT',)
        s=Rest[0]
        if s[0]=='rep':
            k=s[2]
            need_ge(k,1)
            if s[1]==(3,1):
                Rest=[R(3), REP((1,3),k-1), R(1)]+Rest[1:]; continue
            if s[1]==(1,3) and not k.is_const():
                odd=[v for v,a in k.c.items() if a%2]
                if odd: raise Split(odd[0],'par')
                par=k.k%2; j=(k-par)*(1)  # k-par is even
                j=Lin((j.k)//2,{v:a//2 for v,a in j.c.items()})
                need_ge(j,1)
                P=[REP((2,),3*j-1), R(g(f))]+P+[REP((3,),3*j)]; f=3
                Rest=([R(1),R(3)] if par else [])+Rest[1:]
                log.append(('pairs13',j))
                continue
            Rest=[R(x) for x in s[1]]+([REP(s[1],k-1)] if not (k-1).is_zero() else [])+Rest[1:]
            continue
        v=s[1]
        if v.is_const() and v.k==0: return ('EV', f, P, Rest)
        if v.is_const() and v.k==1:
            if len(Rest)==1: return ('EV', f, P, Rest)
            t=Rest[1]
            if t[0]=='rep':
                k=t[2]
                if k.is_zero(): Rest.pop(1); continue
                need_ge(k,1)
                if t[1]==(3,):
                    q=k
                    P=[REP((2,),2*q-1), R(g(f))]+P+[REP((3,),q)]; f=3
                    Rest=[R(1)]+Rest[2:]; log.append(('eat3',q)); continue
                Rest=[Rest[0]]+[R(x) for x in t[1]]+([REP(t[1],k-1)] if not (k-1).is_zero() else [])+Rest[2:]
                continue
            M=t[1]
            if M.is_const() and M.k==0: return ('EV', f, P, Rest)
            need_ge(M,1)
            P=[R(g(f))]+P; f=3; Rest=[R(M+2)]+Rest[2:]; log.append(('mark',M)); continue
        # run >= 2 (2,3 passable handled above); need >= 4
        bad=[v_ for v_,a in v.c.items() if a%4]
        if bad: raise Split(bad[0],'par')
        c=v.k%4
        m=Lin((v.k-c)//4,{x:a//4 for x,a in v.c.items()})
        need_ge(m,1)
        P=[REP((2,),m-1), R(g(f))]+P+[REP((3,),m)]; f=3
        Rest=[R(c)]+Rest[1:]; log.append(('grow',m))

def consume_all(f, P, Rest, conds=()):
    """with splits: list of (conds, result, subst-env list)"""
    if len(conds)>12: raise RuntimeError(f"split loop: {conds} f={f} P={P} Rest={Rest}")
    log=[]
    try:
        r=consume(f,P,Rest,log)
        return [(conds, r, log)]
    except Split as s:
        out=[]
        for c,e in split_branches(s.v, s.kind):
            out+=consume_all(f, subst_items(P,s.v,e), subst_items(Rest,s.v,e), conds+(c,))
        return out

# ---------- canonical event key
def flat_blocks(items):
    """items of 2/3 runs and reps of (2,) (3,) -> list of [value, Lin count] merged"""
    out=[]
    for it in items:
        if it[0]=='r':
            assert it[1].is_const(), it
            val,cnt=it[1].k,Lin(1)
        else:
            if len(it[1])!=1:
                # expand pattern into blocks
                for x in it[1]:
                    pass
                raise ValueError(f"P pattern {it}")
            val,cnt=it[1][0],it[2]
        if cnt.is_zero(): continue
        if out and out[-1][0]==val: out[-1][1]=out[-1][1]+cnt
        else: out.append([val,cnt])
    return out

def zkey(Z):
    """canonical: seps (non-3 runs: const value or N), each but the last followed by a 3^ block (count may be 0)"""
    Zs=[]
    for it in Z:
        if it[0]=='rep' and it[1]!=(3,):
            assert it[2].is_const(), f"symbolic rep in Z: {it}"
            Zs+=[R(x) for x in it[1]]*it[2].k
        else: Zs.append(it)
    toks=[]; params=[]
    for it in Zs:
        if (it[0]=='rep') or (it[1].is_const() and it[1].k==3):
            cnt=it[2] if it[0]=='rep' else Lin(1)
            assert toks and toks[-1]=='3^', f"3s before first sep: {Z}"
            params[-1]=params[-1]+cnt; continue
        if toks: pass
        v=it[1]
        toks.append(str(v.k) if v.is_const() else 'N')
        if not v.is_const(): params.append(v)
        toks.append('3^'); params.append(Lin(0))
    # drop the trailing 3^ block after the last sep if it is surely zero
    if toks and toks[-1]=='3^' and params[-1].is_zero(): toks.pop(); params.pop()
    return tuple(toks), params

def evkey(f, P, Z):
    B=flat_blocks(P)
    pk=tuple(b[0] for b in B); pp=[b[1] for b in B]
    zk,zp=zkey(Z)
    return (f, pk, zk), pp+zp

def key_items(key, params):
    f,pk,zk=key
    it=[R(f)]; i=0
    for val in pk: it.append(REP((val,),params[i])); i+=1
    for t in zk:
        if t=='3^': it.append(REP((3,),params[i])); i+=1
        elif t=='N': it.append(R(params[i])); i+=1
        elif t.startswith('('): it.append(REP(tuple(int(x) for x in t[1:-2].split(',')),params[i])); i+=1
        else: it.append(R(int(t)))
    return it

def nparams(key):
    f,pk,zk=key
    return len(pk)+sum(1 for t in zk if t=='3^' or t=='N' or t.startswith('('))

# ---------- event via explore
def tmpl_items(tm):
    out=[]
    for pat,c in tm:
        if len(pat)==1 and c==Lin(1): out.append(R(pat[0])); continue
        if all(x.is_const() for x in pat):
            if c.is_const() and not all(x.k in (2,3) for x in pat):
                out+=[R(x) for x in pat]*c.k; continue
            out.append(REP(tuple(x.k for x in pat), c)); continue
        if c==Lin(1):
            out+= [R(x) for x in pat]; continue
        raise ValueError(f"template {pat}^{c}")
    return out

import itertools
from tmpl import concrete_cells, cells_to_runs
def tm_eval(tm, env):
    out=[]
    for pat,c in tm:
        k=c.subs(env)
        if k<0: return None
        vals=[x.subs(env) for x in pat]
        if any(x<0 for x in vals): return None
        out+=vals*k
    return out
def check_tm(tm, toks, vs, lim=4):
    """returns None if ok, else a var whose small values break it"""
    for v in vs:
        for val in range(lim):
            for t in range(3):
                env={x:(val if x==v else [5,8,13][t]+ (hash(x)%3)) for x in vs}
                cells,_=concrete_cells(toks,env)
                r,op=cells_to_runs(cells)
                if tm_eval(tm,env)!=r: return v
    return None
def event_leaves_cfg(cfg, conds=(), depth=0):
    res=EX.explore(cfg, conds)
    out=[]
    for cnd,st,r,c in res:
        if r!='ok':
            out.append((cnd,r,None,c)); continue
        vs=sorted(c.vars()|st.vars())
        toks=canon(c.right)
        tm,(tail,op)=decode(toks,vs)
        bad = check_tm(tm,toks,vs) if tm is not None else (vs[0] if vs else None)
        if bad is None and tm is not None:
            out.append((cnd,'ok',tmpl_items(tm),c)); continue
        if bad is None or depth>8:
            out.append((cnd,'FITFAIL',None,c)); continue
        v2=EX.newvar(bad)
        for cc,e in ((f"{bad}=0",Lin(0)),(f"{bad}={v2}+1",Lin(v2)+1)):
            out+=event_leaves_cfg(EX.subst_cfg(st,bad,e), cnd+(cc,), depth+1)
    return out
def event_leaves(items):
    return event_leaves_cfg(Config.parse(to_tape(items)))
