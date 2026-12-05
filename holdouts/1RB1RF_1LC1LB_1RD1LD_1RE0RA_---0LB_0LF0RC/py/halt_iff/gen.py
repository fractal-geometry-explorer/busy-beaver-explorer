"""Generate the Lean files of the halts-iff of 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC (lean/EvRules.lean,
EvState.lean, EvEvents.lean, EvLeaves.lean, EvIff.lean; EvBase.lean is written by hand).

An event is a visit of the left end whose run list does not start with a part that a visit eats (a run of 4 or
more, or a run 1 and then a run of at least 1, after the first run and its 2s and 3s).  evmap.py computes, for a
shape of event with symbolic parameters, the symbolic run to the next event (explore.py, with symtm) and the
visits that eat the front of the list (consume); shapes.py finds the 13 shapes reached from the first event.  This
file turns each case into Lean: the run to the next event (a symtm proof), the eating visits as the lemmas of
EvBase.lean, and the event map `next` with its case split.

usage: python3 py/halt_iff/gen.py   (writes into lean/)
"""
import os, sys
_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(_HERE, "..", "..", "..", "..", "tools", "py"))
sys.path.insert(0, _HERE)
import re
from evmap import *
import evmap
import explore as EX
from bbtools.symtm import prove, Config, run, parse_lin, Lin, Rep, canon, STATES, _unroll_front
from bbtools.machine import Machine
MSTR="1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC"
MACH=Machine.parse(MSTR)
from shapes import shapes
_trans, A = shapes()
KEYS=list(A.keys())
LET='npabcdeghijkmqrstuvw'

def lean_lin(x):
    return x.lean()

# ---------------- tapes
def bits_word(pat):
    w=[]
    for r in pat: w+= [False]+[True]*r
    return '['+', '.join('true' if b else 'false' for b in w)+']'
def T(items, tail='blank'):
    acc=tail
    for it in reversed(items):
        if it[0]=='r':
            v=it[1]
            if v.is_const():
                inner=acc
                for _ in range(v.k): inner=f"cons true ({inner})"
                acc=f"cons false ({inner})"
            else:
                acc=f"cons false (rep ({lean_lin(v)}) [true] ({acc}))"
        else:
            if it[2].is_zero(): continue
            acc=f"rep ({lean_lin(it[2])}) {bits_word(it[1])} ({acc})"
    return acc

def yterm(f, P, Rest, tail='blank'):
    B=flat_blocks(P)
    x=Lin(0); y=Lin(0)
    vals=[b[0] for b in B]
    if vals==[2,3]: x,y=B[0][1],B[1][1]
    elif vals==[3]: y=B[0][1]
    elif vals==[2]: x=B[0][1]
    elif vals==[]: pass
    else: raise ValueError(f"P shape {vals}")
    if f==3: return f"Y ({lean_lin(x)}) ({lean_lin(y)}) ({T(Rest,tail)})"
    assert f==4 and x.is_zero(), (f,B)
    return f"Y4 ({lean_lin(y)}) ({T(Rest,tail)})"

# ---------------- keys
def key_params(ki):
    """Lean arg names and the Lin of each key param (consts baked in)"""
    key=KEYS[ki]; a=A[key]
    names=[]; params=[]
    for i,(kind,v) in enumerate(a):
        if kind=='C': params.append(Lin(v))
        else:
            nm=LET[i]; names.append(nm); params.append(Lin(nm)+v)
    return names, params
def key_cfg_term(ki, params):
    key=KEYS[ki]
    items=key_items(key, params)
    f=items[0][1].k
    i=1; x=Lin(0); y=Lin(0)
    if i<len(items) and items[i][0]=='rep' and items[i][1]==(2,): x=items[i][2]; i+=1
    if i<len(items) and items[i][0]=='rep' and items[i][1]==(3,): y=items[i][2]; i+=1
    if f==3: return f"Y ({lean_lin(x)}) ({lean_lin(y)}) ({T(items[i:])})"
    assert x.is_zero()
    return f"Y4 ({lean_lin(y)}) ({T(items[i:])})"
def key_doc(ki):
    key=KEYS[ki]; names,params=key_params(ki)
    f,pk,zk=key
    parts=[str(f)]; i=0
    for val in pk: parts.append(f"{val}^({params[i]})"); i+=1
    for t in zk:
        if t=='3^': parts.append(f"3^({params[i]})"); i+=1
        elif t=='N': parts.append(f"({params[i]})"); i+=1
        else: parts.append(t)
    return ' '.join(p.replace('^(1)','').replace('3^(0)','') for p in parts if p!='3^(0)')

# ---------------- leaves
def ev_leaves(cfg, conds=(), depth=0):
    res=EX.explore(cfg, conds)
    out=[]
    for cnd,st,r,c in res:
        if r!='ok':
            out.append((cnd,r,None,c,st)); continue
        vs=sorted(c.vars()|st.vars())
        toks=canon(c.right)
        tm,(tail,op)=decode(toks,vs)
        bad = check_tm(tm,toks,vs) if tm is not None else (vs[0] if vs else None)
        if bad is None and tm is not None:
            out.append((cnd,'ok',tmpl_items(tm),c,st)); continue
        assert bad is not None and depth<=8, 'FITFAIL'
        v2=EX.newvar(bad)
        for cc,e in ((f"{bad}=0",Lin(0)),(f"{bad}={v2}+1",Lin(v2)+1)):
            out+=ev_leaves(EX.subst_cfg(st,bad,e), cnd+(cc,), depth+1)
    return out

def items_tape_str(items):
    return to_tape(items)

def compute_leaves(ki):
    key=KEYS[ki]; names,params=key_params(ki)
    items=key_items(key,params)
    start=Config.parse(to_tape(items))
    out=[]
    for cnd,r,oi,c,st in ev_leaves(start):
        if r=='HALT':
            out.append(dict(conds=cnd,conds2=(),kind='EVHALT',oi=None,c=c,st=st)); continue
        assert r=='ok', r
        f=oi[0][1]; assert oi[0][0]=='r' and f.is_const() and f.k in (3,4)
        for cnd2,res,log in consume_all(f.k,[],oi[1:]):
            d=dict(conds=cnd,conds2=cnd2,oi=oi,c=c,st=st)
            if res[0]=='HALT': d['kind']='CHALT'
            else:
                _,f2,P2,Z2=res
                k2,p2=evkey(f2,P2,Z2)
                d['kind']='EV'; d['k2']=k2; d['p2']=p2
            out.append(d)
    return names,params,out

def chain_of(conds, names):
    """original arg -> (M,K,leafvar or None) after the substitutions"""
    cur={nm:(1,0,nm) for nm in names}
    for c in conds:
        v,e=c.split('=')
        tgt=[nm for nm,(M,K,w) in cur.items() if w==v]
        if not tgt: continue   # a var not of the key (should not happen)
        nm=tgt[0]; M,K,w=cur[nm]
        if e=='0': cur[nm]=(0,K,None); continue
        m=re.fullmatch(r'(\w+)\+1',e)
        if m: cur[nm]=(M,K+M,m.group(1)); continue
        m=re.fullmatch(r'2\*(\w+)(\+1)?',e)
        if m: r=1 if m.group(2) else 0; cur[nm]=(2*M,K+M*r,m.group(1)); continue
        raise ValueError(c)
    return cur

def guard_ok(ch, env):
    for nm,(M,K,w) in ch.items():
        v=env[nm]
        if w is None:
            if v!=K: return False
        else:
            if v<K or (v-K)%M: return False
    return True

# ---------------- consumption replay
def absorb(P, Rest):
    P=list(P); Rest=list(Rest)
    while Rest:
        it=Rest[0]
        if it[0]=='rep' and it[2].is_zero(): Rest.pop(0); continue
        if is_pass(it): P.append(Rest.pop(0)); continue
        break
    return P, Rest

def replay(f, Rest):
    """mirror of evmap.consume without splits; returns (ops, final) where ops is a list of
    dict(op, f, P, Rest (after absorption, at op time), args, f2, P2, Rest2) and final ('EV',f,P,Rest) or ('HALT',f,P)"""
    P=[]; ops=[]
    while True:
        P,Rest=absorb(P,Rest)
        if not Rest: return ops, ('HALT',f,P)
        s=Rest[0]
        if s[0]=='rep':
            k=s[2]; assert k.surely_ge(1), s
            if s[1]==(3,1):
                Rest=[R(3), REP((1,3),k-1), R(1)]+Rest[1:]; continue
            if s[1]==(1,3) and not k.is_const():
                assert all(a%2==0 for a in k.c.values())
                par=k.k%2
                j=Lin((k.k-par)//2,{v:a//2 for v,a in k.c.items()})
                assert j.surely_ge(1)
                newRest=([R(1),R(3)] if par else [])+Rest[1:]
                P2=[REP((2,),3*j-1), R(g(f))]+P+[REP((3,),3*j)]
                ops.append(dict(op='pairs',f=f,P=P,Rest=Rest,j=j,par=par,X=newRest,f2=3,P2=P2,Rest2=newRest))
                f=3; P=P2; Rest=newRest; continue
            Rest=[R(x) for x in s[1]]+([REP(s[1],k-1)] if not (k-1).is_zero() else [])+Rest[1:]
            continue
        v=s[1]
        if v.is_const() and v.k==0: return ops, ('EV',f,P,Rest)
        if v.is_const() and v.k==1:
            if len(Rest)==1: return ops, ('EV',f,P,Rest)
            t=Rest[1]
            if t[0]=='rep':
                k=t[2]
                if k.is_zero(): Rest=[Rest[0]]+Rest[2:]; continue
                assert k.surely_ge(1)
                if t[1]==(3,):
                    q=k
                    P2=[REP((2,),2*q-1), R(g(f))]+P+[REP((3,),q)]
                    newRest=[R(1)]+Rest[2:]
                    ops.append(dict(op='eats',f=f,P=P,Rest=Rest,q=q,X=Rest[2:],f2=3,P2=P2,Rest2=newRest))
                    f=3; P=P2; Rest=newRest; continue
                Rest=[Rest[0]]+[R(x) for x in t[1]]+([REP(t[1],k-1)] if not (k-1).is_zero() else [])+Rest[2:]
                continue
            M=t[1]
            if M.is_const() and M.k==0: return ops, ('EV',f,P,Rest)
            assert M.surely_ge(1)
            P2=[R(g(f))]+P; newRest=[R(M+2)]+Rest[2:]
            ops.append(dict(op='mark',f=f,P=P,Rest=Rest,M=M,S=Rest[2:],f2=3,P2=P2,Rest2=newRest))
            f=3; P=P2; Rest=newRest; continue
        assert all(a%4==0 for a in v.c.values())
        c=v.k%4
        m=Lin((v.k-c)//4,{x:a//4 for x,a in v.c.items()})
        assert m.surely_ge(1)
        P2=[REP((2,),m-1), R(g(f))]+P+[REP((3,),m)]
        newRest=[R(c)]+Rest[1:]
        ops.append(dict(op='grow',f=f,P=P,Rest=Rest,m=m,c=c,v=v,S=Rest[1:],f2=3,P2=P2,Rest2=newRest))
        f=3; P=P2; Rest=newRest

def subst_all(items, conds):
    for c in conds:
        v,e=c.split('=')
        items=subst_items(items, v, parse_lin(e))
    return items

import bbtools.symtm as TT
TT.MAX_CARRY=8
from bbtools.symtm import cfg_term
NK=len(KEYS)
LV={ki: compute_leaves(ki) for ki in range(NK)}

def L(x): return lean_lin(x)
def P_(x): return f"({L(x)})"

# ---------- decision tree
def build_tree(leaves):
    """leaves: list of (seq_of_conds, payload). returns ('leaf',payload) or ('split',var,kind,left,right,(vl,vr))"""
    if len(leaves)==1 and not leaves[0][0]:
        return ('leaf',leaves[0][1])
    firsts=set(l[0][0].split('=')[0] for l in leaves)
    assert len(firsts)==1 and all(l[0] for l in leaves), leaves
    v=firsts.pop()
    left=[];right=[];vl=vr=None;kind=None
    for seq,pl in leaves:
        e=seq[0].split('=')[1]
        if e=='0': kind2='z'; left.append((seq[1:],pl))
        elif re.fullmatch(r'(\w+)\+1',e): kind2='z'; vr=e[:-2]; right.append((seq[1:],pl))
        elif re.fullmatch(r'2\*(\w+)',e): kind2='p'; vl=e[2:]; left.append((seq[1:],pl))
        elif re.fullmatch(r'2\*(\w+)\+1',e): kind2='p'; vr=e[2:-2]; right.append((seq[1:],pl))
        else: raise ValueError(e)
        assert kind in (None,kind2); kind=kind2
    assert left and right, (v, leaves)
    if kind=='p':
        # both sides should use one var name for the half
        return ('split',v,'p',build_tree(left),build_tree(right),(vl,vr))
    return ('split',v,'z',build_tree(left),build_tree(right),(None,vr))

def leaf_args(ki, ch):
    names,_,_=LV[ki]
    out=[]
    for nm in names:
        M,K,w=ch[nm]
        out.append(str(K) if w is None else L(M*Lin(w)+K))
    return out

def outs_args(kj, p2):
    _,params,_=LV[kj]
    key=KEYS[kj]; a=A[key]
    res=[]
    assert len(p2)==len(a),(kj,p2,a)
    for (kind,v),x in zip(a,p2):
        if kind=='C': assert x==Lin(v),(x,v)
        else:
            d=x-Lin(v); res.append(d)
    return res

def lin_in_args(x, ch):
    """Lean text of Lin x over leaf vars, written with the key args"""
    inv={}
    for nm,(M,K,w) in ch.items():
        if w is not None:
            t=nm if K==0 else f"({nm} - {K})"
            if M!=1: t=f"({t} / {M})"
            inv[w]=t
    parts=[]
    for v,a in sorted(x.c.items()):
        t=inv[v]
        parts.append(t if a==1 else f"{a} * {t}")
    if x.k or not parts: parts.append(str(x.k))
    return " + ".join(parts)

def xy(P):
    B=flat_blocks(P); vals=[b[0] for b in B]
    x=Lin(0); y=Lin(0)
    if vals==[2,3]: x,y=B[0][1],B[1][1]
    elif vals==[3]: y=B[0][1]
    elif vals==[2]: x=B[0][1]
    elif vals==[]: pass
    else: raise ValueError(f"P shape {vals}")
    return x,y

def ones(c, tail):
    return f"rep ({L(c)}) [true] ({tail})"

def op_lean(o):
    """(lemma term, lemma input-side pre-tactic, output text)"""
    f=o['f']; x,y=xy(o['P'])
    pre=[]
    if o['op']=='grow':
        m=o['m']; c=Lin(o['c']); v=o['v']; X=ones(c,T(o['S']))
        if f==3:
            term=f"grows {P_(m)} {P_(x)} {P_(y)} ({X})"; mm=P_(m)
            out=f"Y ({L(x+m)}) ({L(y+m)}) (cons false ({X}))"
        else:
            assert x.is_zero(); m1=m-1
            term=f"grows4 {P_(m1)} {P_(y)} ({X})"; mm=f"({L(m1)} + 1)"
            out=f"Y ({L(m1)}) ({L(y+m1+2)}) (cons false ({X}))"
        if not v.is_const():
            pre.append(f"rw [← run4e (v := {L(v)}) {mm} {P_(c)} (by omega)]")
    elif o['op']=='mark':
        M=o['M']; X=ones(M-1,T(o['S']))
        if f==3:
            term=f"mark3 {P_(x)} {P_(y)} ({X})"
            out=f"Y ({L(x+1)}) ({L(y)}) (cons false (cons true (cons true (cons true ({X})))))"
        else:
            assert x.is_zero()
            term=f"mark4 {P_(y)} ({X})"
            out=f"Y 0 ({L(y+1)}) (cons false (cons true (cons true (cons true ({X})))))"
        term=f"({term}).star"
    elif o['op']=='eats':
        q=o['q']; X=T(o['X'])
        if f==3:
            term=f"eats {P_(q)} {P_(x)} {P_(y)} ({X})"
            out=f"Y ({L(x+2*q)}) ({L(y+q)}) (cons false (cons true ({X})))"
        else:
            assert x.is_zero(); q1=q-1
            term=f"eats4 {P_(q1)} {P_(y)} ({X})"
            out=f"Y ({L(2*q1+1)}) ({L(y+q1+2)}) (cons false (cons true ({X})))"
    elif o['op']=='pairs':
        j=o['j']; X=T(o['X'])
        if f==3:
            term=f"pairs {P_(j)} {P_(x)} {P_(y)} ({X})"
            pre.append(f"rw [show 2 * {P_(j)} = {L(2*j)} from by omega]")
            out=f"Y ({L(x+3*j)}) ({L(y+3*j)}) ({X})"
        else:
            assert x.is_zero(); j1=j-1
            term=f"pairs4 {P_(j1)} {P_(y)} ({X})"
            pre.append(f"rw [show 2 * ({L(j1)} + 1) = {L(2*j)} from by omega]")
            out=f"Y ({L(3*j1+2)}) ({L(y+3*j1+4)}) ({X})"
    else: raise ValueError(o['op'])
    return term, pre, out

def subst_lin_conds(x, conds):
    for c in conds:
        v,e=c.split('=')
        x=subst_lin(x, v, parse_lin(e))
    return x

BR_A="simp only [cfg, Y, Y4] <;> ev_eq"
BR="simp only [Y, Y4] <;> ev_eq"

def ev_name(ki, conds):
    return EVN[(ki,conds)]
EVN={}; EVTXT=[]
def ensure_ev(ki, d):
    key=(ki,d['conds'])
    if key in EVN: return EVN[key]
    nm=f"ev{ki}_{len([k for k in EVN if k[0]==ki])}"
    st=d['st']; c=d['c']
    if d['kind']=='EVHALT':
        # run to the halting config
        from bbtools.symtm import run as srun, Halted as SH
        fin=st.copy()
        E=STATES.index('E')
        def is_halt(cf):
            if cf.state!=E or cf.steps.is_zero(): return False
            rr=list(cf.right)
            try: return _unroll_front(rr)==0
            except Exception: return False
        srun(MACH, fin, is_halt, max_moves=200000, rotate=True)
        c=fin
    # shrink constant offsets (large ones make the kernel slow): v := v - dv where the run still works
    shift={}
    for v in sorted(st.vars()):
        lo=min([t.n.k for t in list(st.left)+list(st.right) if isinstance(t,Rep) and v in t.n.c]+[10**9])
        best=0
        for dv in range(lo,0,-1):
            try:
                st2=EX.subst_cfg(st,v,Lin(v)-dv); c2=EX.subst_cfg(c,v,Lin(v)-dv)
                prove(MSTR,nm,st2,c2,rotate=True,count_first=True,max_seg=60)
                best=dv; break
            except Exception: pass
        if best:
            st=EX.subst_cfg(st,v,Lin(v)-best); c=EX.subst_cfg(c,v,Lin(v)-best); shift[v]=best
    # rename the variables away from the proof's hypothesis names (c2, h3, ...)
    ren={}
    for v in sorted(st.vars()|c.vars()):
        ren[v]=v+"'"
        st=EX.subst_cfg(st,v,Lin(v+"'")); c=EX.subst_cfg(c,v,Lin(v+"'"))
    txt,fin=prove(MSTR,nm,st,c,rotate=True,count_first=True,max_seg=60,
                  doc=f"Shape k{ki}, case {' '.join(d['conds']) or 'all'}: the run to the next event.")
    back={b:a for a,b in ren.items()}
    vs=[back[v] for v in sorted(st.vars()|c.vars())]
    EVN[key]=(nm,vs,shift)
    EVTXT.append(txt)
    return EVN[key]

def sub_text(args, v, rep):
    return [re.sub(r'\b'+re.escape(v)+r'\b', rep, a) for a in args]

def leaf_vars(args):
    vs=[]
    for a in args:
        for t in re.findall(r'[A-Za-z_]\w*', a):
            if t not in vs: vs.append(t)
    return vs

LEAFTXT=[]
def leaf_thm(ki, j, d, args):
    """theorem Lk_j: Lands' (cfg (S.kI args)) (next (S.kI args))"""
    nm=f"L{ki}_{j}"
    vs=leaf_vars(args)
    names=LV[ki][0]
    ch=chain_of(d['conds']+d['conds2'], names)
    S_=f"S.k{ki} {' '.join('('+a+')' for a in args)}"
    lines=[f"theorem {nm}{' ('+' '.join(vs)+' : Nat)' if vs else ''} : Lands' (cfg ({S_})) (next ({S_})) := by"]
    evn,evvs,shift=ensure_ev(ki,d)
    evargs=' '.join(P_(subst_lin_conds(Lin(v)+shift.get(v,0),d['conds2'])) for v in evvs)
    if d['kind']=='EVHALT':
        lines.append(f"  have hn : next ({S_}) = none := by simp (disch := omega) only [next, if_pos, if_neg, ↓reduceIte]")
        lines.append(f"  rw [hn]")
        lines.append(f"  exact halts_at ({evn} {evargs}) (by {BR_A}) rfl")
        return nm,vs,"\n".join(lines)+"\n"
    oi=subst_all(d['oi'], d['conds2'])
    f=oi[0][1].k
    P0,R0=absorb([],oi[1:])
    cur=yterm(f,P0,R0)
    ops,fin=replay(f,oi[1:])
    lines.append(f"  have h0 : Plus' (cfg ({S_})) ({cur}) :=")
    lines.append(f"    plus_of ({evn} {evargs}) (by {BR_A}) (by {BR})")
    hs=[]
    for i,o in enumerate(ops):
        term,pre,out=op_lean(o)
        lines.append(f"  have h{i+1} : Star' ({cur}) ({out}) :=")
        lines.append(f"    star_eq ({term}) (by simp only [Y, Y4, four]; {'; '.join(pre+['ev_eq'])}) (by congr 1 <;> omega)")
        hs.append(f"h{i+1}"); cur=out
    if fin[0]=='HALT':
        _,ff,PP=fin; assert ff==3
        x,y=xy(PP)
        tgt=f"Y {P_(x)} {P_(y)} blank"
        lines.append(f"  have hF : Star' ({cur}) ({tgt}) := star_eq (Star.refl _) rfl (by {BR})")
        chain="hF"
        for h in reversed(hs): chain=f"Star.trans {h} ({chain})"
        lines.append(f"  have hn : next ({S_}) = none := by simp (disch := omega) only [next, if_pos, if_neg, ↓reduceIte]")
        lines.append(f"  rw [hn]")
        lines.append(f"  exact Halts.pre (h0.trans_star ({chain})).star (halt3 {P_(x)} {P_(y)})")
        return nm,vs,"\n".join(lines)+"\n"
    kj=KEYS.index(d['k2'])
    oa=outs_args(kj,d['p2'])
    T_=f"S.k{kj} {' '.join(P_(a) for a in oa)}"
    lines.append(f"  have hF : Star' ({cur}) (cfg ({T_})) := star_eq (Star.refl _) rfl (by simp only [cfg, Y, Y4] <;> ev_eq)")
    chain="hF"
    for h in reversed(hs): chain=f"Star.trans {h} ({chain})"
    lines.append(f"  have hn : next ({S_}) = some ({T_}) := by")
    lines.append(f"    simp (disch := omega) only [next, if_pos, if_neg, ↓reduceIte, Option.some.injEq, S.k{kj}.injEq, and_true, true_and] <;>")
    lines.append(f"      omega")
    lines.append(f"  rw [hn]")
    lines.append(f"  exact ⟨_, h0.trans_star ({chain}), rfl⟩")
    return nm,vs,"\n".join(lines)+"\n"

def _nx_text(ki, tree):
    names=LV[ki][0]
    ch0={nm:(1,0,nm) for nm in names}
    def nx(node, ch, ind):
        sp="  "*ind
        if node[0]=='leaf':
            j,d=node[1]
            if d['kind']!='EV': return f"{sp}none"
            kj=KEYS.index(d['k2']); oa=outs_args(kj,d['p2'])
            return f"{sp}some (.k{kj} {' '.join('('+lin_in_args(a,ch)+')' for a in oa)})"
        _,v,kind,l,r,(vl,vr)=node
        nm=[k for k,(M,K,w) in ch.items() if w==v]; assert len(nm)==1,(v,ch); nm=nm[0]
        M,K,_=ch[nm]
        if kind=='z':
            cond=f"{nm} = {K}"
            cl={**ch,nm:(0,K,None)}; cr={**ch,nm:(M,K+M,vr)}
        else:
            t=nm if K==0 else f"({nm} - {K})"
            if M!=1: t=f"({t} / {M})"
            cond=f"{t} % 2 = 0"
            cl={**ch,nm:(2*M,K,vl)}; cr={**ch,nm:(2*M,K+M,vr)}
        return f"{sp}if {cond} then\n{nx(l,cl,ind+1)}\n{sp}else\n{nx(r,cr,ind+1)}"
    return f"  | .k{ki} {' '.join(names)} =>\n{nx(tree,ch0,2)}"

def gen_key(ki):
    names,params,lv=LV[ki]
    seqs=[(d['conds']+d['conds2'],(j,d)) for j,d in enumerate(lv)]
    tree=build_tree(seqs)
    ch0={nm:(1,0,nm) for nm in names}
    nxt=_nx_text(ki,tree)
    # leaves and hstep
    thms=[]
    cnt=[0]
    def hs(node, ch, ind):
        sp="  "*ind
        if node[0]=='leaf':
            j,d=node[1]
            args=leaf_args(ki,ch)
            nm,vs,txt=leaf_thm(ki,j,d,args)
            thms.append(txt)
            obt=[]
            for a_,(M,K,w) in ch.items():
                if w is None: obt.append(f"{sp}obtain rfl : {a_} = {K} := by omega")
                elif not (M==1 and K==0):
                    obt.append(f"{sp}obtain ⟨{w}, rfl⟩ : ∃ w, {a_} = {L(M*Lin('w')+K)} := ⟨({a_} - {K}) / {M}, by omega⟩")
            return "\n".join(obt+[f"{sp}exact {nm} {' '.join(vs)}"])
        _,v,kind,l,r,(vl,vr)=node
        nm=[k for k,(M,K,w) in ch.items() if w==v]; assert len(nm)==1; nm=nm[0]
        M,K,_=ch[nm]
        cnt[0]+=1; h=f"g{cnt[0]}"
        if kind=='z':
            cond=f"{nm} = {K}"
            cl={**ch,nm:(0,K,None)}; cr={**ch,nm:(M,K+M,vr)}
        else:
            t=nm if K==0 else f"({nm} - {K})"
            if M!=1: t=f"({t} / {M})"
            cond=f"{t} % 2 = 0"
            cl={**ch,nm:(2*M,K,vl)}; cr={**ch,nm:(2*M,K+M,vr)}
        return f"{sp}by_cases {h} : {cond}\n{sp}·\n{hs(l,cl,ind+1)}\n{sp}·\n{hs(r,cr,ind+1)}"
    body=hs(tree,{nm:(1,0,nm) for nm in names},1)
    stp=f"theorem step{ki} ({' '.join(names)} : Nat) : Lands' (cfg (S.k{ki} {' '.join(names)})) (next (S.k{ki} {' '.join(names)})) := by\n{body}\n"
    return nxt, thms, stp

HDR="""import Machine
import EvBase
import TM.MapOrbit
"""
def emit(keys_for_proofs, outdir):
    cons=[]; cfgs=[]; nexts=[]; allthm=[]; steps=[]
    for ki in range(NK):
        names,params,_=LV[ki]
        cons.append(f"  /-- `{key_doc(ki)}` -/\n  | k{ki} ({' '.join(names)} : Nat)")
        cfgs.append(f"  | .k{ki} {' '.join(names)} => {key_cfg_term(ki, params)}")
    for ki in range(NK):
        nxt,thms,stp=gen_key(ki) if ki in keys_for_proofs else (gen_key_next_only(ki),[],None)
        nexts.append(nxt); allthm+=thms
        if stp: steps.append(stp)
    st=HDR+"""
/-! # The event map of 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC

An event is a visit of the left end (state D on the 0 left of the first run, blank tape to the left) whose run list,
after its first run and the 2s and 3s behind it, does not start with a run of 4 or more or a run 1 followed by a run of
at least 1 (those visits are eaten by `grows`, `eats`, `pairs` in `EvBase`).  `S` lists the 13 shapes of events
reached from the blank tape, `cfg` the configuration of each, and `next` the next event (`none`: the machine halts
first).  Generated by `py/halt_iff/gen.py`; do not edit by hand.
-/

namespace H279

open TM

inductive S where
""" + "\n".join(cons) + "\n\n/-- The configuration of an event. -/\ndef cfg : S → Config\n" + "\n".join(cfgs) + \
"\n\n/-- The next event, `none` if the machine halts first. -/\ndef next : S → Option S\n" + "\n".join(nexts) + \
"""

def Rel (s : S) (c : Config) : Prop := c = cfg s
abbrev Lands' := TM.Lands trans Rel

theorem par2 (w : Nat) : (∃ u, w = 2 * u) ∨ (∃ u, w = 2 * u + 1) := by
  rcases Nat.mod_two_eq_zero_or_one w with h | h
  · exact Or.inl ⟨w / 2, by omega⟩
  · exact Or.inr ⟨w / 2, by omega⟩

end H279
"""
    open(f"{outdir}/EvState.lean","w").write(st)
    ev=HDR.replace("import EvBase\n","")+"\n/-! Runs from each event to the next, generated by `py/halt_iff/gen.py`; do not edit by hand. -/\n\nnamespace H279\n\nopen TM\n\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 10000\n\n"+"\n".join(EVTXT)+"\nend H279\n"
    open(f"{outdir}/EvEvents.lean","w").write(ev)
    lv="import EvState\nimport EvEvents\n\n/-! Each case of `next`, generated by `py/halt_iff/gen.py`; do not edit by hand. -/\n\nnamespace H279\n\nopen TM\n\nset_option linter.unusedSimpArgs false\nset_option linter.deprecated false\n\n"+"\n".join(allthm)+"\n"+"\n".join(steps)+"\nend H279\n"
    open(f"{outdir}/EvLeaves.lean","w").write(lv)

def gen_key_next_only(ki):
    names,params,lv=LV[ki]
    # reuse gen_key's next part without proofs
    seqs=[(d['conds']+d['conds2'],(j,d)) for j,d in enumerate(lv)]
    tree=build_tree(seqs)
    return _nx_text(ki,tree)

RULES_TXT=[]
def gen_rules():
    thms=[]
    def P(name, s, e, doc):
        txt,fin=prove(MSTR,name,s,e,rotate=True,count_first=True,max_seg=60,doc=doc)
        thms.append(txt); pass
    P("v_grow3","0^inf D> 0 111 (011)^x 0 (1110)^y 1111 X","0^inf D> 0 111 (011)^x+1 0 (1110)^y+1 X",
      "One visit: `3 2^x 3^y (r+4) S` becomes `3 2^(x+1) 3^(y+1) r S`.")
    P("v_grow4","0^inf D> 0 1111 0 (1110)^y 1111 X","0^inf D> 0 111 0 (1110)^y+2 X",
      "One visit: `4 3^y (r+4) S` becomes `3 3^(y+2) r S`.")
    P("v_mark3","0^inf D> 0 111 (011)^x 0 (1110)^y 1 0 1 X","0^inf D> 0 111 (011)^x+1 0 (1110)^y 111 X",
      "One visit: `3 2^x 3^y 1 (M+1) S` becomes `3 2^(x+1) 3^y (M+3) S`.")
    P("v_mark4","0^inf D> 0 1111 0 (1110)^y 1 0 1 X","0^inf D> 0 111 0 (1110)^y+1 111 X",
      "One visit: `4 3^y 1 (M+1) S` becomes `3 3^(y+1) (M+3) S`.")
    RULES_TXT.append(TT.rules_file("Machine","H279",thms,
      "Single visits of 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC on run lists, generated by `py/halt_iff/gen.py`; do not edit by hand."))
    
    def prove_halt(name, s, doc):
        from bbtools.symtm import STATES
        c=Config.parse(s)
        E=STATES.index('E')
        def is_halt(cfg):
            if cfg.state!=E or cfg.steps.is_zero(): return False
            r=cfg.right
            from bbtools.symtm import _unroll_front
            rr=list(r)
            try: sym=_unroll_front(rr)
            except Exception: return False
            return sym==0
        fin=run(MACH, c.copy(), is_halt, max_moves=100000, rotate=True)
        txt,fin2=prove(MSTR,name,s,fin,rotate=True,count_first=True,max_seg=60,doc=doc)
        thms.append(txt)
    prove_halt("v_halt3","0^inf D> 0 111 (011)^x 0 (1110)^y 0^inf","The last visit: `3 2^x 3^y` and nothing after it ends in state E on a blank cell (a halt).")
    RULES_TXT.append(TT.rules_file("Machine","H279",thms,
      "Single visits of 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC on run lists, generated by `py/halt_iff/gen.py`; do not edit by hand."))
    
    return RULES_TXT[-1]

def gen_run0():
    key=KEYS[0]
    items=key_items(key,[Lin(3),Lin(6),Lin(1),Lin(2),Lin(0),Lin(1)])
    txt,fin=prove(MSTR,"run0","0^inf A> 0^inf",to_tape(items),rotate=True,count_first=True,max_seg=60,
      doc="The run from blank tape to the first event `3 2^3 3^6 2 3^2 0 4 3 1`.")
    assert str(fin.steps)=="1096"
    return txt
def gen_iff_file(outdir, run0):
    cases="\n".join(f"  | k{ki} {' '.join(LV[ki][0])} => exact step{ki} {' '.join(LV[ki][0])}" for ki in range(NK))
    txt=f"""import EvLeaves

/-!
# 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC halts if and only if the event map stops

`run0`: from blank tape the machine reaches the event `s0` (the runs `3 2^3 3^6 2 3^2 0 4 3 1`) in 1096 steps.
`hstep` (from `EvLeaves`): from every event the machine reaches the event `next` names, or halts when `next` is
`none`.  So (`halts_iff`): the machine halts from blank tape if and only if the orbit of `s0` under `next` reaches
`none`.  Generated by `py/halt_iff/gen.py`; do not edit by hand.
-/

namespace H279

open TM

set_option maxRecDepth 10000

{run0}
/-- Every event lands where `next` says. -/
theorem hstep : ∀ s c, Rel s c → Lands' c (next s) := by
  intro s c h
  subst h
  cases s with
{cases}

/-- The first event. -/
def s0 : S := .k0 0 0 0 0 0

/-- **Halts-iff.**  The machine halts from blank tape if and only if the orbit of `s0` under the event map `next`
reaches `none`. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ n, orbit next s0 n = none :=
  halts_iff_orbit ⟨1096, _, run0, by simp only [Rel, s0, cfg, Y]; cfg_rfl⟩ hstep

end H279
"""
    open(f'{outdir}/EvIff.lean','w').write(txt)


if __name__ == "__main__":
    out = os.path.join(_HERE, "..", "..", "lean")
    open(os.path.join(out, "EvRules.lean"), "w").write(gen_rules())
    emit(set(range(NK)), out)
    gen_iff_file(out, gen_run0())
    print("shapes", NK, "cases", sum(len(LV[k][2]) for k in range(NK)), "event runs", len(EVTXT))
