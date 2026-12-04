
import os, sys
_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(_HERE, "..", "..", "..", "..", "tools", "py"))
sys.path.insert(0, _HERE)
import sys,copy
from bbtools.symtm import *
from bbtools.machine import Machine
from symvis import runs_to_tape, decode, S
M=Machine.parse("1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC")
def subst_cfg(cfg, v, expr, mult=None):
    """substitute var v := expr (Lin) everywhere; if mult=(k), rewrite Rep(w, k*v'+c) as Rep(w*k, v')+w^c"""
    def sub(lin):
        if v not in lin.c: return lin
        a=lin.c[v]; rest=Lin(lin.k,{x:y for x,y in lin.c.items() if x!=v})
        return rest + a*expr
    def fix(seq):
        out=[]
        for t in seq:
            if isinstance(t,Rep):
                n=sub(t.n)
                if mult and v in t.n.c and t.n.c[v]==1:
                    k,(vv,)=mult
                    # n = k*vv + const + other
                    const=n.k; other={x:y for x,y in n.c.items() if x!=vv}
                    if not other and n.c.get(vv)==k and const>=0:
                        out.append(Rep(t.word*k, Lin(vv)))
                        out.extend(list(t.word)*const); continue
                out.append(Rep(t.word,n))
            else: out.append(t)
        return out
    return Config(fix(cfg.left),cfg.state,fix(cfg.right),cfg.steps)
fresh=[0]
def newvar(v):
    fresh[0]+=1; return f"{v[0]}{fresh[0]}"
def _head0(cfg):
    r=cfg.right
    while r and isinstance(r[0],Rep) and r[0].n.is_zero(): r=r[1:]
    if not r: return False
    t=r[0]
    if isinstance(t,int): return t==0
    if isinstance(t,Blank): return True
    if isinstance(t,Rep): return t.word[0]==0 and t.n.surely_ge(1)
    return False
def visit_stop():
    n=[0]
    def stop(cfg):
        n[0]+=1
        return n[0]>1 and cfg.state==3 and canon(cfg.left)==[Blank()] and _head0(cfg)
    return stop
def explore(start, conds=(), depth=0, tried=None, maxm=200000):
    tried=tried or {}
    c=start.copy()
    try:
        run(M,c,visit_stop(),max_moves=maxm,rotate=True)
        return [(conds,start,'ok',c)]
    except NeedSplit as e:
        rep=e.args[0]; vs=list(rep.n.vars())
        if not vs or depth>6: return [(conds,start,'needsplit-stuck '+str(rep),c)]
        v=vs[0]; t=tried.get(v,0)
        out=[]
        if t<1:  # doubling
            v2=newvar(v)
            for r in (0,1):
                e2=2*Lin(v2)+r
                st=subst_cfg(start,v,e2,mult=(2,(v2,)))
                out+=explore(st,conds+(f"{v}={e2}",),depth+1,{**tried,v2:1},maxm)
            return out
        else:
            v2=newvar(v)
            out+=explore(subst_cfg(start,v,Lin(0)),conds+(f"{v}=0",),depth+1,tried,maxm)
            out+=explore(subst_cfg(start,v,Lin(v2)+1),conds+(f"{v}={v2}+1",),depth+1,{**tried,v2:t},maxm)
            return out
    except TouchContext as e:
        return [(conds,start,'touch '+str(e),c)]
    except Halted as e:
        return [(conds,start,'HALT',c)]
if __name__=="__main__":
    spec=sys.argv[1]
    s="0^inf D> 0 "+runs_to_tape(spec)+("" if spec.endswith('R') else " 0^inf")
    for conds,st,res,c in explore(Config.parse(s)):
        print(conds,res,c.steps,'|',decode(canon(c.right)))
