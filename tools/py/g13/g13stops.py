"""Machine names and the E-stop predicate for tools/py/g13/winclosure.py (from the 9 December scratch sx.py)."""
import sys
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from bbtools.symtm import Config, run, Machine, NeedSplit, TouchContext, Halted, canon, _unroll_front
import copy
MS={'A':'1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA','B':'1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE','C':'1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB'}
EXCL=None
def estop(c):
    if c.steps.is_zero() or c.state!=4: return False
    try:
        cc=c.copy(); a=_unroll_front(cc.right)
        if a!=0: return False
        cc.right.pop(0); b=_unroll_front(cc.right)
        if b!=1: return False
    except Exception: return False
    if EXCL is not None:
        from bbtools.symtm import Blank, Rep, Ctx
        def cells_back(toks, k):
            """set of possible last-k cell tuples (None = blank boundary reached)"""
            if k==0: return {()}
            if not toks: return {None}
            t=toks[-1]
            if isinstance(t,Blank): return {None}
            if isinstance(t,Ctx): raise TouchContext(t)
            if isinstance(t,int): 
                return {(None if r is None else r+(t,)) for r in cells_back(toks[:-1],k-1)}
            out=set()
            n=t.n
            # zero copies possible?
            if not n.surely_ge(1): out|=cells_back(toks[:-1],k)
            # at least one copy: expand one copy
            rest=toks[:-1]+([Rep(t.word,n-1)] if not (n-1).is_zero() else [])
            # n-1 could be negative if n may be 0; Lin handles; guard
            w=list(t.word)
            tk=rest+w
            out|=cells_back(tk,k) if True else set()
            return out
        def norm(toks):
            return [t for t in toks]
        try:
            opts=cells_back(list(c.left),2)
        except RecursionError:
            raise NeedSplit('deep')
        res=set()
        for o in opts:
            if o is None: res.add(True)   # left end: blank only
            else: res.add(o[-1]!=0 or o[-2]!=0)
        if len(res)>1: raise NeedSplit('ambiguous stop')
        if res=={False}: return False
    return True
def sx(m,s,stop=estop):
    M=Machine.parse(MS[m]); c=Config.parse(s)
    try:
        f=run(M,c,stop,max_moves=20000,rotate=True)
        f.left=canon(f.left); f.right=canon(f.right)
        return f
    except Exception as e: return type(e).__name__+': '+str(e)
if __name__=='__main__':
    print(sx(sys.argv[1],sys.argv[2]))
