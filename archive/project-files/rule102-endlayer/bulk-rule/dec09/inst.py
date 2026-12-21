from load import *
from endlaws import law, ones
import functools, sys, collections
M=FastModel(MACHINES[0])
def cls(x):
    if x is None: return None
    m,s=x
    c = m if m<=4 else ('B%d'%(m%4))
    return (c,s)
class Halt(Exception): pass
memo={}
def ev(t):
    """(G(t) by the laws, frozenset of law instances used)"""
    if t in memo: return memo[t]
    inst=set()
    if len(t)==1:
        m=t[0][0]; r=(ones((m-1)//2)+((2,3),(2,END)) if m%2 else ones(m//2)+((2,END),)); inst.add(('last',cls(t[0])))
    elif len(t)==2 and regular(t[0]) and t[1][1]==END:
        (a,_),(m,_)=t; r=ones((a-1)//2)+((m+2,3),(2,END)); inst.add(('pair$',cls(t[1])))
    else:
        k=2 if regular(t[0]) else 1
        p,y=t[:k],t[k:]
        key=('second' if k==2 else 'first', cls(p[-1]), cls(y[0]) if y else None)
        class Rec:
            def G(self,w):
                g,i=ev(w); inst.update(i)
                if isinstance(g,str): raise Halt(g)
                return g
        try:
            rr=law(Rec(),p,y)
        except Halt:
            inst.add(key); memo[t]=('HALT',frozenset(inst)); return memo[t]
        inst.add(key)
        if rr is None:
            g=M.G(t); inst.add(('UNCOVERED',)+key[1:]); r=g
        else:
            r=rr[1]
            if rr[0]=='halt': inst.add(('HALTLAW',)+key[1:])
    memo[t]=(r,frozenset(inst)); return memo[t]
