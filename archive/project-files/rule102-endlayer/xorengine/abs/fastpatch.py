"""memoize pure helpers and cons for absgraph2"""
import functools, absint, absgraph as AG, absgraph2 as A2
for name in ('reps','odd','regular','cls','half_ones','scls'):
    f=getattr(absint,name); setattr(absint,name,functools.lru_cache(None)(f))
_add=absint.add
@functools.lru_cache(None)
def addc(sc,d,sc2=None): return frozenset(_add(sc,d,sc2))
def add(sc,d,sc2=None): return addc(sc,d,sc2)
absint.add=add
for mod in (AG,A2):
    for name in ('reps','odd','regular','cls','half_ones','scls','add'):
        if hasattr(mod,name): setattr(mod,name,getattr(absint,name))
_cons=A2.Graph2.cons
def cons(self,a,ck):
    c=self.__dict__.setdefault('_cc',{})
    r=c.get((a,ck))
    if r is None:
        r=_cons(self,a,ck); c[(a,ck)]=r
    return r
A2.Graph2.cons=cons
