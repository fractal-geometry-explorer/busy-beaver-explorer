"""Every time the exact sweep-map simulator (sweepmap.py) has to fall back to plain steps because the recursion
reaches the left end, record the base call: the leftmost block (junk), the elements popped before the failure, and
the tail j. Prints count, first step, junk, popped, j.

usage (from this folder): python3 basecalls.py MACHINE STEPS
"""
import sys, collections
import sweepmap as S
class E2(S.Engine):
    def __init__(s,m):
        super().__init__(m); s.events=collections.Counter(); s.first={}
    def _W(self, j):
        got=[]
        try:
            m=self._pop(); got.append(m)
            x=self._pop(); got.append(x)
        except S._Base:
            # left junk: from lo to ptr
            q=self.ptr
            lo=self.lo
            junk=bytes(self.tape[lo:q+1])
            s=''.join('1' if c else '0' for c in junk).lstrip('0')
            key=(s, tuple(got), j)
            self.events[key]+=1
            if key not in self.first: self.first[key]=self.steps
            raise
        self.stack.append(x); self.stack.append(m)  # push back and use original
        return super()._W(j)
m=sys.argv[1]; N=float(sys.argv[2])
e=E2(m); r=e.run(N)
print(r, e.steps, e.jumps, e.plain)
for k,v in sorted(e.events.items(), key=lambda kv:e.first[kv[0]]):
    print(v, e.first[k], 'junk=%s'%(k[0] if len(k[0])<80 else k[0][:40]+'...'+k[0][-30:]), 'popped=',k[1],'j=',k[2])
