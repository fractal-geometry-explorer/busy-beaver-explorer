class M4:
    """death gap 2s+2; a fresh unit starts 6 zeros in; a pending leaf starts o zeros in;
    a leaf cut with 6 zeros left eats the block: it finishes on the block's ones and dies at once."""
    def __init__(self): self.pend={}; self.calls=0; self.log=[]; self.eats=[]
    def _log(self,x):
        if not getattr(self,'nolog',False): self.log.append(x)
    def fill(self, g, lvl):
        self.calls+=1
        if self.calls>10**9: raise RuntimeError('too many calls')
        p=self.pend.pop(lvl,None)
        if p and p[1]>0:
            o,a,b,s=p
            self._log((lvl,'P',a,b,g-o))
            if o+6*a+6<=g:
                pos=o+6*a; d=self.death(s,lvl,b+3*a); leaf=(3*a+b+2-d,0); pos+=10
            else:
                return self.cut(g,o,a,b,s,lvl)
        else:
            pos=6; leaf=(1,0)
            for l in [l for l in self.pend if l>lvl]: del self.pend[l]   # a fresh unit: deeper pendings are frozen
        while True:
            f,b=leaf
            if f<=0: raise RuntimeError('leaf %d'%f)
            self._log((lvl,'L',f,b,g-pos))
            if pos+6*f+6<=g:
                pos+=6*f; d=self.death(f,lvl,b+3*f); leaf=(3*f+b+2-d,0); pos+=10
            else:
                return self.cut(g,pos,f,b,f,lvl)
    def cut(self,g,pos,f,b,s,lvl):
        z=6+((g-pos)%6); k=(g-pos-z)//6
        if k>0: self._log((lvl,'C',f-k,b+3*k,z))
        self.pend[lvl]=(z-4,f-k-(z-4),b+3*k+z,s)
        return z,f-k
    def death(self,s,lvl,B=None):
        if 2*s-4<=0: return 0
        z1,owed=self.fill(2*s+2,lvl+1)
        if z1!=6: return 0
        # eaten: the cut leaf finishes on the ones and dies
        p=self.pend.pop(lvl+1,None)
        self._log((lvl+1,'E',owed))
        self.eats.append((lvl+1,owed,B))
        if p: self.death(p[3],lvl+1)
        return owed

def epoch(m, A, shift=True):
    """one epoch: the top gap of 2A+2 zeros filled at level 1; returns the next A"""
    z, owed = m.fill(2*A+2, 1)
    if z != 6: return 3*A+2
    p = m.pend.pop(1, None); m._log((1,'E',owed)); m.eats.append((1, owed, 3*A))
    if p: m.death(p[3], 1)
    if shift: m.pend = {l-1: v for l, v in m.pend.items() if l > 1}
    return 3*A+2-owed
