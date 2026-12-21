from lm4 import M4
class M5(M4):
    """M4 with fresh fills memoized: a fresh fill clears the deeper levels, so its result depends only on g."""
    def __init__(self): super().__init__(); self.memo={}; self.nolog=True
    def fill(self, g, lvl):
        p=self.pend.get(lvl)
        if p and p[1]>0: return M4.fill(self,g,lvl)
        r=self.memo.get(g)
        if r is not None:
            z,owed,st=r
            for l in [l for l in self.pend if l>=lvl]: del self.pend[l]
            for dl,v in st.items(): self.pend[lvl+dl]=v
            return z,owed
        z,owed=M4.fill(self,g,lvl)
        self.memo[g]=(z,owed,{l-lvl:v for l,v in self.pend.items() if l>=lvl})
        return z,owed
