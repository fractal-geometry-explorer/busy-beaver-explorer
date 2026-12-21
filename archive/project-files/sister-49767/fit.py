"""Fit a family of strings S(s) (s = s0, s0+1, ...) to a template  P (W)^(a s + b) Q  (one repeated block)."""
def fit(strs, s0):
    """strs: list of strings for s = s0, s0+1, ...; returns (P, W, a, b, Q) or None"""
    L=[len(x) for x in strs]
    d=L[1]-L[0]
    if any(L[i+1]-L[i]!=d for i in range(len(L)-1)): return None
    if d==0:
        return (strs[0],'',0,0,'') if all(x==strs[0] for x in strs) else None
    for per in sorted({p for p in range(1,d+1) if d%p==0}, key=lambda p:(p not in (10,5,2),-p)):
        a=d//per
        for p in range(0,L[0]+1):
            W=strs[0][p:p+per]
            if len(W)<per: break
            # count how many copies of W start at p in strs[0]
            ok=True; Q=None; b=None
            for i,x in enumerate(strs):
                s=s0+i
                c=0; q=p
                while x[q:q+per]==W: c+=1; q+=per
                # we need count = a*s+b, but the greedy count may overshoot into Q; try all counts <= c
                found=False
                for cc in range(c,-1,-1):
                    bb=cc-a*s
                    if b is not None and bb!=b: continue
                    rest=x[p+cc*per:]
                    if Q is None or rest==Q:
                        if x[:p]==strs[0][:p]:
                            b=bb; Q=rest; found=True; break
                if not found: ok=False; break
            if ok: return (strs[0][:p],W,a,b,Q)
    return None
def render(P,W,a,b,Q,var='s'):
    if not W: return P+Q
    ex=f"{a}*{var}+{b}" if a!=1 else (f"{var}+{b}" if b>0 else (var if b==0 else f"{var}-{-b}"))
    if a!=1 and b==0: ex=f"{a}*{var}"
    return f"{P} ({W})^{ex} {Q}"
if __name__=="__main__":
    print(fit(["0abab1","0ababab1","0abababab1"],1))
