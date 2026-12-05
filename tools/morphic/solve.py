# Budgeted search for a substitution s on letters (after optional tokenization) with v = P s(u) Q.
import sys
class Budget(Exception): pass
def solve(u, v, JP=4, LMX=8, budget=20000, prefix=False, minratio=1.2):
    """u, v: sequences (str or tuple). Returns (|P|, s, |Q|) or None. prefix=True: Q may be any length (fixed-point mode)."""
    n=len(u)
    for pl in range(JP+1):
        s={}; cnt=[0]
        def dfs(i,pos):
            cnt[0]+=1
            if cnt[0]>budget: raise Budget
            while i<n:
                a=u[i]
                if a in s:
                    w=s[a]; L=len(w)
                    if v[pos:pos+L]==w: pos+=L; i+=1; continue
                    return None
                for L in range(1,LMX+1):
                    if pos+L>len(v): break
                    s[a]=v[pos:pos+L]
                    r=dfs(i+1,pos+L)
                    if r is not None: return r
                    del s[a]
                return None
            q=len(v)-pos
            if (prefix or q<=JP) and pos-pl>=minratio*n: return (pl,dict(s),q)
            return None
        try:
            r=dfs(0,pl)
        except (Budget, RecursionError):
            r=None
        if r: return r
    return None
def apply(s,u):
    out=[]
    for a in u:
        if a not in s: return None
        out.append(s[a])
    return out
