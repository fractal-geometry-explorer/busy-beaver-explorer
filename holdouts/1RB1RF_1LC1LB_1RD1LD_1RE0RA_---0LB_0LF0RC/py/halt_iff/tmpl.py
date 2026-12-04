"""Decode a symbolic tape (symtm tokens, right side from the head cell) into a run-list template:
a list of (pattern, count) where pattern is a tuple of run lengths (Lin) and count a Lin (number of repeats)."""
import os, sys
_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(_HERE, "..", "..", "..", "..", "tools", "py"))
sys.path.insert(0, _HERE)
import sys, itertools
from bbtools.symtm import Lin, Rep, Ctx, Blank, canon
def concrete_cells(toks, env):
    out=[]; tail=None
    for t in toks:
        if isinstance(t,int): out.append(t)
        elif isinstance(t,Rep): out+= list(t.word)*t.n.subs(env)
        elif isinstance(t,Blank): tail='B'
        else: tail=t.name
    return out, tail
def cells_to_runs(cells):
    # cells start at the head cell (a 0); runs separated by single 0s
    s=''.join(map(str,cells))
    assert s[0]=='0', s[:10]
    body=s[1:]
    if body.endswith('0'): body=body[:-1]; op=False
    else: op=True
    r=[len(x) for x in body.split('0')] if body else []
    return r,op
def compress(runs):
    """greedy: maximal repeats of period 1 or 2"""
    out=[];i=0
    while i<len(runs):
        best=(1,1)
        for per in (1,2):
            if i+per>len(runs): continue
            pat=runs[i:i+per]
            if per==2 and pat[0]==pat[1]: continue
            k=1
            while runs[i+k*per:i+(k+1)*per]==pat: k+=1
            if per*k>best[0]*best[1] and k>=2: best=(per,k)
        per,k=best
        out.append((tuple(runs[i:i+per]),k)); i+=per*k
    return out
def fit(samples):
    """samples: list of (env, compressed). All must share structure (pattern lengths). Fit each number affinely."""
    shapes=set(tuple(len(p) for p,c in comp) for env,comp in samples)
    if len(shapes)!=1: return None
    vars_=sorted(samples[0][0])
    n=len(samples[0][1])
    tmpl=[]
    import fractions
    def solve(vals):
        # vals: list of (env, value): find c0 + sum a_v v
        # least squares with exact rationals via small linear system
        import numpy as np
        A=np.array([[1]+[e[v] for v in vars_] for e,_ in vals],dtype=float)
        b=np.array([x for _,x in vals],dtype=float)
        sol,res,rk,sv=np.linalg.lstsq(A,b,rcond=None)
        coef=[round(x) for x in sol]
        for e,x in vals:
            if coef[0]+sum(c*e[v] for c,v in zip(coef[1:],vars_))!=x: return None
        return Lin(coef[0],{v:c for v,c in zip(vars_,coef[1:]) if c})
    for i in range(n):
        L=len(samples[0][1][i][0])
        pat=[]
        for j in range(L):
            f=solve([(e,comp[i][0][j]) for e,comp in samples])
            if f is None: return None
            pat.append(f)
        c=solve([(e,comp[i][1]) for e,comp in samples])
        if c is None: return None
        tmpl.append((tuple(pat),c))
    return tmpl
def decode(toks, vars_, bases=(23,), extra=4):
    """sample the variables (each at several values >= base, mixing parities) and fit a template"""
    import random
    rnd=random.Random(5)
    samples=[]
    tail=None
    for t in range(max(6,2*len(vars_)+4)):
        env={v:rnd.randint(40,90) for v in vars_}
        cells,tail=concrete_cells(toks,env)
        r,op=cells_to_runs(cells)
        samples.append((env,compress(r)))
    return fit(samples), (tail, op)
def fmt(tmpl):
    out=[]
    for pat,c in tmpl:
        ps=' '.join(str(x) for x in pat)
        if len(pat)>1: ps='('+ps+')'
        cs=str(c)
        out.append(ps if cs=='1' else f"{ps}^{cs}" if c.is_const() else f"{ps}^({cs})")
    return ' '.join(out)
