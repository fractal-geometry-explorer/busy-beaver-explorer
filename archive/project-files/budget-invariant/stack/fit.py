"""Fit the event map on families. A config = s (levels nearest first) + rs. Family = class of inputs where each
parameter is either fixed small or 'big' (>=B). Outputs are matched as: new levels prefix + untouched tail of s,
new rs prefix + untouched tail of rs. Each output number fitted as affine combination of the big parameters."""
import itertools, random
from fractions import Fraction
from tab import run

def solve(rows, ys):
    # exact least squares via Fraction gaussian elimination on normal equations (rows: list of feature lists)
    n=len(rows[0]); A=[[Fraction(0)]*(n+1) for _ in range(n)]
    for r,y in zip(rows,ys):
        for i in range(n):
            for j in range(n): A[i][j]+=r[i]*r[j]
            A[i][n]+=r[i]*y
    # gauss
    piv=[]
    row=0
    for col in range(n):
        p=next((i for i in range(row,n) if A[i][col]!=0),None)
        if p is None: continue
        A[row],A[p]=A[p],A[row]
        for i in range(n):
            if i!=row and A[i][col]!=0:
                f=A[i][col]/A[row][col]
                A[i]=[a-f*b for a,b in zip(A[i],A[row])]
        piv.append((row,col)); row+=1
    x=[Fraction(0)]*n
    for r,c in piv: x[c]=A[r][n]/A[r][c]
    return x

def family(template_s, template_r, bigs, samples=40, lo=6, hi=30, tail_s=[(7,13),(5,17)], tail_r=[23]):
    """template entries: ints or variable names (in bigs). returns list of (signature, formula) or failures"""
    cf=[]; envs=[]
    for _ in range(samples):
        env={v:random.randint(lo,hi) for v in bigs}
        ev=lambda t: env[t] if isinstance(t,str) else t
        s=[(ev(a),ev(b)) for a,b in template_s]+tail_s
        r=[ev(a) for a in template_r]+tail_r
        cf.append((s,r)); envs.append(env)
    out=run(cf)
    sigs={}
    for env,(s,r),o in zip(envs,cf,out):
        if isinstance(o,str): sigs.setdefault(('STR',o),[]).append(env); continue
        so,ro=o
        # find tail
        k=len(so)-len(tail_s)
        if k<0 or so[k:]!=tail_s:
            # tail modified: compare from end how much matches
            k=len(so)
            for j in range(1,len(tail_s)+1):
                if so[-j:]!=tail_s[-j:]: k=len(so)-j+1; break
        kr=len(ro)
        if ro[-len(tail_r):]==tail_r: kr=len(ro)-len(tail_r)
        sig=(k,kr, len(so)-k, len(ro)-kr)
        sigs.setdefault(sig,[]).append((env,so[:k],ro[:kr],so[k:],ro[kr:]))
    res=[]
    for sig,items in sigs.items():
        if sig[0]=='STR': res.append((sig,len(items))); continue
        vars_=sorted(bigs)
        nums=[ [x for lv in it[1] for x in lv]+list(it[2]) for it in items]
        L=len(nums[0])
        if any(len(n)!=L for n in nums): res.append((sig,'ragged')); continue
        rows=[[1]+[it[0][v] for v in vars_] for it in items]
        forms=[]
        ok=True
        for j in range(L):
            ys=[n[j] for n in nums]
            x=solve(rows,ys)
            pred=[sum(a*b for a,b in zip(x,rw)) for rw in rows]
            if any(p!=y for p,y in zip(pred,ys)): ok=False; forms.append('?'); continue
            terms=[str(x[0])] if x[0]!=0 or all(c==0 for c in x[1:]) else []
            for c,v in zip(x[1:],vars_):
                if c!=0: terms.append(f"{c}*{v}" if c!=1 else v)
            forms.append('+'.join(terms))
        nl=len(items[0][1])
        S=[(forms[2*i],forms[2*i+1]) for i in range(nl)]
        R=forms[2*nl:]
        res.append((sig,len(items),'s=',S,'rs=',R,'tails',items[0][3],items[0][4]))
    return res
