"""Generic rule fitter for 'excursion' maps of a Turing machine on tapes written as words.
A template is a word with {0},{1},.. placeholders for exponents, e.g. '0 a^{0} 0 a b^{1} 1'."""
import os,subprocess,re,itertools,random
from fractions import Fraction as Fr
class Sys:
    def __init__(s,machine,state,tokens,gap=12,maxs=3e8):
        s.M=machine;s.st=state;s.tok=tokens;s.gap=gap;s.maxs=maxs
        s.order=sorted(tokens.items(),key=lambda kv:-len(kv[1]))
    def enc(s,w):
        out=''
        for t in w.split():
            m=re.fullmatch(r'(\w)(?:\^(-?\d+))?',t); n=int(m[2]) if m[2] is not None else 1
            if n<0: raise ValueError(w)
            out+=s.tok.get(m[1],m[1])*n
        return out
    def dec(s,c):
        out=[];i=0
        while i<len(c):
            for k,v in s.order:
                if c.startswith(v,i): out.append(k);i+=len(v);break
            else: out.append(c[i]);i+=1
        r=[]
        for x in out:
            if r and r[-1][0]==x: r[-1][1]+=1
            else: r.append([x,1])
        return r
    def show(s,r): return ' '.join(c if n==1 else f'{c}^{n}' for c,n in r)
    def nxt(s,words):
        inp=''.join(f"{s.M} {s.st} {s.gap} {s.maxs} {s.enc(w)}\n" for w in words)
        out=subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),'oracle3')],input=inp,capture_output=True,text=True).stdout.strip().split('\n')
        res=[]
        for o in out:
            if o[0] in 'HLO': res.append(o.split()[0])
            else: res.append(s.dec(o.split()[1]))
        return res
def solve_affine(P,Y):
    """P: list of param tuples, Y: list of ints.  exact affine fit over Q or None"""
    r=len(P[0]); 
    # pick r+1 affinely independent points via gaussian elimination on Fractions
    rows=[[Fr(x) for x in p]+[Fr(1),Fr(y)] for p,y in zip(P,Y)]
    A=[];piv=[]
    for row in rows:
        v=row[:]
        for a,pc in zip(A,piv):
            if v[pc]!=0:
                f=v[pc]; v=[x-f*y for x,y in zip(v,a)]
        nz=[i for i in range(r+1) if v[i]!=0]
        if nz:
            pc=nz[0]; f=v[pc]; v=[x/f for x in v]
            # eliminate from others
            A=[[x-a[pc]*y for x,y in zip(a,v)] if a[pc]!=0 else a for a in A]
            A.append(v);piv.append(pc)
        else:
            if v[r+1]!=0: return None
    coef=[Fr(0)]*(r+1)
    for a,pc in zip(A,piv): coef[pc]=a[r+1]
    if len(A)<r+1: # underdetermined: free coefs = 0, check
        pass
    for p,y in zip(P,Y):
        if sum(c*x for c,x in zip(coef,p))+coef[r]!=y: return None
    return coef
def fmt_aff(coef,names):
    terms=[]
    for c,nm in zip(coef[:-1],names):
        if c==0: continue
        terms.append((f'{c}*' if c!=1 else '')+nm)
    if coef[-1]!=0 or not terms: terms.append(str(coef[-1]))
    return ' + '.join(terms)
def fit(S,template,r,lo=8,hi=44,mods=(1,2,3,4,6,12),npts=None,verbose=False):
    """returns dict residue-class -> (token list, [affine coef per exponent]) plus the modulus vector, or raises"""
    if r==0:
        res=S.nxt([template])[0]; return (),{():res}
    rng=range(lo,hi)
    if r==1: pts=[(x,) for x in rng]
    elif r==2: pts=[(x,y) for x in rng for y in rng]
    else:
        random.seed(1); pts=[tuple(random.randrange(lo,hi) for _ in range(r)) for _ in range(npts or 1500)]
    res=S.nxt([template.format(*p) for p in pts])
    def try_mod(mv):
        cls={}
        for p,o in zip(pts,res):
            cls.setdefault(tuple(x%m for x,m in zip(p,mv)),[]).append((p,o))
        rules={}
        for c,items in cls.items():
            o0=items[0][1]
            if isinstance(o0,str):
                if any(o!=o0 for _,o in items): return None
                rules[c]=o0; continue
            toks=[t for t,_ in o0]
            if any(isinstance(o,str) or [t for t,_ in o]!=toks for _,o in items): return None
            P=[p for p,_ in items]; coefs=[]
            for j in range(len(toks)):
                cf=solve_affine(P,[o[j][1] for _,o in items])
                if cf is None: return None
                coefs.append(cf)
            if len(items)<r+2: return None
            rules[c]=(toks,coefs)
        return rules
    best=None
    for mv in sorted(itertools.product(mods,repeat=r),key=lambda mv:(eval('*'.join(map(str,mv))),mv)):
        rules=try_mod(mv)
        if rules is not None: best=(mv,rules);break
    if best is None: raise RuntimeError('no fit for '+template)
    return best
def rule_str(toks,coefs,names):
    return ' '.join(t if (c[-1]==1 and all(x==0 for x in c[:-1])) else f'{t}^({fmt_aff(c,names)})' for t,c in zip(toks,coefs))
