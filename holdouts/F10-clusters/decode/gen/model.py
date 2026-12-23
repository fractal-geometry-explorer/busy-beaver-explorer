"""Lazy rule model: run a machine at descent-turn events, learning a fitted rule for every shape it meets
(closure.fit) and falling back to the cell-level oracle for small or unfitted configurations."""
import sys,pickle,random,time
import os;sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from closure import *
class Model:
    def __init__(s,S,small=40,check_cells=30000,check_prob=0.02):
        s.S=S;s.DB={};s.small=small;s.check_cells=check_cells;s.check_prob=check_prob
        s.stats={'rule':0,'oracle':0,'checked':0,'fits':0,'nofit':0}
    def canon(s,rle):
        out=[]
        for t,n in rle:
            if n==0: continue
            if out and out[-1][0]==t: out[-1]=(t,out[-1][1]+n)
            else: out.append((t,n))
        return out
    def ncells(s,rle): return sum(len(s.S.tok.get(t,t))*n for t,n in rle)
    def step(s,L,R):
        """L,R: RLE lists.  returns (L',R') RLE or 'HALT'"""
        S=s.S
        T=(tuple((t,None if n>=BIG else n) for t,n in L),tuple((t,None if n>=BIG else n) for t,n in R))
        p=tuple(n for t,n in L if n>=BIG)+tuple(n for t,n in R if n>=BIG)
        cells=s.ncells(L)+s.ncells(R)
        use_oracle = (not p) or max(p)<s.small
        rule=None
        if not use_oracle:
            if T not in s.DB:
                f=fit(S,T); s.stats['fits']+=1
                if f is None: s.stats['nofit']+=1; print('NOFIT',tpl_str(T),file=sys.stderr)
                s.DB[T]=f
            f=s.DB[T]
            if f is None: use_oracle=True
            else:
                mv,rules,_=f; rule=rules[tuple(x%m for x,m in zip(p,mv))]
        if rule is not None:
            if isinstance(rule,str): return rule
            sig,coefs=rule;out=[];ok=True
            for side in (0,1):
                rle=[]
                for t,cf in zip(sig[side],coefs[side]):
                    v=sum(c*x for c,x in zip(cf,p))+cf[-1]
                    if v.denominator!=1 or v<0: ok=False;break
                    rle.append((t,int(v)))
                out.append(rle)
            if ok:
                s.stats['rule']+=1
                zero=any(n==0 for side in out for t,n in side)
                if cells<s.check_cells and (zero or random.random()<s.check_prob):
                    o=S.nxt([(S.cells(L),S.cells(R))])[0]; s.stats['checked']+=1
                    pr=(S.cells(out[0]),S.cells(out[1]))
                    if isinstance(o,str) or norm(o)!=norm(pr):
                        raise RuntimeError('rule mismatch at '+tpl_str(T)+' p='+str(p))
                    return S.dec(o[0].lstrip('0')),S.dec(o[1].rstrip('0'))
                if zero: # re-tokenise through cells to stay canonical
                    if cells<3000000: return S.dec(S.cells(out[0]).lstrip('0')),S.dec(S.cells(out[1]).rstrip('0'))
                return s.canon(out[0]),s.canon(out[1])
            use_oracle=True
        o=S.nxt([(S.cells(L),S.cells(R))])[0]; s.stats['oracle']+=1
        if isinstance(o,str): return o
        return S.dec(o[0].lstrip('0')),S.dec(o[1].rstrip('0'))
