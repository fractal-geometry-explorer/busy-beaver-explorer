"""expanded chunk model of 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD: the form Lean uses.
State: lead chunk, then digit chunks (a|b|ab|bb, n >= 0), then an end chunk (E1|E3|E4, 0).  `step` is at most one
tape identity (`fix`) and one sweep, exactly as `lean/Model.lean`.

    python3 xmodel3.py run.txt     # every sweep start of the exact run (simc.c output) against the model
"""
from xmodel import norm, parse
from xmodel2 import digits, split_end
ENDS=('E1','E3','E4')
def fix(cs):
    """rewrite a digit b with an empty block followed by a digit (tape identities); None if nothing to do"""
    for i in range(1,len(cs)-1):
        w,n=cs[i]
        if w=='b' and n==0 and i+1<len(cs):
            u,k=cs[i+1]
            if u=='a': return 'Fa',cs[:i-1]+[(cs[i-1][0],cs[i-1][1]+1+k)]+cs[i+2:]
            if u=='b': return 'Fb',cs[:i]+[('bb',k)]+cs[i+2:]
            if u=='ab': return 'Fab',cs[:i-1]+[(cs[i-1][0],cs[i-1][1]+1),('b',k)]+cs[i+2:]
            if u=='bb': return 'Fbb',cs[:i]+[('bb',0),('b',k)]+cs[i+2:]
    return None
def sweep(cs):
    l,p=cs[0]
    if l=='aa': return 'Laa',[('<5>',p)]+cs[1:]
    if l=='<5>':
        if len(cs)>=2 and cs[1][0]=='a': return 'L5',[('',p+1),('b',cs[1][1])]+cs[2:]
        return None
    if l=='':
        return ('L0',[('bb',p-1)]+cs[1:]) if p>=2 else None
    if l=='bb':
        return ('Lbb',[('b',1),('ab',p-1)]+cs[1:]) if p>=2 else None
    if l!='b': return None
    i=1
    while i<len(cs)-1 and cs[i][0]=='bb': i+=1
    xs=[n for _,n in cs[1:i]]; t,y=cs[i]
    lead='b'
    if t=='a': rule,d,out='Ta',0,[('b',y)]+cs[i+1:]
    elif t=='ab': rule,d,out='Tab',0,[('bb',y)]+cs[i+1:]
    elif t=='b' and y>=1: rule,d,out='Tb',1,[('ab',y-1)]+cs[i+1:]
    elif t=='b' and cs[i+1:]==[('E4',0)]: rule,d,out,lead='BE4',1,[('a',0),('E4',0)],'aa'
    elif t=='b' and cs[i+1:]==[('E3',0)]: rule,d,out='BE3',1,[('a',0),('E4',0)]
    elif t=='E4' and i==len(cs)-1: rule,d,out='CE4',0,[('b',0),('E1',0)]
    elif t=='E1' and i==len(cs)-1: rule,d,out='CE1',0,[('E3',0)]
    else: return None
    bumps=[1]*len(xs)+[d]
    return rule,[(lead,p+bumps[0])]+[('a',xs[j]+bumps[j+1]) for j in range(len(xs))]+out
def step(cs):
    """at most one tape identity, then one sweep"""
    f=fix(cs)
    r=sweep(f[1] if f else cs)
    if r is None: return None
    return ((f[0]+'.' if f else '')+r[0]),r[1]
def canon(cs): return norm([(w if w not in ENDS else w,n) for w,n in cs])
def expand(cs):
    out=[cs[0]]
    for w,n in cs[1:-1]:
        d=digits(w); out+=[(x,0) for x in d[:-1]]+[(d[-1],n)]
    d,e=split_end(cs[-1][0]); out+=[(x,0) for x in d]+[(e,0)]
    return out
if __name__=='__main__':
    import sys,collections
    L=[parse(l) for l in open(sys.argv[1]) if not l.startswith('HALT')]
    L=[(k,cs) for k,cs in L if k>=301]
    cs=expand(L[0][1]); cnt=collections.Counter(); bad=0
    for (k,c),(k2,c2) in zip(L,L[1:]):
        assert canon(cs)==c,(k,cs,c)
        r=step(cs)
        if r is None: print('STUCK',k,cs); sys.exit()
        cnt[r[0]]+=1; cs=r[1]
        if canon(cs)!=c2: print('MISMATCH',k,cs,c2); sys.exit()
    print('ok',len(L)-1,'sweeps;',sorted(cnt.items()))
