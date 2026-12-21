"""Abstract rounds: runs longer than K pairs are kept only by parity ('E'/'O')."""
import sys, itertools
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---/py')
from tok import round_, norm
K=6
# abstract tape: tuple of items; cell = 0/1 (int), run = ('r', v) with v int<=K or 'E'/'O'
def par(p): return 1 if p=='O' else 0
def base(p):
    v=K+1
    return v if v%2==par(p) else v+1
def big_idx(t): return [i for i,x in enumerate(t) if type(x) is tuple and type(x[1]) is str]
def conc(t, assign):  # assign: dict idx->value for big runs
    out=[]
    for i,x in enumerate(t):
        if type(x) is tuple: out.append([assign[i] if type(x[1]) is str else x[1]])
        else: out.append(x)
    return norm(out)
def ab(v): return v if v<=K else ('E' if v%2==0 else 'O')
def abstr(ra, rb):
    if ra is None or rb is None:
        assert ra is None and rb is None, 'halt mismatch'
        return 'HALT'
    assert len(ra)==len(rb), ('shape', ra, rb)
    out=[]
    for x,y in zip(ra,rb):
        if type(x) is list:
            assert type(y) is list
            if x[0]==y[0]: out.append(('r',ab(x[0])))
            else:
                assert x[0]%2==y[0]%2 and x[0]>K and y[0]>K, (x,y)
                out.append(('r','E' if x[0]%2==0 else 'O'))
        else:
            assert x==y; out.append(x)
    return tuple(out)
def run2(t, fixed):
    bi=big_idx(t)
    A={i:1000+40*j+par(t[i][1]) for j,i in enumerate(bi)}
    B={i:3000+80*j+par(t[i][1]) for j,i in enumerate(bi)}
    A.update(fixed); B.update(fixed)
    ra,_=round_(conc(t,A)); rb,_=round_(conc(t,B))
    return abstr(ra,rb)
CACHE={}
def absround(t):
    if t in CACHE: return CACHE[t]
    res={run2(t,{})}
    gen=next(iter(res))
    cand=[]
    for i in big_idx(t):
        p=t[i][1]
        for v in (base(p), base(p)+2):
            if run2(t,{i:v})!=gen: cand.append(i); break
    for k in range(1,len(cand)+1):
        for S in itertools.combinations(cand,k):
            for vs in itertools.product(*[(base(t[i][1]),base(t[i][1])+2) for i in S]):
                res.add(run2(t,dict(zip(S,vs))))
    CACHE[t]=res
    return res
def toabs(toks):
    return tuple(('r',ab(x[0])) if type(x) is list else x for x in toks)
def show(t):
    from tok import show as sh
    out=[]
    for x in t:
        if type(x) is tuple:
            out.append([x[1] if type(x[1]) is str else x[1]])
        else: out.append(x)
    # tok.show prints run numbers via str
    return sh(out)
