"""Counter model from turn snapshots: write the tape at each turn as blocks with counts, then fit exact
affine maps from the counts of one shape to the counts of the next."""
import sys, os, subprocess, collections, itertools
from fractions import Fraction
HERE=os.path.dirname(os.path.abspath(__file__))
def blocks(s, maxp=12, minr=3):
    """Greedy: at each position take the period p<=maxp whose repetition covers most cells (>= minr copies)."""
    out=[]; i=0; n=len(s); glue=''
    while i<n:
        best=None
        for p in range(1,maxp+1):
            if i+minr*p>n: break
            w=s[i:i+p]; r=1
            while s.startswith(w,i+r*p): r+=1
            if r>=minr and (best is None or r*p>best[0]*best[1]): best=(r,p)
        if best:
            if glue: out.append((glue,1)); glue=''
            r,p=best; out.append((s[i:i+p],r)); i+=r*p
        else: glue+=s[i]; i+=1
    if glue: out.append((glue,1))
    return out
def shape_of(line):
    t,st,h,tape=line.split(); h=int(h)
    L=blocks(tape[:h].lstrip('0')); R=blocks(tape[h:].rstrip('0'))
    toks=L+[('<'+st+'>',1)]+R
    shape=tuple((w,'n' if r>1 else 1) for w,r in toks)
    cnt=tuple(r for w,r in toks if r>1)
    return shape,cnt,int(t)
def fit(X,Y):
    """Exact affine fit y = a.x + c over rationals using a solvable subset, verified on all rows; None if none."""
    k=len(X[0]); rows=list(zip(X,Y))
    if len(rows)<k+2: return None
    # pick k+1 affinely independent rows greedily (Gaussian elimination over Fractions)
    import copy
    M=[]; sel=[]
    def rank(A):
        A=[r[:] for r in A]; rk=0
        for c in range(len(A[0]) if A else 0):
            piv=next((i for i in range(rk,len(A)) if A[i][c]!=0),None)
            if piv is None: continue
            A[rk],A[piv]=A[piv],A[rk]
            for i in range(len(A)):
                if i!=rk and A[i][c]!=0:
                    f=Fraction(A[i][c],1)/A[rk][c]; A[i]=[a-f*b for a,b in zip(A[i],A[rk])]
            rk+=1
        return rk
    for x,y in rows:
        cand=M+[[Fraction(v) for v in x]+[Fraction(1)]]
        if rank(cand)>len(M): M=cand; sel.append(y)
        if len(M)==k+1: break
    if len(M)<k+1:  # degenerate: some counts constant/dependent -> least info; try dropping to fewer vars later
        return None
    # solve M a = y for each output coordinate
    sols=[]
    for j in range(len(Y[0])):
        A=[r[:]+[Fraction(s[j])] for r,s in zip(M,sel)]
        n=k+1
        for c in range(n):
            piv=next(i for i in range(c,n) if A[i][c]!=0); A[c],A[piv]=A[piv],A[c]
            for i in range(n):
                if i!=c and A[i][c]!=0:
                    f=A[i][c]/A[c][c]; A[i]=[a-f*b for a,b in zip(A[i],A[c])]
        sols.append([A[i][n]/A[i][i] for i in range(n)])
    for x,y in rows:
        for j,a in enumerate(sols):
            if sum(ai*xi for ai,xi in zip(a,list(x)+[1]))!=y[j]: return None
    return sols
def fmt(sol,names='abcdefghij'):
    out=[]
    for a in sol:
        terms=[]
        for i,ai in enumerate(a[:-1]):
            if ai: terms.append(('' if ai==1 else str(ai))+names[i])
        if a[-1] or not terms: terms.append(str(a[-1]))
        out.append(' + '.join(terms).replace('+ -','- '))
    return '('+', '.join(out)+')'
def model(tm, N, side, H=8):
    o=subprocess.run([os.path.join(HERE,'snap'),tm,str(N),str(H),side],capture_output=True,text=True).stdout.splitlines()
    seq=[shape_of(l) for l in o if l and not l.startswith('HALT')]
    ids={}; 
    for s,c,t in seq: ids.setdefault(s,len(ids))
    trans=collections.defaultdict(list)
    for (s,c,t),(s2,c2,t2) in zip(seq,seq[1:]): trans[(ids[s],ids[s2])].append((c,c2))
    return seq,ids,trans
if __name__=='__main__':
    tm=sys.argv[1]; N=int(sys.argv[2]); side=sys.argv[3]
    seq,ids,trans=model(tm,N,side)
    freq=collections.Counter(ids[s] for s,c,t in seq)
    print(f'{len(seq)} turns on side {side}, {len(ids)} shapes; the top shapes cover',
          f'{sum(v for _,v in freq.most_common(10))/len(seq):.1%} with 10')
    inv={v:k for k,v in ids.items()}
    for sid,n in freq.most_common(int(os.environ.get('TOP','8'))):
        print(f'S{sid} x{n}:', ' '.join((w if r==1 else f'({w})^n') for w,r in inv[sid])[:300])
    print('transitions:')
    tot=0; ok=0
    for (a,b),inst in sorted(trans.items(),key=lambda kv:-len(kv[1])):
        tot+=len(inst)
        X=[c for c,_ in inst]; Y=[c2 for _,c2 in inst]
        f=fit(X,Y) if X and X[0] and Y[0] else None
        if f: ok+=len(inst)
        if len(inst)>=int(os.environ.get('MINI','5')):
            print(f'  S{a} -> S{b}  x{len(inst)}  ', fmt(f) if f else ('(no counts)' if not (X[0] and Y[0]) else 'no exact affine map'),
                  ' e.g.', inst[-1][0], '->', inst[-1][1])
    print(f'turn-to-turn steps covered by an exact affine map: {ok} of {tot}')

def coord_rules(inst):
    """For each output count, the simplest exact rule over all instances: constant, x_i + c, a*x_i + c, x_i + x_k + c."""
    X=[c for c,_ in inst]; Y=[c2 for _,c2 in inst]; k=len(X[0]); names='abcdefghijklmnop'
    rules=[]
    for j in range(len(Y[0])):
        ys=[y[j] for y in Y]; r=None
        if len(set(ys))==1: r=str(ys[0])
        if r is None:
            for i in range(k):
                d={y-x[i] for x,y in zip(X,ys)}
                if len(d)==1: c=d.pop(); r=names[i]+(f'{c:+d}' if c else ''); break
        if r is None:
            for i in range(k):
                pts={(x[i],y) for x,y in zip(X,ys)}
                xs={p[0] for p in pts}
                if len(xs)<2 or len(xs)<len(pts): continue
                (x1,y1),(x2,y2)=sorted(pts)[:2]; a=Fraction(y2-y1,x2-x1); c=y1-a*x1
                if all(a*x+c==y for x,y in pts): r=f'{a}{names[i]}'+(f'{c:+}' if c else ''); break
        if r is None:
            for i,kk in itertools.combinations(range(k),2):
                d={y-x[i]-x[kk] for x,y in zip(X,ys)}
                if len(d)==1: c=d.pop(); r=f'{names[i]}+{names[kk]}'+(f'{c:+d}' if c else ''); break
        rules.append(r or '?')
    return rules

def apply_rule(r, x, names='abcdefghijklmnop'):
    if r=='?': return None
    env={n:Fraction(v) for n,v in zip(names,x)}
    expr=r
    import re
    expr=re.sub(r'(\d+(?:/\d+)?)([a-p])',r'Fraction("\1")*\2',expr)
    try: return eval(expr,{'Fraction':Fraction},env)
    except Exception: return None
def validate(tm, side, Nfit, Ntest):
    seq,ids,trans=model(tm,Nfit,side)
    rules={k:coord_rules(v) for k,v in trans.items() if v[0][0] and v[0][1] or True}
    seq2,ids2,trans2=model(tm,Ntest,side)
    inv2={v:k for k,v in ids2.items()}
    ok=bad=new=0
    # only the turn-to-turn steps after the fitted run (the longer run repeats it at the start)
    later=list(zip(seq2,seq2[1:]))[max(0,len(seq)-1):]
    for (sa,c,_),(sb,c2,_) in later:
        if sa not in ids or sb not in ids or (ids[sa],ids[sb]) not in rules: new+=1; continue
        rr=rules[(ids[sa],ids[sb])]
        if True:
            pred=[apply_rule(r,c) for r in rr]
            if len(pred)==len(c2) and all(p==q for p,q in zip(pred,c2)): ok+=1
            else: bad+=1
    return dict(shapes=len(ids),turns=len(seq),ok=ok,bad=bad,new=new,turns2=len(seq2),shapes2=len(ids2),later=len(later))
