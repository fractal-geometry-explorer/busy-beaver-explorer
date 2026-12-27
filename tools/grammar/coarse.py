#!/usr/bin/env python3
"""coarse.py SKELETON.json [--show K] [--min T] [--phases OUT.json]
Second, tolerant pass over the output of `repair2`: folds rounds that differ only in their walls.
The run is flattened to *landmarks* and *glue*. A landmark is a long stretch the head makes in one manner: a loop
of at least T (default 16) copies whose body holds no landmark itself, or a long jump. Everything between two
landmarks is glue (a wall being crossed or rewritten): it becomes one symbol G whose parameter is the identity of
its exact token content. Re-Pair modulo parameters is then run on the sequence G L G L ..., so two rounds fold into
one loop when they cross the same landmarks in the same order, whatever the walls did. Each parameter column of a
loop is then classified: landmark lengths as constant, affine in the copy index (or affine/p: the same step every p copies)
or irregular; glue as constant, periodic, or by its number of distinct values.
Prints one JSON line of metrics; with --show K the K largest folded loops; --phases writes the counter loops in
run order for `program.py`."""
import sys, json, collections
sys.setrecursionlimit(1000000)
def tname(a,b=None):
    s=f"{'<>'[(a>>3)&1]}{'ABCDEF'[a&7]}{'e' if a&16 else ''}"
    return s+(f"{b:+d}" if b is not None else '')
T=int(sys.argv[sys.argv.index('--min')+1]) if '--min' in sys.argv else 16
d=json.load(open(sys.argv[1])); S=d['symbols']; top=d['top']; n0=d['tokens']
ar=[0]*len(S); fix=[0]*len(S)
for i,(t,a,b) in enumerate(S):
    if t=='T': fix[i]=1
    elif t=='J': ar[i]=1; fix[i]=1
    elif t=='R': ar[i]=ar[a]+ar[b]; fix[i]=fix[a]+fix[b] if fix[a] and fix[b] and ar[i]==0 else 0
    else: ar[i]=1
lit_memo={}
def lit(i):
    """literal token tuple of a parameter-free symbol without loops; None if it has parameters or loops"""
    if i in lit_memo: return lit_memo[i]
    t,a,b=S[i]
    if t=='T': r=((a,b),)
    elif t=='R':
        x=lit(a); y=lit(b) if x is not None else None; r=x+y if x is not None and y is not None else None
    else: r=None
    lit_memo[i]=r; return r
def length(i,p):
    t,a,b=S[i]
    if t in 'TJ': return 1
    if t=='R': return length(a,p[:ar[a]])+length(b,p[ar[a]:])
    e=p[0]
    return e*length(a,[]) if isinstance(e,int) else sum(length(a,r) for r in e['rows'])
def has_landmark(i,p):
    t,a,b=S[i]
    if t=='T': return False
    if t=='J': return True
    if t=='R': return has_landmark(a,p[:ar[a]]) or has_landmark(b,p[ar[a]:])
    e=p[0]
    if isinstance(e,int): return e>=T or has_landmark(a,[])
    return e['m']>=T or any(has_landmark(a,r) for r in e['rows'])
intern={}
def iid(kind,key):
    k=(kind,key)
    if k not in intern: intern[k]=len(intern)
    return intern[k]
names={}
def canon(w):
    n=len(w); return min(w[k:]+w[:k] for k in range(n))
import array, hashlib
tokid={}
def tk(x):
    v=tokid.get(x)
    if v is None: v=tokid[x]=len(tokid)
    return v
seq=[]; glue=array.array('i'); nglue=0; glue_tokens=0
G=iid('G',0)
def flush():
    global glue,nglue,glue_tokens
    b=glue.tobytes(); gid=iid('g',b if len(b)<=64 else hashlib.blake2b(b,digest_size=16).digest())
    seq.append((G,[('g',gid)],len(glue))); nglue+=1; glue_tokens+=len(glue); glue=array.array('i')
def emit_tokens(w):
    glue.extend(tk(x) for x in w)
def emit_landmark(k,m,det,ntok,q):
    flush(); seq.append((k,[m]+([('d',det if det is not None else -1)] if q else []),ntok))
def body_tokens(i,p,out):
    """literal tokens of a landmark-free piece (small loops expanded)"""
    t,a,b=S[i]
    if t=='T': out.append((a,b))
    elif t=='J': out.append((a,'J',p[0]))
    elif t=='R': body_tokens(a,p[:ar[a]],out); body_tokens(b,p[ar[a]:],out)
    else:
        e=p[0]
        if isinstance(e,int):
            k=len(out); body_tokens(a,[],out); w=out[k:]; out.extend(w*(e-1))
        else:
            for r in e['rows']: body_tokens(a,r,out)
def flat(i,p):
    t,a,b=S[i]
    if t=='T': glue.append(tk((a,b))); return
    if t=='J':
        k=iid('J',a); names[k]=tname(a)+'[jump]'; emit_landmark(k,p[0],None,1,False); return
    if t=='R': flat(a,p[:ar[a]]); flat(b,p[ar[a]:]); return
    e=p[0]
    if isinstance(e,int):
        if e>=T and not has_landmark(a,[]):
            w=[]; body_tokens(a,[],w); w=canon(tuple(w)); k=iid('P',w)
            names[k]='('+' '.join(tname(*x) for x in w)+')'; emit_landmark(k,e,None,e*len(w),False); return
        if e<T and not has_landmark(a,[]):
            w=[]; body_tokens(a,[],w); emit_tokens(w*e); return
        for _ in range(e): flat(a,[])
        return
    m=e['m']; rows=e['rows']
    if not any(has_landmark(a,r) for r in rows):
        if m>=T:
            # a long loop whose copies differ in small counts: landmark of kind "body with its commonest row";
            # the exact content of the copies is a detail parameter
            rs=[json.dumps(r) for r in rows]; common=collections.Counter(rs).most_common(1)[0][0]
            w=[]; body_tokens(a,json.loads(common),w); k=iid('Q',canon(tuple(w)))
            names[k]='['+' '.join(tname(*x[:2]) if len(x)==2 else tname(x[0])+'[..]' for x in canon(tuple(w)))+']'
            det=None if len(set(rs))==1 else iid('D',tuple(rs))
            emit_landmark(k,m,det,sum(length(a,r) for r in rows),True); return
        w=[]
        for r in rows: body_tokens(a,r,w)
        emit_tokens(w); return
    for r in rows: flat(a,r)
for e in top: flat(e['s'],e['p'])
del d, top
# sequence G L G L ... : element = (sym, params, ntok); params entries: int | ('g',id) | ('d',id) | ('run',...)
flush()
nland=len(seq)-nglue; land_tokens=n0-glue_tokens
def val(x): return x[1] if isinstance(x,tuple) and x[0]=='run' else x
def classify(col):
    if isinstance(col[0],tuple) and col[0][0] in 'gd':
        ids=[c[1] for c in col]; k=len(set(ids))
        if k==1: return 'glue-const'
        for p in range(2,9):
            if len(ids)>=3*p and all(ids[i]==ids[i-p] for i in range(p,len(ids))): return f'glue-period{p}'
        return f'glue-{k}'
    col=[val(c) for c in col]
    if any(isinstance(c,tuple) for c in col): return 'mixed'
    if len(col)<3: return 'short'
    if len(set(col))==1: return 'const'
    if len(set(col[i+1]-col[i] for i in range(len(col)-1)))==1: return 'affine'
    for p in (2,3,4):   # the same step every p copies
        if len(col)>=3*p and len(set(col[i+p]-col[i] for i in range(len(col)-p)))==1 and col[p]!=col[0]: return f'affine/{p}'
    return 'irregular'
# Re-Pair modulo parameters; a run entry is ('run', copies, rows, tokens, body symbol)
def fold_with_tokens(seq):
    q=[(s,p,n) for (s,p,n) in seq]
    while True:
        out=[]; i=0; n=len(q)
        while i<n:
            j=i
            while j<n and q[j][0]==q[i][0]: j+=1
            if j-i>=2:
                tk=sum(e[2] for e in q[i:j]); out.append((iid('*',q[i][0]),[('run',j-i,[e[1] for e in q[i:j]],tk,q[i][0])],tk))
            else: out.append(q[i])
            i=j
        q=out
        cnt=collections.Counter((q[i][0],q[i+1][0]) for i in range(len(q)-1))
        if not cnt: return q
        topc=max(cnt.values())
        if topc<2: return q
        thr=max(2,(topc+1)//2); role={}; sel=set()
        for (x,y),c in sorted(cnt.items(),key=lambda kv:(-kv[1],kv[0])):
            if c<thr: break
            if role.get(x,'L')!='L' or role.get(y,'R')!='R': continue
            role[x]='L'; role[y]='R'; sel.add((x,y))
        out=[]; i=0; n=len(q)
        while i<n:
            if i+1<n and (q[i][0],q[i+1][0]) in sel:
                a,b=q[i],q[i+1]; out.append((iid('r',(a[0],b[0])),a[1]+b[1],a[2]+b[2])); i+=2
            else: out.append(q[i]); i+=1
        q=out
q=fold_with_tokens(seq)
rev=None
def symname(s):
    global rev
    if rev is None or len(rev)!=len(intern): rev={v:k for k,v in intern.items()}
    kind,key=rev[s]
    if kind=='G': return 'G'
    if kind in 'JPQ': return f'L{s}'
    if kind=='r': return symname(key[0])+' '+symname(key[1])
    if kind=='*': return '{'+symname(key)+'}*'
    return '?'
def atoms(s,out):
    kind,key=rev[s] if rev and len(rev)==len(intern) else ({v:k for k,v in intern.items()})[s]
    if kind=='r': atoms(key[0],out); atoms(key[1],out)
    else: out.append((kind,s,key))
cs=0; ncp=0; found=[]
def scan(p,depth):
    global cs,ncp
    for e in p:
        if not (isinstance(e,tuple) and e[0]=='run'): continue
        _,m,rows,tk,body=e
        n=len(rows[0]); ok=all(len(r)==n for r in rows)
        cls=[classify([r[c] for r in rows]) for c in range(n)] if ok else ['ragged']
        aff=[c for c in range(n) if cls[c].startswith('affine')]
        if ok and m>=8 and aff:
            cs+=tk; ncp+=1; found.append((tk,m,cls,rows,body,depth)); continue
        for r in rows: scan(r,depth+1)
for el in q: scan(el[1],1)
symname(G)
if '--phases' in sys.argv:
    # the counter loops in run order: body, copies, tokens, and per numeric column its law, first and last value
    ph=[]
    for tk,m,cls,rows,body,depth in found:
        cols=[]
        for c in range(len(cls)):
            col=[r[c] for r in rows]
            if cls[c].startswith('glue'): cols.append(dict(law=cls[c]))
            else: cols.append(dict(law=cls[c],first=val(col[0]),last=val(col[-1]),step=val(col[1])-val(col[0])))
        ph.append(dict(body=symname(body),copies=m,tokens=tk,depth=depth,columns=cols))
    json.dump(dict(tokens=n0,min=T,kinds={f'L{k}':names[k][:200] for k in names},phases=ph),open(sys.argv[sys.argv.index('--phases')+1],'w'))
found.sort(key=lambda x:-x[0])
gl=collections.Counter()
for tk,m,cls,rows,body,depth in found:
    for c in cls:
        if c.startswith('glue'): gl[c]+=1
res=dict(tokens=n0,landmarks=nland,landmark_share=round(land_tokens/n0,4),landmark_kinds=sum(1 for k in intern if k[0] in 'JPQ'),
         glue_kinds=sum(1 for k in intern if k[0]=='g'),top=len(q),counter_share=round(cs/n0,4),counter_phases=ncp,
         glue_columns=dict(gl.most_common(8)),
         phase_loops=[dict(copies=m,share=round(tk/n0,4),columns=dict(collections.Counter(c if not c.startswith('glue-') or c in('glue-const',) or 'period' in c else 'glue-varied' for c in cls)),
                           slopes=sorted(val(rows[1][c])-val(rows[0][c]) for c in range(len(cls)) if cls[c]=='affine')[:12]) for tk,m,cls,rows,body,depth in found[:8]])
print(json.dumps(res))
def law(c,col):
    if c=='const': return str(col[0])
    if c=='affine': return f"{col[0]}{col[1]-col[0]:+d}i"
    if c.startswith('affine/'):
        p=int(c[7:]); return f"({','.join(map(str,col[:p]))}){col[p]-col[0]:+d}/{p}i"
    return '?{'+','.join(map(str,col[:4]))+',..}'
if '--show' in sys.argv:
    K=int(sys.argv[sys.argv.index('--show')+1]); used=set()
    for tk,m,cls,rows,body,depth in found[:K]:
        at=[]; atoms(body,at); print(f"--- loop of {m} copies, {tk} tokens ({100*tk/n0:.2f}%), depth {depth}")
        # one line per parameter column, in body order
        ci=0; line=[]
        def lay(s):
            global ci
            kind,key=rev[s]
            if kind=='r': lay(key[0]); lay(key[1]); return
            if kind=='*':
                c=cls[ci]; col=[r[ci] for r in rows]; ci+=1
                line.append('{'+symname(key)+'}^'+law(c,[val(x) for x in col])); return
            if kind=='G':
                c=cls[ci]; ci+=1; line.append('G' if c=='glue-const' else f'G<{c[5:]}>'); return
            c=cls[ci]; col=[r[ci] for r in rows]; ci+=1; used.add(s)
            line.append(f"L{s}^{law(c,col)}")
            if kind=='Q':
                c=cls[ci]; ci+=1
                if c!='glue-const': line[-1]+=f"<{c[5:]}>"
        try: lay(body); print(' '.join(line))
        except Exception as ex: print('(layout failed)',ex)
    for s in sorted(used): print(f"L{s} = {names[s][:300]}")
