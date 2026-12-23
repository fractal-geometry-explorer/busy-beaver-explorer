#!/usr/bin/env python3
"""levels.py SKELETON.json [--show K] [--width W] | levels.py SKELETON.json --verify TOKENS.bin
Reads the output of `repair2` (Re-Pair modulo exponents on a head-turn sequence) and reports the hierarchy:
loop depth, how much of the run sits inside loops of each depth, and whether the parameters of each loop's copies
(exponents of inner loops, long jumps) are constant, affine or quadratic in the copy index.
Prints one JSON line of metrics; with --show K also the K largest top-level elements as nested loop expressions,
with a parameter written as a+b*i when it is affine in the loop index i, c!k when it is the constant c with k
exceptions, and ?{...} when it is irregular.
--verify expands the grammar back to tokens and compares with the token file (the grammar is lossless)."""
import sys, json, collections
sys.setrecursionlimit(100000)
def tname(a,b=None):
    s=f"{'<>'[(a>>3)&1]}{'ABCDEF'[a&7]}{'e' if a&16 else ''}"
    return s+(f"{b:+d}" if b is not None else '')
class Sk:
    def __init__(s,path):
        d=json.load(open(path)); s.S=d['symbols']; s.top=d['top']; s.tokens=d['tokens']
        s.ar=[0]*len(s.S); s.fix=[0]*len(s.S)
        for i,(t,a,b) in enumerate(s.S):
            if t=='T': s.ar[i]=0; s.fix[i]=1
            elif t=='J': s.ar[i]=1; s.fix[i]=1
            elif t=='R': s.ar[i]=s.ar[a]+s.ar[b]; s.fix[i]=s.fix[a]+s.fix[b] if s.fix[a] and s.fix[b] else 0
            else: s.ar[i]=1; s.fix[i]=0
    # token length of sym given its params (list slice)
    def length(s,i,p):
        if s.fix[i]: return s.fix[i]
        t,a,b=s.S[i]
        if t=='R': return s.length(a,p[:s.ar[a]])+s.length(b,p[s.ar[a]:])
        e=p[0]
        if isinstance(e,int): return e*s.length(a,[])
        return sum(s.length(a,r) for r in e['rows'])
    # walk all loops: yield (depth, sym a, entry, tokens)
    def loops(s,i,p,depth,out):
        t,a,b=s.S[i]
        if t in 'TJ': return
        if t=='R':
            if s.ar[i]==0 and not s.hasloop(i): return
            s.loops(a,p[:s.ar[a]],depth,out); s.loops(b,p[s.ar[a]:],depth,out); return
        e=p[0]
        if isinstance(e,int):
            L=e*s.length(a,[]); out.append((depth,a,e,None,L))
            # inner loops of a param-free body are identical copies; record once with weight e
            sub=[]; s.loops(a,[],depth+1,sub)
            for (d2,a2,m2,r2,L2) in sub: out.append((d2,a2,m2,r2,L2*e))
        else:
            L=sum(s.length(a,r) for r in e['rows']); out.append((depth,a,e['m'],e['rows'],L))
            for r in e['rows']: s.loops(a,r,depth+1,out)
    def hasloop(s,i):
        if not hasattr(s,'_hl'): 
            s._hl=[False]*len(s.S)
            for j,(t,a,b) in enumerate(s.S): s._hl[j]= t=='P' or (t=='R' and (s._hl[a] or s._hl[b]))
        return s._hl[i]
def colval(x): return x['m'] if isinstance(x,dict) else x
def classify(col):
    if len(col)<3: return 'short'
    d=col
    for name in ('const','affine','quadratic'):
        d=[d[i+1]-d[i] for i in range(len(d)-1)]
        if not any(d): return name
        if len(d)<3: break
    c,k=collections.Counter(col).most_common(1)[0]
    if k>=0.9*len(col): return 'defects'   # constant with fewer than 10% exceptions
    return 'irregular'
def rowclass(rows):
    if rows is None: return ['const']
    n=len(rows[0])
    if any(len(r)!=n for r in rows): return ['ragged']
    return [classify([colval(r[c]) for r in rows]) for c in range(n)]
RANK={'const':0,'short':0,'affine':1,'quadratic':2,'defects':3,'irregular':4,'ragged':4}
def fmt(sk,i,p,idx=None,width=10**9):
    """expression for sym i with params p. idx: None or (rows, column offset) to print laws."""
    out=[]
    def rec(i,p,law):
        t,a,b=sk.S[i]
        if t=='T': out.append(tname(a,b)); return
        if t=='J': out.append(tname(a)+'['+(law[0] if law else str(p[0]))+']'); return
        if t=='R':
            rec(a,p[:sk.ar[a]],law[:sk.ar[a]] if law else None); rec(b,p[sk.ar[a]:],law[sk.ar[a]:] if law else None); return
        e=p[0]; ex=law[0] if law else str(colval(e))
        if isinstance(e,int):
            out.append('('); rec(a,[],None); out.append(')^'+ex)
        else:
            rows=e['rows']; n=len(rows[0]); lw=None
            if all(len(r)==n for r in rows):
                lw=[]
                for c in range(n):
                    col=[colval(r[c]) for r in rows]; k=classify(col)
                    if k=='const' or (k=='short' and len(set(col))==1): lw.append(str(col[0]))
                    elif k=='affine': lw.append(f"{col[0]}{col[1]-col[0]:+d}i")
                    elif k=='short': lw.append('{'+','.join(map(str,col))+'}')
                    elif k=='defects':
                        c0,k0=collections.Counter(col).most_common(1)[0]; lw.append(f"{c0}!{len(col)-k0}")
                    else: lw.append(('quad' if k=='quadratic' else '?')+'{'+','.join(map(str,col[:4]))+',..}')
            out.append('['); rec(a,rows[0],lw); out.append(']^'+ex+('' if lw else '~ragged'))
    rec(i,p,None)
    s=' '.join(out).replace('( ','(').replace(' )',')').replace('[ ','[').replace(' ]',']')
    return s if len(s)<=width else s[:width]+' …'
def expand(sk):
    """the token keys of the whole sequence, regenerated from the grammar and its parameters"""
    out=[]
    def rec(i,p):
        t,a,b=sk.S[i]
        if t=='T': out.append(((b+(1<<40))<<5)|a)
        elif t=='J': out.append(((p[0]+(1<<40))<<5)|a)
        elif t=='R': rec(a,p[:sk.ar[a]]); rec(b,p[sk.ar[a]:])
        else:
            e=p[0]
            if isinstance(e,int):
                k=len(out); rec(a,[]); w=out[k:]; out.extend(w*(e-1))
            else:
                for r in e['rows']: rec(a,r)
    for e in sk.top: rec(e['s'],e['p'])
    return out
def main():
    sk=Sk(sys.argv[1]); n0=sk.tokens
    if '--verify' in sys.argv:
        import array
        raw=array.array('q'); f=open(sys.argv[sys.argv.index('--verify')+1],'rb'); raw.frombytes(f.read()); raw=raw[:n0]
        ok=list(raw)==expand(sk); print('lossless' if ok else 'MISMATCH'); sys.exit(0 if ok else 1)
    allloops=[]
    for e in sk.top: sk.loops(e['s'],e['p'],1,allloops)
    bydepth=collections.Counter(); law=collections.Counter(); maxd=0
    for (d,a,m,rows,L) in allloops:
        maxd=max(maxd,d)
    # tokens inside loops of depth >= d (outermost loop at depth d counted once)
    for (d,a,m,rows,L) in allloops: bydepth[d]+=L
    # law of outermost loops (depth 1), token weighted; a loop is as bad as its worst column, including inner loops
    def worst(a,rows):
        w=max(RANK[c] for c in rowclass(rows))
        if rows is not None:
            sub=[]
            for r in rows: sk.loops(a,r,2,sub)
            # group inner loops per row is costly; classify each inner loop on its own
            for (_,a2,m2,r2,_) in sub: w=max(w,max(RANK[c] for c in rowclass(r2)))
        return w
    names=['const','affine','quadratic','defects','irregular']
    for (d,a,m,rows,L) in allloops:
        if d==1: law[names[worst(a,rows)]]+=L
    toplens=sorted((e['n'] for e in sk.top),reverse=True)
    nrules=sum(1 for t in sk.S if t[0] in 'RP')
    def nleaves(p): return sum(1+sum(nleaves(r) for r in x['rows']) if isinstance(x,dict) else 1 for x in p)
    leaves=sum(nleaves(e['p']) for e in sk.top)
    res=dict(tokens=n0,top=len(sk.top),rules=nrules,params=leaves,size=len(sk.top)+2*nrules+leaves,depth=maxd,
             in_loops={str(d):round(bydepth[d]/n0,4) for d in sorted(bydepth)},
             law={k:round(v/n0,4) for k,v in law.items()},
             largest_top=round(toplens[0]/n0,4),top10=round(sum(toplens[:10])/n0,4))
    # the largest outermost loops whose copies carry parameters: copies, share of the run, counters and their slopes
    big=[]
    for (d,a,m,rows,L) in sorted(allloops,key=lambda x:-x[4]):
        if d!=1 or rows is None: continue
        n=len(rows[0]); 
        if any(len(r)!=n for r in rows): big.append(dict(copies=m,share=round(L/n0,4),ragged=True))
        else:
            cls=[classify([colval(r[c]) for r in rows]) for c in range(n)]
            slopes=sorted(colval(rows[1][c])-colval(rows[0][c]) for c in range(n) if cls[c]=='affine')
            big.append(dict(copies=m,share=round(L/n0,4),columns=dict(collections.Counter(cls)),slopes=slopes[:12]))
        if len(big)>=8: break
    res['phase_loops']=big
    # counter phases: outermost loops (any depth) with >= 8 copies and at least one parameter affine in the copy
    # index with nonzero slope; share of the run they cover
    cs=0; skip=None; ncp=0
    for (d,a,m,rows,L) in allloops:
        if skip is not None and d>skip: continue
        skip=None
        if rows is None or m<8: continue
        n=len(rows[0])
        if any(len(r)!=n for r in rows): continue
        if any(classify([colval(r[c]) for r in rows])=='affine' for c in range(n)): cs+=L; ncp+=1; skip=d
    res['counter_share']=round(cs/n0,4); res['counter_phases']=ncp
    # parameters left after the laws: a constant, affine or quadratic column costs 1, 2 or 3, a constant with k
    # exceptions 1+2k, any other column one per copy; identical tables are counted once
    seen=set(); resid=0
    def cost(rows):
        n=len(rows[0])
        if any(len(r)!=n for r in rows): return sum(len(r) for r in rows)
        c=0
        for j in range(n):
            col=[colval(r[j]) for r in rows]; k=classify(col)
            if k=='const': c+=1
            elif k=='affine': c+=2
            elif k=='quadratic': c+=3
            elif k=='defects': c+=1+2*(len(col)-collections.Counter(col).most_common(1)[0][1])
            else: c+=len(col)
        return c
    for (d,a,m,rows,L) in allloops:
        if rows is None: continue
        h=hash((a,json.dumps(rows)))
        if h in seen: continue
        seen.add(h); resid+=cost(rows)
    resid+=sum(len(e['p']) for e in sk.top)
    res['residual_params']=resid; res['residual_size']=len(sk.top)+2*nrules+resid
    print(json.dumps(res))
    if '--show' in sys.argv:
        k=int(sys.argv[sys.argv.index('--show')+1]); w=int(sys.argv[sys.argv.index('--width')+1]) if '--width' in sys.argv else 1500
        for e in sorted(sk.top,key=lambda e:-e['n'])[:k]:
            print(f"--- {e['n']} tokens ({100*e['n']/n0:.2f}%)"); print(fmt(sk,e['s'],e['p'],width=w))
main()
