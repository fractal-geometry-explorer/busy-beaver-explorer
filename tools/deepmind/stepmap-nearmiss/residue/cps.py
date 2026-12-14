"""n-gram closed-set search on a DeepMind segmented step map.
Abstract state: (mode, top nL of L, top nR of R), stacks padded with '#'.
GL/GR: all n-windows that may occur in a stack.  Sound over-approximation:
if no abstract state reaches a `none` arm, the map never halts from s0."""
import sys, itertools
from leanmap import parse, split_top, strip_paren, parse_list, parse_elem
H='#'
class CapErr(Exception): pass
class Map:
    def __init__(s, path):
        s.funcs,_=parse(path)
        s.rules={}   # mode -> list of (patL, patR, result)
        for lhs,rhs in s.funcs['stepMacro']:
            mode=lhs[0][1:]
            s.rules.setdefault(mode,[]).append((parse_list(lhs[1]),parse_list(lhs[2]),s.parse_res(rhs,True)))
        for fn,arms in s.funcs.items():
            if fn in ('stepMacro','zWord','wordR','wordL','pfxL','pfxR','modeOf','oWord','oneWord','wWord') or fn.startswith('s'): 
                if fn!='stepAL' and fn!='stepAR': continue
            if fn=='stepMacro': continue
            if len(arms[0][0])!=2: continue
            s.rules['F:'+fn]=[(parse_list(l[0]),parse_list(l[1]),s.parse_res(r,False)) for l,r in arms]
    def parse_res(s, rhs, some):
        rhs=rhs.strip()
        if rhs=='none': return None
        if some:
            assert rhs.startswith('some'), rhs
            rhs=strip_paren(rhs[4:].strip())
        rhs=strip_paren(rhs)
        if rhs.startswith('.'):
            pass
        m=rhs.split(None,1)
        if not rhs.startswith('.') and not rhs.startswith('('):
            fn,args=rhs.split(None,1)
            # args: two list exprs, each possibly parenthesised
            a=[];d=0;cur=''
            for ch in args.strip():
                if ch=='(':
                    d+=1
                if ch==')': d-=1
                cur+=ch
                if d==0 and cur.strip() and (ch==')' or ch==' '):
                    if cur.strip(): a.append(cur.strip()); cur=''
            if cur.strip(): a.append(cur.strip())
            a=[x for x in a if x]
            assert len(a)==2,(rhs,a)
            return ('F:'+fn, parse_list(a[0]), parse_list(a[1]))
        parts=split_top(rhs)
        return (parts[0][1:], parse_list(parts[1]), parse_list(parts[2]))

def match(pat, w, env, tag):
    elems,tail=pat
    for i,e in enumerate(elems):
        if i>=len(w): raise Exception('window too small')
        x=w[i]
        if x==H: return False
        if e[0]=='lit':
            if x!=e[1]: return False
        elif e[0]=='var':
            if not isinstance(x,int) or x<e[2]: return False
            env[e[1]]=x-e[2]
    p=len(elems)
    if tail[0]=='nil':
        if p>=len(w): raise Exception('window too small (nil)')
        if w[p]!=H: return False
    elif tail[0]=='var': env[tail[1]]=('rest',tag,p)
    return True
def build(expr, env, tag):
    elems,tail=expr
    out=[]
    for e in elems:
        if e[0]=='lit': out.append(e[1])
        else: out.append(env[e[1]]+e[2])
    if tail[0]=='nil': return out, None
    r=env[tail[1]]; assert r[0]=='rest' and r[1]==tag,(r,tag)
    return out, r[2]
def run(path, nL, nR, cap=8, maxstates=2_000_000, verbose=True, seed=None, frozen=False):
    viol={}
    M=Map(path)
    s0=('mD',(H,)*nL,(H,)*nR)
    G={'L':{(H,)*nL}, 'R':{(H,)*nR}}
    n={'L':nL,'R':nR}
    if seed:
        for t in 'LR': G[t]|=set(seed[t])
    IDX={t:{} for t in 'LR'}
    for t in 'LR':
        for g in G[t]: IDX[t].setdefault(g[:-1],set()).add(g[-1])
    seen={s0}; work=[s0]; halts=[]; parent={s0:None}
    def exts(tag, w, p):
        # all ext of length p such that windows of w+ext are in G
        res=[()]
        for j in range(p):
            nr=[]
            for e in res:
                seq=w+e
                base=seq[j+1:]   # length n-1
                if base and base[-1]==H: nr.append(e+(H,)); continue
                for x in IDX[tag].get(base,()): nr.append(e+(x,))
            res=nr
        return res
    def newstack(tag, w, out, p, env):
        nn=n[tag]
        if p is None:  # nil tail
            seq=tuple(out)+(H,)*nn
            res=[(seq, ())]
        else:
            res=[(tuple(out)+w[p:]+e, e) for e in exts(tag,w,p)]
        outs=[]
        for seq,_ in res:
            for v in seq:
                if isinstance(v,int) and v>cap: raise CapErr()
            new=False
            for i in range(0, len(seq)-nn+1):
                g=seq[i:i+nn]
                if g not in G[tag] and frozen: viol.setdefault((tag,g),CUR[0]); continue
                if g not in G[tag]: G[tag].add(g); IDX[tag].setdefault(g[:-1],set()).add(g[-1]); new=True
            outs.append((seq[:nn],new))
        return outs
    changed=True; it=0; CUR=[None]
    while changed:
        changed=False; it+=1
        work=list(seen)
        while work:
            st=work.pop()
            mode,Lw,Rw=st
            CUR[0]=st
            for patL,patR,res in M.rules[mode]:
                env={}
                if match(patL,Lw,env,'L') and match(patR,Rw,env,'R'):
                    break
            else:
                raise Exception('no arm matched %r'%(st,))
            if res is None:
                halts.append(st); continue
            m2,eL,eR=res
            oL,pL=build(eL,env,'L'); oR,pR=build(eR,env,'R')
            try: NL=newstack('L',Lw,oL,pL,env)
            except CapErr: halts.append(('CAP',)+st); continue
            for Lw2,nl in NL:
                for Rw2,nr in newstack('R',Rw,oR,pR,env):
                    if nl or nr: changed=True
                    s2=(m2,Lw2,Rw2)
                    if s2 not in seen:
                        seen.add(s2); parent[s2]=st; work.append(s2)
                        if len(seen)>maxstates: raise Exception('too many states')
        if verbose: print(f"iter {it}: states {len(seen)} GL {len(G['L'])} GR {len(G['R'])} halting {len(halts)}",flush=True)
        if halts: break
    run.parent=parent; run.viol=viol
    return halts, seen, G
if __name__=='__main__':
    path=sys.argv[1]; nL=int(sys.argv[2]); nR=int(sys.argv[3])
    h,seen,G=run(path,nL,nR)
    print('RESULT', 'HALT-REACHABLE' if h else 'CLOSED (never halts)', len(seen))
    for x in h[:5]: print('  ',x)
