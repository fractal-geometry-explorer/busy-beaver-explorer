"""Run-length closed-set search on a DeepMind segmented step map.
Each stack is a list of runs (symbol, count); counts are exact below C and
otherwise ('G', count mod m).  Abstract state: (mode, top nL runs of L, top nR
runs of R), padded with '#'.  G[L]/G[R]: every run window that may occur at the
top of a stack (so every window that occurs anywhere, see notes).  Sound: if no
reachable abstract state matches a `none` arm, the map never halts from s0."""
import sys
from cps import Map, match, build
H='#'
class CapErr(Exception): pass
def run(path, nL, nR, C=3, m=2, cap=8, maxstates=3_000_000, verbose=True, start=None):
    M=Map(path)
    n={'L':nL,'R':nR}
    def norm(c):
        if isinstance(c,int) and c>=C: return ('G',c%m)
        return c
    def inc(c):
        return norm(c+1) if isinstance(c,int) else ('G',(c[1]+1)%m)
    def dec(c):   # list of possible c-1 (c>=1); returns 0 for exhausted
        if isinstance(c,int): return [c-1]
        out=[('G',(c[1]-1)%m)]
        if C%m==c[1]%m: out.append(C-1)
        return out
    G={'L':set(),'R':set()}
    IDX={'L':{},'R':{}}
    def addG(t,w):
        if w in G[t]: return False
        G[t].add(w); IDX[t].setdefault(w[:-1],set()).add(w[-1]); return True
    newflag=[False]
    def refill(t,w):  # w has n-1 runs (top first); extend by one run
        if w and w[-1]==H: return [w+(H,)]
        return [w+(x,) for x in IDX[t].get(w,())]
    def pop1(t,w):
        """returns list of (elem, window'); elem H if empty"""
        top=w[0]
        if top==H: return [(H,w)]
        sym,c=top; out=[]
        for c2 in dec(c):
            if c2==0:
                for w2 in refill(t,w[1:]): out.append((sym,w2))
            else: out.append((sym,((sym,c2),)+w[1:]))
        return out
    def push1(t,w,e):
        if isinstance(e,int) and e>cap: raise CapErr()
        if w[0]!=H and w[0][0]==e: w2=((e,inc(w[0][1])),)+w[1:]
        else: w2=((e,1),)+w[:-1]
        if addG(t,w2): newflag[0]=True
        return w2
    def unpack(t,w,d):
        res=[((),w)]
        for _ in range(d):
            nr=[]
            for el,ww in res:
                if el and el[-1]==H: nr.append((el+(H,),ww)); continue
                for e,w2 in pop1(t,ww): nr.append((el+(e,),w2))
            res=nr
        return res
    s0=start or ('mD',(H,)*nL,(H,)*nR)
    for t in 'LR': addG(t,s0[1] if t=='L' else s0[2])
    seen={s0}; parent={s0:None}; halts=[]
    DL,DR=4,2
    it=0; changed=True
    while changed:
        changed=False; it+=1
        work=list(seen)
        while work:
            st=work.pop()
            mode,Lw,Rw=st
            for eL,wL in unpack('L',Lw,DL):
                for eR,wR in unpack('R',Rw,DR):
                    for patL,patR,res in M.rules[mode]:
                        env={}
                        if match(patL,eL,env,'L') and match(patR,eR,env,'R'): break
                    else: raise Exception('no arm %r %r %r'%(mode,eL,eR))
                    if res is None: halts.append((st,eL,eR)); continue
                    m2,xL,xR=res
                    oL,pL=build(xL,env,'L'); oR,pR=build(xR,env,'R')
                    newflag[0]=False
                    try:
                        if pL is None: L2=(H,)*nL
                        else:
                            L2=wL
                            for e in reversed([x for x in eL[pL:] if x!=H]): L2=push1('L',L2,e)
                        for e in reversed(oL): L2=push1('L',L2,e)
                        if pR is None: R2=(H,)*nR
                        else:
                            R2=wR
                            for e in reversed([x for x in eR[pR:] if x!=H]): R2=push1('R',R2,e)
                        for e in reversed(oR): R2=push1('R',R2,e)
                    except CapErr:
                        halts.append(('CAP',st,eL,eR)); continue
                    if newflag[0]: changed=True
                    s2=(m2,L2,R2)
                    if s2 not in seen:
                        seen.add(s2); parent[s2]=st; work.append(s2)
                        if len(seen)>maxstates: raise Exception('too many states')
        if verbose: print(f"iter {it}: states {len(seen)} GL {len(G['L'])} GR {len(G['R'])} halting {len(halts)}",flush=True)
        if halts: break
    run.parent=parent
    return halts,seen,G
if __name__=='__main__':
    a=sys.argv
    h,seen,G=run(a[1],int(a[2]),int(a[3]),C=int(a[4]),m=int(a[5]))
    print('RESULT','HALT-REACHABLE' if h else 'CLOSED',len(seen),len(G['L']),len(G['R']))
    for x in h[:2]:
        print('HALT',x)
        st=x[1] if x[0]=='CAP' else x[0]; p=[]
        while st: p.append(st); st=run.parent.get(st)
        for y in p[::-1][-20:]: print('   ',y)
