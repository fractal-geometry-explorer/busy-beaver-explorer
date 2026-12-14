"""Exact left stack, abstract right stack: post* saturation.
Control = (mode, Rabs); stack = L (exact symbols 0..cap, bottom marker 'Z').
Rabs = top runs of R (nR runs, counts exact < C else ('G', c mod m)), refilled
by ANY run when exhausted (sound over-approximation of R).
If no HALT control is reachable, the map never halts from s0."""
import sys, itertools
from cps import Map, match, build
H='#'; Z='Z'
def main(path, nR, C, m, cap):
    M=Map(path)
    ALPH=list(range(cap+1))
    RSYM=['L2','L5']
    CNTS=list(range(1,C))+[('G',r) for r in range(m)]
    ALLRUNS=[(s,c) for s in RSYM for c in CNTS]
    def norm(c): return ('G',c%m) if isinstance(c,int) and c>=C else c
    def inc(c): return norm(c+1) if isinstance(c,int) else ('G',(c[1]+1)%m)
    def dec(c):
        if isinstance(c,int): return [c-1]
        out=[('G',(c[1]-1)%m)]
        if C%m==c[1]%m: out.append(C-1)
        return out
    UNK='?'   # unknown below
    def rpop(w):
        # w: tuple of runs, ends with H (bottom) or UNK (unknown below) possibly; len<=nR then marker
        top=w[0]
        if top==H: return [(H,w)]
        if top==UNK:
            out=[(H,(H,))]
            for r in ALLRUNS: out+= [(e,w2) for e,w2 in rpop((r,UNK))]
            return out
        s,c=top; out=[]
        for c2 in dec(c):
            if c2==0: out.append((s,w[1:]))
            else: out.append((s,((s,c2),)+w[1:]))
        return out
    def rpush(w,e):
        if w[0] not in (H,UNK) and w[0][0]==e: w2=((e,inc(w[0][1])),)+w[1:]
        else: w2=((e,1),)+w
        # truncate to nR runs + marker
        runs=[x for x in w2 if x not in (H,UNK)]
        if len(runs)>nR: return tuple(runs[:nR])+(UNK,)
        return w2
    def runpack(w,d):
        res=[((),w)]
        for _ in range(d):
            nr=[]
            for el,ww in res:
                if el and el[-1]==H: nr.append((el+(H,),ww)); continue
                for e,w2 in rpop(ww): nr.append((el+(e,),w2))
            res=nr
        return res
    # Rules: control (mode,Rw) with L top seq.  We generate lazily.
    DL=4
    rel=set(); eps=set(); out_by_state={}
    def addT(t):
        if t in rel: return False
        rel.add(t); out_by_state.setdefault(t[0],set()).add((t[1],t[2])); work.append(t); return True
    work=[]
    init=('C',('mD',(H,)),())   # control, top seq consumed so far
    F='FINAL'
    addT((init,Z,F))
    halts=[]; capped=[]
    mids={}
    def ctl(mode,Rw,pref=()): return ('C',(mode,Rw),pref)
    eps_by_src={}
    def addEps(p,q):
        if (p,q) in eps: return
        eps.add((p,q)); eps_by_src.setdefault(q,set()).add(p)
        for (g,r) in list(out_by_state.get(q,())): addT((p,g,r))
    def apply(c, gamma, q):
        """c control with prefix; gamma top symbol read; q target state."""
        _,(mode,Rw),pref=c
        seq=pref+(gamma,)
        if gamma!=Z and len(seq)<DL:
            addT((('C',(mode,Rw),seq),'*',q)) if False else None
            # go to intermediate control: pop gamma
            c2=('C',(mode,Rw),seq)
            addEps(c2,q); return
        # we have seq of length DL or ending in Z: decide
        eL=tuple(x if x!=Z else H for x in seq)
        if eL[-1]==H: eL=eL+(H,)*(DL-len(eL))
        for eR,wR in runpack(Rw,2):
            for patL,patR,res in M.rules[mode]:
                env={}
                if match(patL,eL,env,'L') and match(patR,eR,env,'R'): break
            else: raise Exception('no arm %r %r %r'%(mode,eL,eR))
            if res is None: halts.append((mode,Rw,eL,eR)); continue
            m2,xL,xR=res
            oL,pL=build(xL,env,'L'); oR,pR=build(xR,env,'R')
            # new R window
            if pR is None: R2=(H,)
            else:
                R2=wR
                for e in reversed([x for x in eR[pR:] if x!=H]): R2=rpush(R2,e)
            for e in reversed(oR): R2=rpush(R2,e)
            # new L: push back eL[pL:] (non-H) then oL ; if nil tail -> stack is just oL + Z
            if pL is None: pushes=list(oL)+[Z]; tgt=F_or_new()
            else:
                pushes=list(oL)+[x for x in eL[pL:] if x!=H]
                if seq[-1]==Z: pushes=pushes+[Z]
            if any(isinstance(x,int) and x>cap for x in pushes): capped.append((mode,Rw,eL)); continue
            c2=('C',(m2,R2),())
            target = F if (pL is None or seq[-1]==Z) else q
            # push word pushes (top first) from c2 to target
            if not pushes: addEps(c2,target); continue
            prev=c2
            for i,x in enumerate(pushes):
                if i==len(pushes)-1: nxt=target
                else:
                    key=(m2,R2,tuple(pushes[:i+1]))
                    nxt=mids.setdefault(key,('M',len(mids)))
                    # mid states for same prefix but different target must be distinct: include target
                addT((prev,x,nxt)); prev=nxt
    def F_or_new(): return F
    n=0
    while work:
        t=work.pop(); n+=1
        p,g,q=t
        for e in list(eps_by_src.get(p,())): addT((e,g,q))
        if p[0]=='C': apply(p,g,q)
        if n%200000==0: print('trans',len(rel),'eps',len(eps),'work',len(work),flush=True)
        if halts: break
    ctrls=set(t[0] for t in rel if t[0][0]=='C' and t[0][2]==())
    print('RESULT', 'HALT-REACHABLE' if halts else 'CLOSED', 'controls',len(ctrls),'trans',len(rel),'capped',len(capped))
    for h in halts[:5]: print('  halt',h)
    for h in capped[:3]: print('  cap',h)
    return halts,rel
if __name__=='__main__':
    a=sys.argv
    main(a[1],int(a[2]),int(a[3]),int(a[4]),int(a[5]))
