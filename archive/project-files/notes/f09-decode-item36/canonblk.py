import sys
sys.path.insert(0,'/home/user/bbe/tools/py')
from bbtools import seqtm, symtm
from bbtools.symtm import Rep, Lin
def rot(w,k): return w[k:]+w[:k]
def absorb(toks):
    """toks: list of ints and Reps (single var). Maximize reps: merge literal copies into adjacent reps, rotating as needed."""
    toks=list(toks)
    changed=True
    while changed:
        changed=False
        for i,t in enumerate(toks):
            if not isinstance(t,Rep): continue
            L=len(t.word)
            # absorb following copies
            nxt=toks[i+1:i+1+L]
            if len(nxt)==L and all(isinstance(x,int) for x in nxt) and tuple(nxt)==t.word:
                toks[i:i+1+L]=[Rep(t.word,t.n+1)]; changed=True; break
            # absorb preceding copies
            pre=toks[max(0,i-L):i]
            if len(pre)==L and all(isinstance(x,int) for x in pre) and tuple(pre)==t.word:
                toks[i-L:i+1]=[Rep(t.word,t.n+1)]; changed=True; break
        if changed: continue
        # try rotating a rep forward: (w)^n x  with x=w[0] -> x (w')^n ; if then preceded literal matches w' better... do only if enables absorb
        for i,t in enumerate(toks):
            if not isinstance(t,Rep): continue
            L=len(t.word)
            for j in range(1,L):
                # rotate right: (w)^n w[:j] -> w[:j] (rot(w,j))^n
                nxt=toks[i+1:i+1+j]
                if len(nxt)==j and all(isinstance(x,int) for x in nxt) and tuple(nxt)==t.word[:j]:
                    w2=rot(t.word,j)
                    cand=toks[:i]+list(t.word[:j])+[Rep(w2,t.n)]+toks[i+1+j:]
                    k=i+j
                    after=cand[k+1:k+1+L]; before=cand[k-L:k]
                    if (len(after)==L and all(isinstance(x,int) for x in after) and tuple(after)==w2):
                        toks=cand; changed=True; break
            if changed: break
    return toks
def canon_cfg(cfg):
    def fix(side):
        out=[]
        for t in side:
            if isinstance(t,seqtm.Seq):
                alts=tuple(tuple(absorb(a)) for a in t.alts)
                out.append(seqtm.Seq(alts,t.params,t.name,t.rev))
            else: out.append(t)
        return absorb(out) if all(not isinstance(x,seqtm.Seq) for x in out) else out
    cfg.left=fix(cfg.left); cfg.right=fix(cfg.right)
    # also absorb within plain stretches between seqs
    def plain(side):
        res=[];buf=[]
        for t in side:
            if isinstance(t,(seqtm.Seq,symtm.Ctx,symtm.Blank)):
                res+=absorb(buf); buf=[]; res.append(t)
            else: buf.append(t)
        return res+absorb(buf)
    cfg.left=plain(cfg.left); cfg.right=plain(cfg.right)
    return cfg
