"""Per-trip checkpoints for bsim (any block size): the moment D, on the first blank cell after the final a 1^8,
writes 1 and steps left as A. The tape is then re-gridded with the head on a block boundary."""
from bsim import *
import bsim
def fine(s,maxsteps=4000):
    """cell-level run near the right end. returns True if stopped at a checkpoint (tape regridded: head = last cell of L)."""
    K=bsim.K
    cells=[]; take=0
    while s.L and take<3:
        v=s.L[-1][0]; s.pop1(s.L); cells=[int(c) for c in v]+cells; take+=1
    base=len(cells)
    for v,c in s.R[::-1]:
        cells+= [int(x) for x in v]*c
    s.R=[]
    n0=len(cells); cells+=[0]*(8*K)
    pos= base if s.d else base-1
    st=s.st; k=0; hi=max([i for i,x in enumerate(cells) if x],default=-1)
    ck=False
    while 0<=pos<len(cells)-2 and k<maxsteps:
        y=cells[pos]; t=TR[(st,y)]
        if t is None: s.halted=True; break
        if st==3 and y==0 and pos==hi+1 and pos>=9 and all(cells[pos-8:pos]) and cells[pos-9]==0:
            cells[pos]=1; pos-=1; st=0; k+=1; ck=True; break
        cells[pos]=t[0]; pos+=t[1]; st=t[2]; k+=1
        if cells[pos-t[1]] and pos-t[1]>hi: hi=pos-t[1]
    s.steps+=k; s.st=st
    # rebuild stacks
    end=max([i for i,x in enumerate(cells) if x],default=-1)+1
    if ck:
        # head at pos, facing left: L gets cells[0..pos], regrid from the head
        ltoks=dump_side(s.L,'l')+tok(''.join(map(str,cells[:pos+1])),[], 'n')
        s.L=chunk(merge(ltoks),True)
        s.R=chunk(tok(''.join(map(str,cells[pos+1:end])),[],'n'),False); s.d=0
        return True
    # not a checkpoint: put the cells back on the grid; head must sit on a boundary
    if pos<0:
        tot=cells[:max(end,0)]
        while len(tot)%K: tot.append(0)
        for i in range(len(tot)-K,-1,-K): s.push(s.R,''.join(map(str,tot[i:i+K])),1)
        s.d=0
    else:
        # ran out of budget or window: align the head to a boundary by continuing cell steps (rare); regrid instead
        left=cells[:pos+1] if False else cells[:pos]
        ltoks=dump_side(s.L,'l')+tok(''.join(map(str,left)),[],'n')
        s.L=chunk(merge(ltoks),True)
        s.R=chunk(tok(''.join(map(str,cells[pos:end])),[],'n'),False); s.d=1
    return False
def dump_side(S,side):
    b,t=tokens_of_runs(S); return tok(t,b,'l')
_tok=bsim.tok
def tok(t,big,strip):
    if strip=='n':
        return _tok('1'+t+'1',big,'l')[0:0] or _tok_nostrip(t,big)
    return _tok(t,big,strip)
def _tok_nostrip(t,big):
    # tokenise without stripping zeros: protect with sentinels is wrong for merging, so tokenise raw
    lead=len(t)-len(t.lstrip('0')); 
    out=_tok(t,big,'l') if t.strip('0') else []
    trail=len(t)-len(t.rstrip('0')) if t.strip('0') else 0
    core=_tok(t.strip('0'),big,'l') if t.strip('0') else []
    res=([('0',lead)] if lead else [])+core+([('0',trail)] if trail else [])
    if not t.strip('0') and t: res=[('0',len(t))]
    return res
def merge(toks):
    out=[]
    for k,c in toks:
        if out and out[-1][0]==k: out[-1]=(k,out[-1][1]+c)
        else: out.append((k,c))
    # re-tokenise the seam cheaply: join small neighbourhood is skipped; canonical form is restored by dump()
    return out
def near_end(s):
    return (not s.R) or (len(s.R)<=2 and sum(c for v,c in s.R)<=2)
def run_to_ckpt(s,maxmacro=10**9):
    """advance until the next per-trip checkpoint; returns left token string (canonical) or None"""
    n=0
    while n<maxmacro and not s.halted:
        if near_end(s) and s.st in (2,3) and s.d==1:
            if fine(s):
                l,r=dump(s); return show(l),show(r)
            if s.halted: return None
            continue_ok=True
        s.step(); n+=1
    return None
