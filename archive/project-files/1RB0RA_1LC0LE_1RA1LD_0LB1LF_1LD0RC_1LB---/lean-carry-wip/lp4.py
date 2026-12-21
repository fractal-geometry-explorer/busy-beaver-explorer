import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, NeedSplit, Halted, Rep, Ctx, STATES, tokens
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
ZT={'Z0':"0 (001)^c 0 0 1 0",'Z1':"1 0 (010)^c 0 1 0 0 1 0",'Z00':"0 0",'Z10':"1 0 0 1 0"}
def explore(s):
    c=Config.parse(s); tr=[]
    try:
        run(M,c,lambda c:False,max_moves=200000,trace=tr,rotate=True)
    except TouchContext as e:
        return str(e),(tr[-1][2] if tr else c)
    except Exception as e:
        return type(e).__name__+str(e)[:50], (tr[-1][2] if tr else c)
def lits(right):
    """right tokens -> list of literal tokens with symbolic reps kept as single tokens"""
    out=[]
    for t in right:
        if isinstance(t,Ctx): break
        if isinstance(t,Rep) and not t.n.c: out.extend(list(t.word)*t.n.k)
        else: out.append(t)
    return out
def fmt(toks):
    s=[]
    for t in toks:
        if isinstance(t,Rep): s.append(f"({''.join(map(str,t.word))})^u+{t.n.k}")
        else: s.append(str(t))
    return ' '.join(s)
def minimal(state, toks, zt):
    """smallest prefix of toks (in tokens) such that processing doesn't touch R"""
    for d in range(1,len(toks)+1):
        pre=toks[:d]
        if sum(isinstance(t,Rep) for t in pre)>1: return None
        r,c=explore(f"L {ZT[zt]} {state}> {fmt(pre)} R")
        if r=='L': return d,c
        if r!='R': return ('ERR',r,str(c))
    return None
starts=[('C',tuple(tokens('1 1 0 1 1 (011)^u'))),('C',tuple(tokens('1 1 0 1 1 0 1 1 (100)^u')))]
todo=list(starts); seen={}
while todo:
    sig=todo.pop()
    if sig in seen: continue
    seen[sig]={}
    for zt in ZT:
        m=minimal(sig[0],list(sig[1]),zt)
        if m is None or m[0]=='ERR': seen[sig][zt]=('FAIL',m); print(fmt(sig[1]),sig[0],zt,'FAIL',m); continue
        d,c=m
        new=lits(c.right)
        # truncate new signal: keep up to and including first symbolic rep, cap at 14 literals
        out=[];k=0
        for t in new:
            out.append(t)
            if isinstance(t,Rep): break
            if len(out)>=14: break
        ns=(STATES[c.state],tuple(out))
        seen[sig][zt]=(ns,d)
        print(sig[0],fmt(sig[1]),'|',zt,'read',d,'->',ns[0],fmt(ns[1]),flush=True)
        todo.append(ns)
print(len(seen),'signals')
