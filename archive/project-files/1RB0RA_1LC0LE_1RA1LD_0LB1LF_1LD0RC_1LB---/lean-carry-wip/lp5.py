import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, Rep, Ctx, STATES, tokens, Lin
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
SL=int(sys.argv[1]) if len(sys.argv)>1 else 4
MAXC=int(sys.argv[2]) if len(sys.argv)>2 else 12
ZT={'Z0':f"0 (001)^c+{SL} 0 0 1 0",'Z1':f"1 0 (010)^c+{SL} 0 1 0 0 1 0",'Z00':"0 0",'Z10':"1 0 0 1 0"}
def explore(s):
    c=Config.parse(s); tr=[]
    try:
        run(M,c,lambda c:False,max_moves=200000,trace=tr,rotate=True)
    except TouchContext as e:
        return str(e),(tr[-1][2] if tr else c)
    except Exception as e:
        return type(e).__name__+str(e)[:50], (tr[-1][2] if tr else c)
def norm(right):
    out=[];cells=0
    for t in right:
        if isinstance(t,Ctx) or cells>=MAXC: break
        if isinstance(t,Rep) and t.n.c:
            out.append(('R',t.word)); cells+=1
            # a symbolic rep: keep it, then continue a few cells
        elif isinstance(t,Rep):
            for _ in range(t.n.k):
                for x in t.word:
                    if cells<MAXC: out.append(x); cells+=1
        else: out.append(t); cells+=1
    # only one symbolic rep allowed: cut at the second
    o2=[];k=0
    for t in out:
        if isinstance(t,tuple):
            k+=1
            if k>1: break
        o2.append(t)
    return tuple(o2)
def fmt(sig):
    return ' '.join(f"({''.join(map(str,t[1]))})^u+{SL}" if isinstance(t,tuple) else str(t) for t in sig)
starts=[('C',norm(tokens(f'1 1 0 1 1 (011)^u+{SL}'))),('C',norm(tokens(f'1 1 0 1 1 0 1 1 (100)^u+{SL}')))]
todo=list(starts); seen={}
while todo:
    sig=todo.pop()
    if sig in seen: continue
    seen[sig]={}
    for zt in ZT:
        r,c=explore(f"L {ZT[zt]} {sig[0]}> {fmt(sig[1])} R")
        if r!='L':
            seen[sig][zt]=None; print(sig[0],fmt(sig[1]),'|',zt,'FAIL',r,c); continue
        ns=(STATES[c.state],norm(c.right))
        seen[sig][zt]=ns
        todo.append(ns)
for s,d in seen.items():
    print(s[0],fmt(s[1]))
    for zt,v in d.items(): print('     ',zt,'->',v and (v[0]+' '+fmt(v[1])))
print(len(seen),'signals')
