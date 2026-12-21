import sys, re
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, NeedSplit, Halted, Rep, Ctx, STATES, Lin
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
K=int(sys.argv[1]) if len(sys.argv)>1 else 9
NREP=int(sys.argv[2]) if len(sys.argv)>2 else 1
Z={'Z0':f"0 (001)^c+{K} 0 0 1 0",'Z1':f"1 0 (010)^c+{K} 0 1 0 0 1 0"}
def explore(s):
    c=Config.parse(s); tr=[]
    try:
        run(M,c,lambda c:False,max_moves=200000,trace=tr,rotate=True)
    except TouchContext as e:
        return str(e),(tr[-1][2] if tr else c)
    except Exception as e:
        return type(e).__name__+str(e)[:50], (tr[-1][2] if tr else c)
def sig_of(state,right,nrep):
    out=[];k=0;names='uvwxyz'
    for t in right:
        if isinstance(t,Ctx): break
        if isinstance(t,Rep) and t.n.c:
            out.append(f"({''.join(map(str,t.word))})^{names[k]}+{t.n.k}"); k+=1
            if k>=nrep: break
        elif isinstance(t,Rep): out.extend(''.join(map(str,t.word))*t.n.k)
        else: out.append(str(t))
    return (state,' '.join(out))
start=('C','1 1 0 1 1 (011)^u+0')
todo=[start]; seen={}
while todo:
    sig=todo.pop()
    if sig in seen: continue
    seen[sig]={}
    for zn,z in Z.items():
        for nrep in range(NREP,4):
            s2=sig_of(sig[0],[*__import__('bbtools.symtm',fromlist=['tokens']).tokens(sig[1])],nrep)
            s=f"L {z} {s2[0]}> {s2[1]} R"
            r,c=explore(s)
            if r=='L': break
        if r!='L':
            seen[sig][zn]=('FAIL',r,str(c)); continue
        ns=sig_of(STATES[c.state],c.right,NREP)
        seen[sig][zn]=(ns,nrep,' '.join(map(str,c.right)))
        todo.append(ns)
for sig,d in seen.items():
    for zn,v in d.items(): print(sig,zn,'->',v[:2])
print(len(seen),'signals')
