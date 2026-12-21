import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, NeedSplit, Halted, Rep, Ctx, STATES, tokens
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
def Z(t,k):
    return {'Z0':f"0 (001)^c+{k} 0 0 1 0",'Z1':f"1 0 (010)^c+{k} 0 1 0 0 1 0",'Z00':"0 0",'Z10':"1 0 0 1 0"}[t]
def explore(s):
    c=Config.parse(s); tr=[]
    try:
        run(M,c,lambda c:False,max_moves=200000,trace=tr,rotate=True)
    except TouchContext as e:
        return str(e),(tr[-1][2] if tr else c)
    except Exception as e:
        return type(e).__name__+str(e)[:50], (tr[-1][2] if tr else c)
def sig_of(state,right,nrep):
    out=[];k=0
    for t in right:
        if isinstance(t,Ctx): break
        if isinstance(t,Rep) and t.n.c:
            out.append(f"({''.join(map(str,t.word))})^u+{t.n.k}"); k+=1
            if k>=nrep: break
        elif isinstance(t,Rep): out.extend(''.join(map(str,t.word))*t.n.k)
        else: out.append(str(t))
    return (state,' '.join(out))
starts=[('C','1 1 0 1 1 (011)^u+0'),('C','1 1 0 1 1 0 1 1 (100)^u+0')]
todo=list(starts); seen={}
it=0
while todo and it<60:
    it+=1
    sig=todo.pop()
    if sig in seen: continue
    seen[sig]={}
    for zt in ['Z0','Z1','Z00','Z10']:
        res=None
        for k in (range(0,8) if zt in('Z0','Z1') else [0]):
            for nrep in (1,2):
                st,pre=sig_of(sig[0],tokens(sig[1]),nrep)
                s=f"L {Z(zt,k)} {st}> {pre} R"
                r,c=explore(s)
                if r=='L': res=(k,nrep,c); break
            if res: break
        if not res:
            seen[sig][zt]=('FAIL',r,str(c)); continue
        k,nrep,c=res
        ns=sig_of(STATES[c.state],c.right,1)
        seen[sig][zt]=(ns,k,nrep,' '.join(map(str,c.right)),str(c.steps))
        todo.append(ns); print(sig,zt,"->",ns,k,nrep,flush=True)
for sig,d in seen.items():
    print(sig)
    for zt,v in d.items(): print('   ',zt,'->',v)
print(len(seen),'signals')
