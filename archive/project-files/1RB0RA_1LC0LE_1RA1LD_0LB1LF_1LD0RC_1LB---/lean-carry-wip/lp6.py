import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, Rep, Ctx, STATES, tokens
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
K=int(sys.argv[1])
ZT={'Z0':f"0 (001)^c+{K} 0 0 1 0",'Z1':f"1 0 (010)^c+{K} 0 1 0 0 1 0"}
def explore(s):
    c=Config.parse(s); tr=[]
    try:
        run(M,c,lambda c:False,max_moves=200000,trace=tr,rotate=True)
    except TouchContext as e:
        return str(e),(tr[-1][2] if tr else c)
    except Exception as e:
        return type(e).__name__+str(e)[:50], (tr[-1][2] if tr else c)
def sig_of(state,right):
    out=[]
    for t in right:
        if isinstance(t,Ctx): break
        if isinstance(t,Rep) and t.n.c:
            out.append(f"({''.join(map(str,t.word))})^u+{t.n.k}"); break
        elif isinstance(t,Rep): out.extend(''.join(map(str,t.word))*t.n.k)
        else: out.append(str(t))
    return (state,' '.join(out))
starts={'GT':('C',f'1 1 0 1 1 (011)^u+0'),'OT':('C','1 1 0 1 1 0 1 1 (100)^u+0')}
# Q tick: find its output
r,c=explore("L A> 1 1 1 1 1 1 1 1 (100)^u+4 R"); print('QT',r,c)
starts['QT']=sig_of(STATES[c.state],c.right)
r,c=explore("L A> 1 1 1 1 1 1 1 1 (100)^u+1 R"); print('Q1',r,c)
r,c=explore("L A> 1 1 1 1 1 1 1 1 1 0 0 R"); print('Q1x',r,c)
todo=list(starts.values()); seen={}
while todo:
    sig=todo.pop()
    if sig in seen: continue
    seen[sig]={}
    for zt in ZT:
        r,c=explore(f"L {ZT[zt]} {sig[0]}> {sig[1]} R")
        if r!='L': seen[sig][zt]=('FAIL',r,str(c)); continue
        ns=sig_of(STATES[c.state],c.right)
        seen[sig][zt]=ns; todo.append(ns)
for s,d in seen.items():
    print(s)
    for zt,v in d.items(): print('     ',zt,'->',v)
print(len(seen),'signals')
