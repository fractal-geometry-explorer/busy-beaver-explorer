import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import run, Config, Machine, TouchContext, NeedSplit, Halted, Rep, Ctx, STATES, canon
M=Machine.parse('1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---')
K=int(sys.argv[1]) if len(sys.argv)>1 else 9
Z={'Z0':f"0 (001)^c+{K} 0 0 1 0",'Z1':f"1 0 (010)^c+{K} 0 1 0 0 1 0"}
def explore(s):
    c=Config.parse(s); tr=[]
    try:
        run(M,c,lambda c:False,max_moves=200000,trace=tr,rotate=True)
    except TouchContext as e:
        last=tr[-1][2] if tr else c
        return str(e),last
    except Exception as e:
        return type(e).__name__+str(e)[:50], (tr[-1][2] if tr else c)
start=('C','11011')
todo=[start]; seen={}
while todo:
    sig=todo.pop()
    if sig in seen: continue
    seen[sig]={}
    for zn,z in Z.items():
        s=f"L {z} {sig[0]}> {' '.join(sig[1])} R"
        r,c=explore(s)
        if r!='L':
            seen[sig][zn]=('FAIL',r,str(c)); continue
        right=canon(c.right)
        pre=[]
        for t in right:
            if isinstance(t,int): pre.append(str(t))
            else: break
        ns=(STATES[c.state],''.join(pre))
        seen[sig][zn]=(ns,' '.join(map(str,right)))
        todo.append(ns)
for sig,d in seen.items():
    for zn,v in d.items(): print(sig,zn,'->',v)
print(len(seen),'signals')
