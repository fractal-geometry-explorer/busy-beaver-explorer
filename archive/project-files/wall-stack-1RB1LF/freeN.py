import sys,subprocess
NMAX=int(sys.argv[1]); WMAX=int(sys.argv[2]); LIMIT=sys.argv[3]; ROUNDS=int(sys.argv[4])
walls={'1'}; done=set(); halts=[]; limits=[]
for rnd in range(ROUNDS):
    todo=[(w,N) for w in sorted(walls) for N in range(NMAX+1) if (w,N) not in done]
    if not todo: print('closed'); break
    inp=''.join(f'{w} {N}\n' for w,N in todo)
    P=4; chunks=[''.join(inp.splitlines(True)[i::P]) for i in range(P)]
    procs=[subprocess.Popen(['./ret',LIMIT],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True) for _ in range(P)]
    import threading
    outs=[None]*P
    def run(i): outs[i]=procs[i].communicate(chunks[i])[0]
    th=[threading.Thread(target=run,args=(i,)) for i in range(P)]
    [t.start() for t in th]; [t.join() for t in th]
    new=0
    for o in outs:
        for line in o.splitlines():
            f=line.split()
            done.add((f[0],int(f[1])))
            if f[3]=='HALT': halts.append((f[0],int(f[1]),int(f[4])))
            elif f[3] in('LIMIT','OOB'): limits.append((f[0],int(f[1])))
            elif len(f[3])<=WMAX and f[3] not in walls: walls.add(f[3]); new+=1
    print('round',rnd,'runs',len(todo),'walls',len(walls),'new',new,'halts',len(halts),'limit',len(limits),flush=True)
    if halts: break
import re
def pretty(s):
    s=re.sub(r'(110){1,}', lambda m: f" b{len(m.group(0))//3} ", s)
    return re.sub(r'1{4,}', lambda m: f" 1^{len(m.group(0))} ", s)
for h in halts[:20]: print('HALT',pretty(h[0]),'N=',h[1],'after',h[2])
import pickle; pickle.dump((walls,halts,limits),open('freeN.pkl','wb'))
