import sys, random, subprocess
P='/home/user/busy-beaver-explorer/holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py'
sys.path.insert(0,P)
src=open(P+'/round_check.py').read().split('real = int')[0]
strict={}; exec(src,strict)
relaxed={}; exec(src.replace("req(2 * a + 9 <= I <= 4**(a + 2), 'overflow I')","req(0 <= I <= 4**(a + 2), 'overflow I')"),relaxed)
def real(W,K,budget=60000000):
    inp='%d\n'%len(W)+''.join('%d %d\n'%(a,b) for a,b in W)
    out=subprocess.run(['./rs',str(K),str(budget)],input=inp,capture_output=True,text=True).stdout
    if out.startswith('step'):
        toks=out.split('W:')[1].split()
        return 'W',[[int(t.split(':')[0]),int(t.split(':')[1])] for t in toks]
    return out.split()[0],None
def model(M,W,K):
    try:
        for r in range(K): W,_=M['predict'](W)
        return 'W',W
    except Exception as e: return 'FAIL '+str(e),None
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
stats={}
for t in range(int(sys.argv[2]) if len(sys.argv)>2 else 60):
    I=random.randint(0,20); g1=10418+2*I+random.choice([0,0,2*random.randint(1,300)])
    W=strict['norm']([[0,g1],[1,6],[0,random.choice([random.randint(7,60),random.randint(7,3000),random.randint(7,40000)])],[1,6],[0,random.randint(7,3000)],[1,6]])
    for K in (1,2):
        s=model(strict,W,K)[0]; rk,rw=model(relaxed,W,K); ek,ew=real(W,K)
        if ek=='W' and len(ew)>0 and ew[-1][0]==0: ew=ew[:-1]
        key=(K, s if s=='W' else 'strictFAIL', rk if rk=='W' else 'relaxFAIL', ek, (rw==ew) if (rk=='W' and ek=='W') else None)
        stats[key]=stats.get(key,0)+1
        if ek=='HALT': print('HALT case',W[:6],'K',K,'relaxed:',rk)
for k,v in sorted(stats.items(),key=str): print(k,v)
