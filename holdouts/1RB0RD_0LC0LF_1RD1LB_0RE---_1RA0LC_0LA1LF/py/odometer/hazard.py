"""How often do runs like the real one halt?  Random start lists of the first kind (odd first block, inner blocks multiples of 6),
followed with the exact macro.

    python3 py/odometer/hazard.py 300 400 12      400 starts, 300 visits of the left end each, at most 12 s each
    python3 py/odometer/hazard.py 300 400 12 /tmp/lists      ... and check the halts before step 2e8 with c/lists.cpp"""
import os,random,subprocess,sys,time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from run import run,fold
from multiprocessing import Pool
VM=int(sys.argv[1]);N=int(sys.argv[2]);TM=float(sys.argv[3])
class Stop(Exception): pass
def one(seed):
    rg=random.Random(seed);k=rg.randint(0,3);t=['10',2*rg.randint(1,12)+1]
    for i in range(k): t+=['1010'*rg.choice([1,1,2,3]),6*rg.randint(1,12)]
    t+=['1010',6*rg.randint(1,16)-rg.randint(0,1),'110']
    d=str(t);s,toks,step=3,fold(t),0;V=[0];sw=[0,None,0];t0=time.time()
    def log(steps,s,t,trips):
        V[0]+=1;b=t[1::2]
        n=sum(1 for x in b[1:-1] if x%2);z=sum(1 for x in b[1:-1] if x%6);sw[2]=max(sw[2],z)
        if sw[1] is not None and n!=sw[1]: sw[0]+=1
        sw[1]=n
        if V[0]>=VM: raise Stop
    try:
        while time.time()-t0<TM:
            r=run(s,toks,step,10**10**6,maxtime=TM-(time.time()-t0),log=log)
            if r[0]=='HALT': return ('HALT',V[0],len(str(r[1])),d,sw)
            s,toks,step=r[:3]
        return ('time',V[0],len(str(step)),d,sw)
    except Stop: return ('ok',V[0],0,d,sw)
    except Exception as e: return ('err '+repr(e)[:50],V[0],0,d,sw)
if __name__=='__main__':
    with Pool(4) as p: R=p.map(one,range(N),chunksize=4)
    from collections import Counter
    print(Counter(r[0] for r in R));H=sorted(r[1:3] for r in R if r[0]=='HALT');print(len(H),H[:60])
    if len(sys.argv) > 4:
        ok = n = 0
        for r in R:
            if r[0] == 'HALT' and r[2] <= 9:
                s = ''.join(x if isinstance(x, str) else '100' * x for x in eval(r[3])); n += 1
                o = subprocess.run([sys.argv[4], '1e18', '2e8', s], capture_output=True, text=True).stdout.split()
                ok += o[:1] == ['HALT'] and int(o[1]) >= 10 ** (r[2] - 1)
        print(n, 'halts tried cell by cell,', ok, 'halt')
