import os; HERE = os.path.dirname(os.path.abspath(__file__))
"""Realistic carry sequences after the collision: c_k = floor(alpha * 2^k) (1, then 2 or 3, then doubling),
arrival of the pair or not each epoch, N visits per epoch (varied so the phase at the next carries varies)."""
import subprocess, sys, random
from collections import Counter
P=subprocess.Popen(['./epo'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
def epoch(X,c,arr,N):
    P.stdin.write('%s %d %d %d -1\n'%(X or '-',c,arr,N)); P.stdin.flush()
    r=P.stdout.readline().split()
    if r[0]!='X': return None,' '.join(r)
    return ('' if r[2]=='-' else r[2]), int(r[1])
random.seed(int(sys.argv[1])); TR=int(sys.argv[2]); EP=int(sys.argv[3])
CYC3=['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101']
out=Counter(); halts=[]; zt=Counter()
for t in range(TR):
    X=random.choice(CYC3); alpha=1+random.random(); hist=[]; Z=0
    for k in range(EP):
        c=int(alpha*2**k); arr=random.random()<0.5; N=2000+random.randint(0,500)
        Y,z=epoch(X,c,arr,N)
        hist.append((c,arr))
        if Y is None: halts.append((t,k,z,hist)); out['BAD '+z]+=1; print('BAD',t,k,z,hist,flush=True); break
        X=Y; Z+=z
    else:
        out['ok']+=1; zt[Z]+=1
    print(t, dict(out), flush=True)
print(out); print('zero words gained over the run',sorted(zt.items())[:20])
for h in halts[:10]: print(h)
