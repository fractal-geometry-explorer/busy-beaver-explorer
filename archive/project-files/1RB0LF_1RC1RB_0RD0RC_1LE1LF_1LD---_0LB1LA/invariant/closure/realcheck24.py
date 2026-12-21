import sys,pickle,time,collections,itertools
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/py')
sys.path.insert(1,'/tmp/inv/cl')
import phasemap as P
from fix import DFA
d=pickle.load(open(sys.argv[1],'rb')); S={t:DFA(*v) for t,v in d['S'].items()}
print("iteration",d['it'])
tag=lambda K,Z,c:(('E',K) if K<24 else ('B',K%8),('E',Z) if Z<24 else ('B',Z%8),min(c,2))
rl=lambda w:" ".join(f"{a}^{len(list(g))}" for a,g in itertools.groupby(w))
K,Z,w=2,1,b""; ph=0; c=0; rej=collections.Counter(); first={}; t0=time.time()
NPH=int(sys.argv[2]) if len(sys.argv)>2 else 12
while ph<NPH and time.time()-t0<500:
    t=tag(K,Z,c)
    if ph>=5 and (t not in S or not S[t].accepts_rev(list(w))):
        rej[ph]+=1; first.setdefault(ph,(c,t,rl(w)[-50:]))
    w2,K2,Z2,dt=P.full_sweep(w,K,Z)
    if Z2<Z: ph+=1; c=0
    else: c+=1
    w,K,Z=w2,K2,Z2
print("real configs rejected by phase (from 5):",sorted(rej.items()))
for p,v in sorted(first.items())[:5]: print(p,v)
