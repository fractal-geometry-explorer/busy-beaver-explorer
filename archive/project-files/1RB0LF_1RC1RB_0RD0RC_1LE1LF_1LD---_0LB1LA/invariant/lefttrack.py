import sys,json,itertools
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/py')
import phasemap as P
N0=int(sys.argv[1]); which=int(sys.argv[2]); newlen=int(sys.argv[3]); upto=int(sys.argv[4])
d=[json.loads(l) for l in open('/tmp/inv/ph.log') if json.loads(l).get('n')==N0][0]
w=bytes.fromhex(d['w'])
runs=[(k,len(list(g))) for k,g in itertools.groupby(w)]
zi=[i for i,(k,L) in enumerate(runs) if k==0]
rs=list(runs)
if which>=0: rs[zi[which]]=(0,newlen)
w2=b"".join(bytes([k])*L for k,L in rs)
rl=lambda w:" ".join(f"{k}^{len(list(g))}" for k,g in itertools.groupby(w))
print(N0," ".join(rl(w2).split()[:24]))
for n,t,K2,Z,ww,c in P.phases((N0,d['t'],d['K'],d['Z'],w2)):
    print(n,c," ".join(rl(ww).split()[:24]))
    if n>=upto: break
