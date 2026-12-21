import sys, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py')
from roundmap import nxt
from sweepcat import checkpoints, tail, cut
def cls(x): return str(x) if x<8 else ('E' if x%2==0 else 'O')
N=int(sys.argv[1]); bl=[0,0,2]; C=collections.Counter(); ex={}
for r in range(N):
    bl=nxt(bl)
    if r<30: continue
    c=[cut(x) for x in bl]
    cps=checkpoints(c)
    seq=[]
    for i,cp in enumerate(cps):
        if cp[0]=='HALT': seq.append('HALT'); break
        seq.append(cp[1]+':'+tail(cp[2],22))
    key=(' '.join(cls(x) for x in bl), ' | '.join(seq))
    C[key]+=1
for k,v in sorted(C.items(), key=lambda kv:-kv[1]): print(v, k[0], ' ==> ', k[1])
