import sys, random; sys.path.insert(0,'.')
from vx import VX,M1,Halt
P='0110110011000110110011001100110011000110110011000110011011001100011011000110011011000110110001101100110011000110110011000110110001100110011011001100110011000110'
T={'a':'0110','b':'0010','D':'1100','z':'0000'}
TOK={'0110','0010','1100','0000'}
def pure(t):
    s=''.join(map(str,t)).rstrip('0'); s+='0'*((-len(s))%4)
    return all(s[i:i+4] in TOK for i in range(0,len(s),4))
def flush(Y,cap=253954):
    y=VX(M1); y.t=[int(c) for c in P+''.join(T[c] for c in Y)]; y.V(0,2047); y.t=y.t[1:]
    v=0; step=1
    while v<cap:
        y.V(0,1); v+=1
        if pure(y.t): return v
    return None
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3])
gens=[lambda: ''.join(random.choice('abD') for _ in range(L)),
      lambda: ''.join(random.choice('bbbD') for _ in range(L)),
      lambda: ''.join(random.choice('aaaD') for _ in range(L)),
      lambda: ''.join(random.choice(['b','D','ab','Db','bD']) for _ in range(L//2)),
      lambda: ''.join(random.choice(['aD','bD','Da','Db','DD','ab','ba']) for _ in range(L//2))]
best=[]
for g in range(len(gens)):
    mx=0; arg=None
    for _ in range(N):
        Y=gens[g](); f=flush(Y, 20000)
        k=f if f is not None else 10**9
        if k>mx: mx,arg=k,Y
    print('gen',g,'max flush visits',mx if mx<10**9 else '>20000',arg[:60]); sys.stdout.flush()
