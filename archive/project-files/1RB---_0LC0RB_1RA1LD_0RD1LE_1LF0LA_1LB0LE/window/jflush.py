import sys; sys.path.insert(0,'.')
from vx import VX,M1
from epochmap import counter
TOK={'0110','0010','1100','0000'}
def pure(t):
    s=''.join(map(str,t)).rstrip('0'); s+='0'*((-len(s))%4)
    return all(s[i:i+4] in TOK for i in range(0,len(s),4))
x=VX(M1); x.start()
while x.round_no<4*7: x.round()
for e in range(7,30):
    X=counter(x)
    y=VX(M1); y.t=[int(c) for c in X]
    # also check purity during the 2047 stage
    imp=[k for k in range(2047) if (y.V(0,1) or not pure(y.t))]
    y.t=y.t[1:]; m=0; hist=[]
    while not pure(y.t): y.V(0,1); m+=1; hist.append(''.join(map(str,y.t[:8])))
    # stays pure afterwards? check per power steps
    ok=True; rest=253954-m
    while rest>0:
        k=min(rest,997); y.V(0,k); rest-=k; ok&=pure(y.t)
    print(e,'impure during 2047:',len(imp),'flush after',m,'visits; pure through rest:',ok, 'head cells', X[:12])
    for _ in range(4): x.round()
