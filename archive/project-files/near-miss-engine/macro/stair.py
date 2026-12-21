import sys, random, collections; sys.path.insert(0,'/tmp/w/mac'); from macro import *
from look import tokR
random.seed(int(sys.argv[1])); trials=int(sys.argv[2]); steps=int(sys.argv[3]); mode=sys.argv[4]
JUNK=[[],[0,3],[0],[6],[0,0,2],[0,2,0,3],[2,0],[0,2,0],[0,8],[0,3,5],[5,0],[0,9],[5,6],[0,5],[5],[11],[12],[0,15],[8],[14]]
def build(toks):
    R=[]
    for t in toks: R+= Dw(t)
    return list(reversed(R))
res=collections.Counter(); ex=[]
# lap-event left: outward order of tape-order [0]^2 [1] [1101] [1] [0] [1] PL1 [10]^2 [11]^k  (pk prints L outward? assume runs listed outward)
for tr in range(trials):
    nlev=random.randint(2,int(sys.argv[5])); top=3*nlev+random.randint(0,2); toks=[]
    n=top
    for j in range(nlev):
        c=random.randint(1,6) if mode=='rand' else 0
        toks+= [n]*max(1,c) + [n-1 if random.random()<0.85 else n-2] + random.choice(JUNK)
        n-=3
        if n<3: break
    m=Mac(); m.R=build(toks); m.mode=('mac','L'); m.L=[1] if random.random()<0.5 else []
    stuck=None
    for i in range(steps):
        if m.mode[0]=='mac' and m.find() is None and stuck is None: stuck=i
        m.step()
        if m.halt: break
    k=('HALT' if m.halt else 'ok', stuck is not None); res[k]+=1
    if stuck is not None and len(ex)<6: ex.append((stuck,toks))
print(res); print(*ex,sep='\n')
