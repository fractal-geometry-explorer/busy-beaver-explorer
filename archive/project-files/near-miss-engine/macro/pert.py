import sys, random; sys.path.insert(0,'/tmp/w/mac'); from macro import *
from look import tokR
random.seed(int(sys.argv[1])); PT=float(sys.argv[4])
def build(toks):
    R=[]
    for t in toks:
        R+= Dw(t[1]) if t[0]=='D' else [1,0]
    return list(reversed(R))
def go(m,steps):
    for i in range(steps):
        if m.mode[0]=='mac' and m.find() is None: return ('STUCK',i,m.mode,''.join(str(g(m.L,j)) for j in range(14)),' '.join(tokR(m.R)[:8]))
        m.step()
        if m.halt: return ('HALT',i)
    return ('ok',)
# random R with isolated T's (prob p) , L empty, mode L (wall)
res={}
for trial in range(int(sys.argv[2])):
    n=random.randint(3,30); toks=[]
    for i in range(n):
        toks.append(('D',random.choice([0,0,0,1,2,3,random.randint(0,25)])))
        if random.random()<PT and i<n-1: toks.append(('T',))
    m=Mac(); m.R=build(toks); m.mode=('mac','L'); m.L=[1] if random.random()<0.5 else []
    r=go(m,int(sys.argv[3]))
    key=r[0]; res[key]=res.get(key,0)+1
    if key!='ok' and res[key]<=8: print(r, ' start:',' '.join('T' if t[0]=='T' else 'D%d'%t[1] for t in toks))
print(res)
