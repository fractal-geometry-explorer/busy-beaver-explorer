import sys, random, collections; sys.path.insert(0,'/tmp/w/mac'); from macro import *
from look import tokR
random.seed(int(sys.argv[1])); PT=float(sys.argv[4])
def build(toks):
    R=[]
    for t in toks: R+= Dw(t[1]) if t[0]=='D' else [1,0]
    return list(reversed(R))
res=collections.Counter(); ex=[]
for trial in range(int(sys.argv[2])):
    n=random.randint(3,30); toks=[]
    for i in range(n):
        toks.append(('D',random.choice([0,0,0,1,2,3,random.randint(0,25)])))
        if random.random()<PT and i<n-1: toks.append(('T',))
    m=Mac(); m.R=build(toks); m.mode=('mac','L'); m.L=[1] if random.random()<0.5 else []
    stuck=0; out='ok'
    for i in range(int(sys.argv[3])):
        if m.mode[0]=='mac' and m.find() is None: stuck+=1
        m.step()
        if m.halt: out='HALT'; break
        if len(m.L)+len(m.R)>200000: out='big'; break
    res[(out,stuck>0)]+=1
    if out=='HALT' and len(ex)<5: ex.append((i,' '.join('T' if t[0]=='T' else 'D%d'%t[1] for t in toks)))
print(res); print(*ex,sep='\n')
