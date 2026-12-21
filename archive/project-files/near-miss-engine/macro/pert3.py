import sys, random, collections; sys.path.insert(0,'/tmp/w/mac'); from macro import *
from look import tokR
random.seed(int(sys.argv[1]))
def build(toks):
    R=[]
    for t in toks: R+= Dw(t[1]) if t[0]=='D' else [1,0]
    return list(reversed(R))
res=collections.Counter(); ex=[]
for trial in range(int(sys.argv[2])):
    n=random.randint(3,30); toks=[('D',random.choice([0,0,0,1,2,3,random.randint(0,25)])) for i in range(n)]
    Lout=[]
    for i in range(random.randint(0,60)): Lout+= random.choice([[1],[1,0]])
    m=Mac(); m.R=build(toks); m.L=list(reversed(Lout)); m.mode=('mac',sys.argv[4])
    out='ok'
    for i in range(int(sys.argv[3])):
        m.step()
        if m.halt: out='HALT'; break
    res[out]+=1
    if out=='HALT' and len(ex)<5: ex.append((i,''.join(map(str,Lout)),' '.join('D%d'%t[1] for t in toks)))
print(res); print(*ex,sep='\n')
