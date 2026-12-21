import sys, random, collections, pickle; sys.path.insert(0,'/tmp/w/mac'); from macro import *
from look import tokR
random.seed(int(sys.argv[1])); T0=int(sys.argv[2]); trials=int(sys.argv[3]); steps=int(sys.argv[4]); mode=sys.argv[5]
m=Mac()
for i in range(T0): m.step()
while not (m.mode[0]=='mac' and m.find()[0] in ('wall0','wall1')): m.step()
base=pickle.dumps(m)
toks=tokR(m.R)
# run-length
runs=[]
for t in toks:
    if runs and runs[-1][0]==t: runs[-1][1]+=1
    else: runs.append([t,1])
print('runs',len(runs),'cells',len(m.R))
res=collections.Counter()
MK=pickle.load(open('mk%s.pkl'%mode[2],'rb')) if mode.startswith('mk') else None
JUNK=[[],[0,3],[0],[6],[0,0,2],[0,2,0,3],[2,0],[0,2,0],[0,8],[0,3,5],[5,0],[0,9],[5,6],[0,5],[5],[11],[12],[0,15],[8],[14]]
for tr in range(trials):
    mm=pickle.loads(base)
    R=[]
    for t,c in runs:
        if mode=='count' and c>1: c=max(2,c+random.randint(-c//2,c//2))
        if mode=='one' and c>1 and random.random()<0.2: c=c+random.choice([-1,1])
        if mode=='junk' and c==1 and t[0]=='D' and int(t[1:])<16 and random.random()<0.3:
            for j in random.choice(JUNK): R+=Dw(j)
            continue
        if mode=='shift' and c>1 and random.random()<0.2: t='D%d'%max(0,int(t[1:])+random.choice([-1,1]))
        for _ in range(c): R+= Dw(int(t[1:])) if t[0]=='D' else ([1,0] if t=='T' else [1])
    if mode=='randR':
        R=[]
        for _ in range(random.randint(5,60)): R+=Dw(random.choice([0,0,0,1,2,3,random.randint(0,25)]))
    if mode=='randRT':
        R=[]
        for _ in range(random.randint(5,60)):
            R+=Dw(random.choice([0,0,0,1,2,3,random.randint(0,25)]))
            if random.random()<0.1: R+=[1,0]
    if mode.startswith('mk'):
        K=int(mode[2]); G=MK; ctx=('^',)*(K-1); R=[]; n=0
        while True:
            nxt=list(G[ctx].keys()); t=random.choice(nxt)
            if t=='$' or n>200:
                if t=='$': break
                if '$' in nxt: break
            if t=='$': continue
            R+= Dw(int(t[1:])) if t[0]=='D' else ([1,0] if t=='T' else [1]); n+=1
            ctx=ctx[1:]+(t,)
            if ctx not in G: break
    mm.R=list(reversed(R))
    stuck=None
    for i in range(steps):
        if mm.mode[0]=='mac' and mm.find() is None: stuck=i; break
        mm.step()
        if mm.halt: break
    if stuck==0: res['skip']+=1; continue
    res[('HALT' if mm.halt else 'ok', stuck is not None)]+=1
    if stuck is not None and res[('ok',True)]<6: print('stuck at',stuck, mm.mode, ''.join(str(g(mm.L,j)) for j in range(12)), ' '.join(tokR(mm.R)[:6]))
print(res)
