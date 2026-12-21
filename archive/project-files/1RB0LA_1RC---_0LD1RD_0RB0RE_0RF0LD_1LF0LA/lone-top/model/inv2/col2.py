exec(open('/home/user/work/model/roundsim.py').read())
import random, sys, pickle, collections
rng=random.Random(int(sys.argv[1])); NT=int(sys.argv[2])
N={(3,2):'m',(2,2):'0',(3,3):'1',(2,3):'2',(3,4):'3'}
f=lambda x:N.get(x,'<%d%d>'%x)
det=0; tops=collections.Counter(); maxpos=collections.Counter(); allw=set()
for t in range(NT):
    ws=[(3,3),(3,3)]; d0=(3,3)
    toks=[('Z',6),('M',),('Z',6),('T',)]
    for p in range(rng.randint(1,6)):
        for j in range(rng.randint(1,6)): toks+=[('Z',rng.choice([rng.randint(7,20),rng.randint(7,3000)])),('M',)]
        toks+=[('Z',6),('T',)]
    toks+=[('Z',rng.randint(7,200)),('M',),('Z',60)]
    log=[]
    try: climb(ws,d0,toks,maxev=10**6,log=log)
    except (Flag,AssertionError) as e: print('flag',t,str(e)[:100])
    for x in log:
        if x[0]=='detach': det+=1
        w=x[1]; tops[''.join(f(y) for y in w[:4])]+=1
        for i,y in enumerate(w):
            if f(y) not in 'm012': maxpos[len(w)-i]+=1
        allw.add((x[1],x[2]))
print('detach',det); print(tops.most_common(10)); print(sorted(maxpos.items()))
pickle.dump(allw,open('allw_%s.pkl'%sys.argv[1],'wb')); print(len(allw))
