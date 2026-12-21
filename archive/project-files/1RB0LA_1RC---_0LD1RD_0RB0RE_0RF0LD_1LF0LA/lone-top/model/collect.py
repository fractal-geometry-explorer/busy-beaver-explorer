exec(open('/home/user/work/model/roundsim.py').read())
import random, sys, pickle
rng=random.Random(int(sys.argv[1])); NT=int(sys.argv[2])
STD={(3,2),(2,2),(3,3),(2,3),(3,4)}
words=set(); flags=0
for t in range(NT):
    ws=[(3,3),(3,3)]; d0=(3,3)   # restart counter 1 1 1 (top first)
    toks=[('Z',6),('M',),('Z',6),('T',)]
    for p in range(rng.randint(1,4)):
        for j in range(rng.randint(1,4)): toks+=[('Z',rng.choice([rng.randint(7,20),rng.randint(7,300)])),('M',)]
        toks+=[('Z',6),('T',)]
    toks+=[('Z',rng.randint(7,200)),('M',),('Z',60)]
    log=[]
    try: climb(ws,d0,toks,maxev=10**5,log=log)
    except (Flag,AssertionError) as e: flags+=1; print('flag',t,str(e)[:100]); 
    for x in log:
        if x[0] in ('abs','odd','tail','preabs'): words.add((x[1],x[2]))
print('flags',flags,'words',len(words))
pickle.dump(words,open('words_%s.pkl'%sys.argv[1],'wb'))
ns=[w for w in words if any(d not in STD for d in w[0]) or w[1] not in STD]
print('nonstandard words',len(ns))
for w in ns[:15]: print([STDN.get(d,d) for d in w[0]],STDN.get(w[1],w[1]))
