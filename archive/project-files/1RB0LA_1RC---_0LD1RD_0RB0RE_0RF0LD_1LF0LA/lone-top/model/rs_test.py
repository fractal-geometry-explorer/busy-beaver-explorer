exec(open('/home/user/work/model/roundsim.py').read())
import random
rng=random.Random(1)
from collections import Counter
C=Counter()
for t in range(40):
    k=rng.randint(2,6); ws=[rng.choice([(3,2),(2,2),(3,3),(2,3)]) for _ in range(k)]; d0=rng.choice([(2,2),(3,3),(2,3)])
    toks=[]
    for p in range(rng.randint(1,3)):
        for j in range(rng.randint(1,3)): toks+=[('Z',rng.randint(7,30)),('M',)]
        toks+=[('Z',6),('T',)]
    toks+=[('Z',rng.randint(7,30)),('M',),('Z',40)]
    log=[]
    try:
        climb(ws,d0,toks,maxev=400,log=log); C['ok']+=1
    except Flag as e: C['flag']+=1; print('flag',str(e.args[0])[:100])
    except AssertionError as e: C['assert']+=1; print('assert',e)
print(C)
