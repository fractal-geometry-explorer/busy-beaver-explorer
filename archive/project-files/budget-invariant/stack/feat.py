import random, sys, pickle
from gen import events
random.seed(int(sys.argv[2]))
vals=[0,1,2,3,4,5,6,7,9,12,20]
R=[]
for _ in range(int(sys.argv[1])):
    s=[(random.choice([0,1,2,2,2,3,4,5,6,8]), random.choice(vals)) for _ in range(random.randint(1,6))]
    for e in events(s,[],maxst=3*10**5,maxev=400):
        if e[1] in('HALT','EDGE'): break
        if e[2]: R.append((tuple(e[1][:3]),tuple(e[2])))
pickle.dump(R,open(sys.argv[3],'wb'))
print(len(R))
