import sys, pickle, re, collections; sys.path.insert(0,'.')
from seeds import *
from go2 import key
reps,cnt=pickle.load(open('seeds.pkl','rb'))
order=sorted(reps,key=lambda k:-cnt[k]); idx={k:i for i,k in enumerate(order)}
steps=[int(l.split()[0]) for l in open('/home/user/t25/shapes/sh.txt')]
seq=[]
B=2000
for a in range(0,len(steps),B):
    for c in seeds_at(steps[a:a+B]):
        seq.append(idx[re.sub(r'n\d+','n',key(c))])
E=collections.Counter(zip(seq,seq[1:]))
pickle.dump((seq,E),open('emp.pkl','wb'))
succ=collections.defaultdict(dict)
for (a,b),v in E.items(): succ[a][b]=v
for a in range(6): print(a, sorted(succ[a].items(), key=lambda x:-x[1])[:12])
print('edges',len(E))
