import sys, pickle, re; sys.path.insert(0,'.')
from seeds import *
from go2 import key, norm
steps=[int(l.split()[0]) for l in open('/home/user/t25/shapes/sh.txt')]
reps={}; cnt={}
B=2000
for a in range(0,len(steps),B):
    for s,c in zip(steps[a:a+B], seeds_at(steps[a:a+B])):
        k=re.sub(r'n\d+','n',key(c))
        cnt[k]=cnt.get(k,0)+1
        if k not in reps: reps[k]=(s,c)
    print(a,len(reps),flush=True)
pickle.dump((reps,cnt),open('seeds.pkl','wb'))
