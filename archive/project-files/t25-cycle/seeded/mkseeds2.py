import sys, pickle, re; sys.path.insert(0,'.')
from seeds import *
from go2 import key
def k0(c): return re.sub(r'>=\d+','',re.sub(r'n\d+','n',key(c)))
steps=[int(l.split()[0]) for l in open('/home/user/t25/shapes/sh.txt')]
reps={}; cnt={}; los={}
B=2000
for a in range(0,len(steps),B):
    for s,c in zip(steps[a:a+B], seeds_at(steps[a:a+B])):
        k=k0(c); cnt[k]=cnt.get(k,0)+1
        lo=[t.lo for t in list(c.left)+list(c.right) if isinstance(t,Region)]
        if k not in reps: reps[k]=(s,c); los[k]=lo
        else: los[k]=[min(x,y) for x,y in zip(los[k],lo)]
    print(a,len(reps),flush=True)
# apply min lo to representative
out={}
for k,(s,c) in reps.items():
    it=iter(los[k])
    def fix(seq): return [Region(name='R',tmpl=t.tmpl,lo=next(it)) if isinstance(t,Region) else t for t in seq]
    L=fix(c.left); R=fix(c.right)
    out[k]=(s,Config(L,c.state,R))
pickle.dump((out,cnt),open('seeds2.pkl','wb'))
import collections
print(collections.Counter(x for v in los.values() for x in v).most_common(12))
