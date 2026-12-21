import json,glob,sys
sys.path.insert(0,'/mnt/project-files/base5-digits')
from b5 import *
from collections import Counter
H=Counter(); hits=[]; n=0; ev=0
for fn in sorted(glob.glob('/mnt/project-files/base5-digits/survey/canc/*.json')):
    r=json.load(open(fn)); n+=1; ev+=r['events']
    for k,v in r['hist'].items(): H[int(k)]+=v
    for h in r['hits']: hits.append((r['machine'],h))
print('machines',n,'events',ev,'new drifts',sum(H.values())); print(sorted(H.items()))
def sh(s): return s if len(s)<70 else s[:30]+'..'+str(len(s))+'..'+s[-26:]
seen=Counter()
for m,h in sorted(hits,key=lambda x:-x[1]['c']):
    key=(h['event'],h['j'],h['d']); seen[key]+=1
    if seen[key]>1: continue
    T=[int(x) for x in h['cur']]
    print(m,'ev',h['event'],'j',h['j'],'k',h['k'],'cancelled',h['c'],'d',sh(b5(int(h['d']))))
    for t in T[2:6]: print('      ',sh(b5(t)))
print({k:v for k,v in seen.items() if v>1})
