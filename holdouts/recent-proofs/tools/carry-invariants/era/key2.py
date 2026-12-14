import os, sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py'))
import json,collections,sys
sys.path.insert(0,'.')
from feat import parse_show
from snapC import snap
rows=json.load(open('ret.json'))
data=[]
for a,b,n,nw,chain,s,e,h in rows:
    ws=parse_show(chain)[2]; w=[[(v>>j)&1 for j in range(k)] for v,k in ws]
    r=snap(n,nw,w,2,left=3*nw+4,right=48)
    data.append((r,h))
json.dump(data,open('snap2.json','w'))
print('no second return:',collections.Counter(h for r,h in data if r is None))
for K in (0,2,4,8,12,16,24,32,48):
    C=collections.defaultdict(lambda:[0,0])
    for r,h in data:
        if r is None: continue
        st,t=r; l,rr=t.split('|')
        C[(st,l,rr[:K])][h]+=1
    print(K,'conflict samples',sum(min(v) for v in C.values()),'keys',len(C))
