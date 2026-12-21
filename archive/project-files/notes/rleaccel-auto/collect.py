import json,pickle,glob,os,sys
cur=json.load(open('/tmp/claude-0/sc/current.json'))
res={}
for i in range(4):
    gens=sorted(glob.glob(f'/mnt/project-files/jobs/auto-sweep-608-s{i}/gen/*/state.pkl'),key=lambda p:int(p.split('/')[-2].split('-')[0]))
    if gens: res.update(pickle.load(open(gens[-1],'rb'))['done'])
print(len(res),'done')
import collections
print(collections.Counter(r.get('result') for r in res.values()))
better=[]
for m,r in res.items():
    c=cur.get(m,{}); b=c.get('best')
    if r.get('log10') is None: continue
    if b is None or r['log10']>b: better.append((m,r['log10'],b,r['schedule']))
better.sort(key=lambda x:-(x[1]-(x[2] or 0)))
print(len(better),'beat current best claim')
for x in better: print(x[0],'%.1f'%x[1],x[2] if x[2] is None else '%.1f'%x[2],x[3])
json.dump(res,open('/tmp/claude-0/sc/res.json','w'))
