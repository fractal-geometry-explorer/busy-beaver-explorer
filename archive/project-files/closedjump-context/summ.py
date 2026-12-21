import pickle, glob, json, sys
from collections import Counter
R={}
for j in range(4):
    gens=sorted(glob.glob('/mnt/project-files/jobs/closedjump-context-sweep-%d/gen/*/state.pkl'%j))
    if gens: R.update(pickle.load(open(gens[-1],'rb'))['done'])
print(len(R),'machines')
cert=[m for m,r in R.items() if isinstance(r['cert'],dict) and 'W' in r['cert']]
halt=[m for m,r in R.items() if isinstance(r['cert'],dict) and 'halt' in r['cert']]
to=[m for m,r in R.items() if r['cert']=='timeout']
print('certs',len(cert),'halts',len(halt),'timeouts',len(to))
agg=Counter(); first=Counter()
for m,r in R.items():
    for k,v in r['r'].items():
        kk=k.replace('side -1: ','side: ').replace('side 1: ','side: ')
        agg[kk]+=v
    if r['r']: first[max(r['r'],key=r['r'].get).replace('side -1: ','side: ').replace('side 1: ','side: ')]+=1
print('attempt failures:',agg.most_common(12))
print('machines by commonest failure:',first.most_common(10))
json.dump({m:{'sec':r['sec'],'cert':r['cert'] if not isinstance(r['cert'],dict) else 'CERT','fails':r['r']} for m,r in R.items()},open('/mnt/project-files/closedjump-context/sweep_608_K6.json','w'),indent=0)
