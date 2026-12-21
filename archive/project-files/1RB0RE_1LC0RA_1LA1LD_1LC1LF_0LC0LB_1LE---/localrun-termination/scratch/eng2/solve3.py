import sr, pickle, sys, os
from collections import Counter
r=sr.solve(maxnodes=int(sys.argv[1]),root='full')
if r is None: print('FAILED'); sys.exit()
summ,ex=r
tag='_'.join(f'{k}{os.environ.get(k,"")}' for k in ('TRUNC','TRUNCB','KEEPRUNS','MERGELEFT','WIDEN'))
pickle.dump((summ,{k:([str(n) for n in E.nodes],E.edges) for k,E in ex.items()}),open(f'full_{tag}.pkl','wb'))
R=ex['ROOT']
print('root nodes',len(R.nodes),Counter(e[1].split('+')[0] for e in R.edges if e[3] is None))
print('keys',len(summ),'total nodes',sum(len(E.nodes) for E in ex.values()))
for k,E in ex.items():
    st=[e for e in E.edges if e[1]=='stuck']
    if st: print('STUCK in',k,st[0][2][:100])
