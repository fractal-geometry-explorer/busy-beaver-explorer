import sr, pickle, sys
from collections import Counter
summ,ex=sr.solve(maxnodes=int(sys.argv[1]),root=True)
pickle.dump((summ,{k:([str(n) for n in E.nodes],E.edges) for k,E in ex.items()}),open('solve%s.pkl' % (__import__('os').environ.get('TRUNC','')+__import__('os').environ.get('TRUNCB','')),'wb'))
R=ex['ROOT']
print('root nodes',len(R.nodes),Counter(e[1].split('+')[0] for e in R.edges if e[3] is None))
for k,v in sorted(R.exits.items()):
    if k[0]!='C': print('BAD',v,k)
print('keys',len(summ))
