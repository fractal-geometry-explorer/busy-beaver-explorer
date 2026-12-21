import sr, pickle, sys, os
from collections import Counter
summ,ex=pickle.load(open(sys.argv[1],'rb'))
ok,E=sr.explore_rootfull(summ, int(sys.argv[2]))
print(ok,len(E.nodes),Counter(e[1].split('+')[0] for e in E.edges if e[3] is None))
miss=[c for c in E.calls if c not in summ]; print('unknown child keys',len(miss), miss[:5])
for e in E.edges:
    if e[1] in ('stuck',) or e[1].startswith('exit'): print('LEAF',e[1],str(e[2])[:150])
pickle.dump(([str(n) for n in E.nodes],E.edges),open('rootfull.pkl','wb'))
