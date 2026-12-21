import sr, pickle, sys
from collections import Counter
r=sr.solve(maxnodes=int(sys.argv[1]))
summ,ex=r
pickle.dump((summ,{k:([str(n) for n in E.nodes],E.edges) for k,E in ex.items()}),open('solve.pkl','wb'))
for k,v in summ.items(): print(k,'->',[ (sr.S[s],p) for s,p in v][:6])
