import sr, sys, pickle
from collections import Counter
summ=pickle.load(open('srgraph.pkl','rb'))[0]
sr.ROOTWALL=True
E=sr.Explorer(summ,maxnodes=int(sys.argv[1]),maxmoves=3000)
E.is_start=lambda cfg: False
ok=E.explore([sr.Config.parse('L 0 1 0 1 0 1 0 1 B> 1 1 R')])
print(ok,len(E.nodes),Counter(e[1].split('+')[0] for e in E.edges if e[3] is None))
ex=Counter(k[0] for k in E.exits); print(ex)
for k,v in sorted(E.exits.items()):
    if k[0]!='C': print('BAD EXIT',v,k)
for e in E.edges:
    if e[1]=='stuck': print('STUCK',e[2][:200])
pickle.dump(([str(n) for n in E.nodes],E.edges),open('rootgraph.pkl','wb'))
