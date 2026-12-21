import sr, sys
from collections import Counter
summ=[(0,[1,0,sr.Rep((1,),sr.Lin('a'))]),(0,[1]),(2,[1,0,sr.Rep((1,),sr.Lin('a'))]),(3,[sr.Rep((1,),sr.Lin('a')),1,1]),(3,[1,1])]
sr.ROOTWALL=True
E=sr.Explorer(summ,maxnodes=int(sys.argv[1]),maxmoves=3000)
E.is_start=lambda cfg: False
ok=E.explore([sr.Config.parse('L 0 1 0 1 0 1 0 1 B> 1 1 R')])
print(ok,len(E.nodes),Counter(e[1] for e in E.edges if e[3] is None))
for k,v in sorted(E.exits.items()): print('EXIT',v,k)
for e in E.edges:
    if e[1]=='stuck': print('STUCK',e[2][:200])
if len(sys.argv)>2:
    for i,n in enumerate(E.nodes): print(i,n)
