import sr, sys
from collections import Counter
summ=[]
for it in range(int(sys.argv[1])):
    E=sr.Explorer(summ, maxnodes=int(sys.argv[2]), maxmoves=3000)
    ok=E.explore(sr.starts())
    new=sr.exits_to_summ(E.exstruct)
    print('iter',it,ok,len(E.nodes),'nodes; exits',len(new), Counter(e[1] for e in E.edges if e[3] is None))
    st=[e for e in E.edges if e[1]=='stuck']
    for e in st[:5]: print('  STUCK',e[2][:200])
    keys=lambda L: sorted(str(x) for x in L)
    if keys(new)==keys(summ): print('FIXPOINT'); break
    summ=new
for s,p in summ: print(sr.S[s],p)
