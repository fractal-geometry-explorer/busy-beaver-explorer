import sys; sys.path.insert(0,'.')
from engine import *
E=Explorer()
start=Config.parse('Lw (01)^4 B> 1 1 Y')
E.explore(start)
print(len(E.nodes),'nodes',len(E.edges),'edges')
from collections import Counter
print(Counter(e[1] for e in E.edges))
for e in E.edges:
    if e[1] in ('exit','stuck') and e[2]!='C': print('LEAF',e, E.nodes[e[0]])
