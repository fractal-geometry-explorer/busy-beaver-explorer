import sys; sys.path.insert(0,'.')
from engine import *
E=Explorer()
start=Config.parse('Lw (01)^4 B> 1 1 Y')
import engine
E.explore(start)
for i in list(range(0,60))+list(range(2900,2910)): print(i,str(E.nodes[i])[:200])
