import sys, pickle, os
sys.path.insert(0, '/mnt/project-files/rule102-endlayer/absint')
sys.setrecursionlimit(10000)
from absgraph import *
F, R = int(sys.argv[1]), int(sys.argv[2])
g, A, reach = explore(F, R)
print('halts', len(A.halts))
for h in A.halts[:5]: print(h)
pickle.dump((dict(g.edges), dict(A.G), reach, A.halts), open(f'g_F{F}_R{R}.pkl', 'wb'))
