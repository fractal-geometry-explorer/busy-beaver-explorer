# The smallest front block of each generation (README, "Towards the two bounds").  usage: genmin.py log.txt   (log from qsim2 mode 4)
import sys, collections
import numpy as np
D = np.loadtxt(sys.argv[1], dtype=np.int64, usecols=(0, 1, 2))
v, T, Lc = D[:, 0], (D[:, 1] + 1) // 2, D[:, 2]
g = np.array([T[i] - T[max(0, i - int(Lc[i])):i].min() for i in range(2000, min(len(v), 200000))])
print('T of a front block minus the smallest T of the Lc fronts before it (visits 2,004 to %d): min %d;' % (v[min(len(v), 200000) - 1], g.min()), sorted(collections.Counter(g.tolist()).items())[:5])
i = 20; ms = []
while i + int(Lc[i]) < len(v):
    w = max(int(Lc[i]), 1); ms.append(T[i:i + w].min()); i += w
ms = np.array(ms); d = np.diff(ms)
print('%d generations (consecutive stretches of Lc visits); smallest T per generation changes by: min %d max %d mean %.3f' % (len(ms), d.min(), d.max(), d.mean()))
print('  lowest changes:', sorted(collections.Counter(d.tolist()).items())[:5])
for k in (2, 3, 5): print('  over %d generations: min change %d' % (k, (ms[k:] - ms[:-k]).min()))
