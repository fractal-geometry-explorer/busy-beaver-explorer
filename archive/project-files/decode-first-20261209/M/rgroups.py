"""Statistics of the right side at LS events: groups of 1s (k ones separated by single 0s) between zero runs.
Each entry: (run before the group mod 4 or 'top'/'0', k (capped) parity, run after mod 4 or 'I')."""
import sys, collections
from macro import Macro, INF
m = Macro(); N = int(sys.argv[1]); C = collections.Counter(); k = 0; LM = collections.Counter()
def cls(z):
    if z >= INF: return 'I'
    if z == 0: return '0'
    return 'g%d' % (z % 4)
while m.t < N:
    m.run_ls(); k += 1
    if k % 97: continue
    R = m.R[::-1]   # top first; R[0] is run right after q+1 (the 1 at q+1 starts the first group)
    # parse groups: ones at q+1, then runs
    prev = 'top'; i = 0; ones = 1
    while i < len(R):
        if R[i] == 1: ones += 1; i += 1; continue
        C[(prev, ones % 2, cls(R[i]))] += 1
        prev = cls(R[i]); ones = 1; i += 1
    for b in m.L: LM[b % 4] += 1
for key, v in sorted(C.items(), key=str): print(key, v)
print('L blocks mod 4', LM)
