import sys, collections
from macro import Macro, INF
def ab(z):
    return 'I' if z >= INF else (z if z < 12 else 'B%d' % (z % 4))
m = Macro(); N = int(sys.argv[1]); g2 = collections.Counter(); l2 = collections.Counter(); ph = collections.Counter()
k = 0
while m.t < N:
    m.run_ls(); k += 1
    if k % 50 == 0:
        R = m.R[::-1]  # top first
        for i in range(len(R) - 1): g2[(ab(R[i]), ab(R[i + 1]))] += 1
        L = m.L[::-1]
        for i in range(len(L) - 1): l2[(ab(L[i]), ab(L[i + 1]))] += 1
        ph[(m.n if m.n < 12 else 'big', ab(R[0]))] += 1
print('R 2-grams (top first):'); print(sorted(g2, key=str))
print('L values:', sorted(set(x for p in l2 for x in p), key=str))
print('LS (n, Rtop):', sorted(ph, key=str))
