"""Independent check of found_*.txt (lines: accepting, 8 transitions): contains the start word, no accepted word halts, trips stay inside.
Uses the reader of backward.py, written separately from learn.cpp. usage: verify_found.py FILE"""
import sys
import backward as bw  # also puts py/ on the path
import stack
R = [list(map(int, l.split())) for l in open(sys.argv[1])]
n = len(R); D = [r[1:] for r in R]; acc = {i for i in range(n) if R[i][0]}
B, bad = bw.minimize(D, {i for i in range(n) if i not in acc})
C, cb = bw.back(B, bad, 7)
seen, q, cex = {(0, 0)}, [(0, 0, ())], None
for i, j, w in q:
    if w and w[-1] and i not in bad and j in cb:
        cex = w; break
    for a in range(8):
        if a or w:
            y = (B[i][a], C[j][a], a > 0)
            if y not in seen:
                seen.add(y); q.append((B[i][a], C[j][a], w + (a,)))
def inside(w):
    s = 0
    for a in w: s = B[s][a]
    return s not in bad
c, M = 2, [1, 3]; k = 0
while k < 3000 and max([c] + M) < 8 and inside([c] + M): c, M = stack.pass_map(c, M); k += 1
print('states', len(B), 'closed:', cex is None, 'first failure:', cex, 'real trips inside:', k)
print('PROOF CANDIDATE' if cex is None and k == 3000 else 'not a proof')
