import sys, pdsM3
from collections import defaultdict, deque
k, c, cap = map(int, sys.argv[1:4])
dfa, inits, word, (rel, ex, h, viol) = pdsM3.build(k, c, cap)
fwd = defaultdict(list)
for (p, g, q) in rel: fwd[p].append((g, q))
def shortest(p, maxn=5):
    # BFS for accepted stacks from p (to 'F')
    res = []
    dq = deque([(p, '')]); seen = set()
    while dq and len(res) < maxn:
        x, w = dq.popleft()
        if x == 'F': res.append(w); continue
        if (x, len(w)) in seen or len(w) > 60: continue
        seen.add((x, len(w)))
        for g, y in fwd.get(x, []):
            dq.append((y, w + (g or '')))
    return res
for (d, q) in viol:
    print(d, q, shortest(('c', d, q)))
