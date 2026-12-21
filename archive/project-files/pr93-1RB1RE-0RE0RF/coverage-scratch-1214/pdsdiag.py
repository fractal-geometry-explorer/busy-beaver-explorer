import sys, heapq
from collections import defaultdict
from pdsW import run
def shortest_stack(rel, ctrl, first):
    tr = defaultdict(list)
    for (p, g, q) in rel: tr[p].append((g, q))
    # Dijkstra on (node) with word
    start = []
    for (g, q) in tr[ctrl]:
        if g == first: start.append((1, q, first))
    import itertools; cnt=itertools.count(); pq = [(len(w), next(cnt), q, w) for (_, q, w) in start]; seen = set()
    while pq:
        n, _, x, w = heapq.heappop(pq)
        if x == 'F': return w
        if x in seen: continue
        seen.add(x)
        for (g, y) in tr[x]:
            if g is None: heapq.heappush(pq, (n, next(cnt), y, w))
            else: heapq.heappush(pq, (n + 1, next(cnt), y, w + g))
    return None
if __name__ == '__main__':
    rrx = sys.argv[1]; k = int(sys.argv[2])
    rel, halts, F = run(rrx, k, '10', '1100100', 'B')
    for (d, q, g) in sorted(halts)[:6]:
        w = shortest_stack(rel, ('c', d, q), g)
        print('halt', d, q, 'stack(top first):', w, ' far-window(nearest last):', d[0])
