"""Closure of every lone cluster that the run shows (more than 25 cells from its neighbours), alone from then on and met
by the head in every phase.  Which of them can reach a halt?   usage: python3 loneclusters.py words25.pkl
(words25.pkl: GMAX=25 python3 phasewords.py 0 1e12 words25.pkl 90)"""
import sys, os, collections, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import onebody
st = lambda c: ''.join(map(str, c))
W, V = pickle.load(open(sys.argv[1], 'rb')); start = sorted({v[:2] for v in V})
U = set(onebody.closure([(bytes([1, 1, 1, 0, 0]), 'L')], 1000)[0])
seen, halts, far, E, left = onebody.closure(start, 10**6)
print('lone (cluster, side) pairs of the run: %d, of them %d in the closed set of 25' % (len(start), len(set(start) & U)))
print('closure: %d pairs, %d open, %d too far, longest cluster %d' % (len(seen), left, len(far), max(len(c) for c, s in seen)))
print('halting arrivals:', [(st(c), 'from the ' + ('right' if l[0] == 'R' else 'left')) for c, l in halts])
rev = collections.defaultdict(set)
for (c, l), (ex, outs) in E.items():
    for o in outs: rev[(o, ex)].add((c, l[0]))
bad = {(c, l[0]) for c, l in halts}; q = list(bad)
while q:
    for y in rev[q.pop()]:
        if y not in bad: bad.add(y); q.append(y)
print('pairs that can reach a halt for some choice of phases: %d of the closure, %d of the run' % (len(bad), len(bad & set(start))))
for c, s in sorted(bad & set(start), key=lambda x: (len(x[0]), x))[:40]: print('   ', st(c), s)
