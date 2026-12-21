"""Lifetime of a touching 1 at the right end, with any left side.
State: the last K tokens of the tail (class words, sizes mod 4), while they contain 1_0.  Each round trip the left
side does one of: nothing, or G(L . z) for L = (), any single interior token, or (odd, 3_0 / 3_2); last K kept.
Starts: the end windows of all 148 BFS tails that contain 1_0 (and x 1 1_0 1$ for x = 1, 5).  Reports halts, or how
the 1_0 dies.  usage: life10.py K [all]  (all: left tokens of every class and gap, not just interior ones)"""
import sys, os, pickle, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from zone import GC, Halt, ONE
from absint import END, cls, odd, regular
K = int(sys.argv[1]); ALL = len(sys.argv) > 2
SC = (1, 2, 3, 4, 'B0', 'B1', 'B2', 'B3')
if ALL:
    LEFT = [(sc, g) for sc in SC for g in (0, 2, 3, 5)]
else:
    LEFT = [(sc, 3) for sc in SC] + [(3, 0), (3, 2)]
PAIRS = [((a, 3), x) for a in (1, 3, 'B1', 'B3') for x in LEFT if x[1] != 3]
g = GC(cap=2 * K + 6)
seen = pickle.load(open('/mnt/project-files/rule102-endlayer/seen300k.pkl', 'rb'))
starts = set()
for t in seen:
    if (1, 0) in t and t.index((1, 0)) >= 3 and len(t) - t.index((1, 0)) <= K - 3:
        starts.add(tuple(cls(x) for x in t[-K:]))
starts.add(((1, 3), (1, 3), (1, 0), (1, END)))
starts.add((('B1', 3), (1, 3), (1, 0), (1, END)))
print('starts', len(starts))
par = {s: None for s in starts}
q = collections.deque(starts); halts = []; deaths = collections.Counter(); unc = collections.Counter()
while q:
    z = q.popleft()
    for L in [()] + [(x,) for x in LEFT] + list(PAIRS):
        try:
            Us = g.G(L + z)
        except Halt as h:
            halts.append((z, L, h.args[0]))
            if len(halts) <= 6:
                print('HALT left', L, 'window', z); x = z
                while par.get(x): print('    <-', par[x]); x = par[x][0]
            continue
        except ValueError as e:
            unc[str(e)[:50]] += 1; continue
        for U in Us:
            w = U[-K:]
            if (1, 0) not in w:
                deaths['consumed'] += 1; continue
            if w not in par:
                par[w] = (z, L); q.append(w)
    if len(par) > 3000000: print('too many'); break
print('windows', len(par), 'halts', len(halts), dict(deaths), 'uncovered', dict(unc))
print(collections.Counter(str(h[1]) for h in halts).most_common(10))
