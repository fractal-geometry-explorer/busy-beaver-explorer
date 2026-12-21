import sys, pickle, collections, time
sys.path.insert(0, '/mnt/project-files/rule102-endlayer/absint')
from absint import *
F, R = int(sys.argv[1]), int(sys.argv[2]); MAXR = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
seen = pickle.load(open('/mnt/project-files/rule102-endlayer/seen300k.pkl', 'rb'))
bg = set()
for t in seen:
    c = [cls(x) for x in t]
    bg |= set(zip(c, c[1:]))
print('bigrams', len(bg))
d = D(F, R, bg); A = Abs(d)
start = d.word_state([cls((2, END))])
reach = {start}; frontier = [start]
rounds = 0
while frontier and len(reach) < MAXR:
    for t in frontier: A.need(t, None)
    r = A.run(log=sys.stdout)
    new = []
    for t in list(reach):
        for U in list(A.G[t]):
            for n in splits(A, U):
                if n not in reach:
                    reach.add(n); new.append(n)
    rounds += 1
    print('round', rounds, 'reach', len(reach), 'G states', len(A.G), 'halts', len(A.halts), 'junk', len(d.junk),
          'unc', dict(A.uncovered), flush=True)
    frontier = new
    if A.halts: break
print('halts', len(A.halts))
for h in A.halts[:5]: print(h)
print('junk bigrams', list(d.junk)[:20])
pickle.dump((reach, dict(A.G), A.halts, d.junk), open(f'abs_F{F}_R{R}.pkl', 'wb'))
