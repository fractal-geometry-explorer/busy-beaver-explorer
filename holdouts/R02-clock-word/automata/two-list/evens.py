"""Inner runs of length 2 mod 4 in the words of the phase-map orbit: python3 evens.py MACHINE STEPS PSTEPS
For each tick start of the orbit, the word and up to PSTEPS further trips from it; counts the runs of 1s of length
2 mod 4 before the last run (a trip that halts was only found on words with at least two)."""
import collections
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'py'))
import cwmodel  # noqa: E402

M = cwmodel.Model(sys.argv[1])
o, seen, best, tries = M.start(), collections.Counter(), {}, 0
for i in range(int(sys.argv[2])):
    if o[0] != 'ts':
        print('orbit ends:', o[:2])
        break
    _, l, j, w, _ = o
    W = bytes(w)
    for _ in range(int(sys.argv[3])):
        runs = [len(x) for x in ''.join(map(str, W)).split('0')]
        n = sum(r % 4 == 2 for r in runs[:-1])
        seen[n] += 1
        best.setdefault(n, (i, runs))
        r = M.c.P(W)
        if r[0] == 'abn':
            break
        W = (r[0] + W[r[1]:]).rstrip(b'\0')
    o = M.next(l, j, w)[2]
print(sys.argv[1], 'words by number of inner runs 2 mod 4:', sorted(seen.items()))
for n in sorted(best):
    print('  first with', n, 'at map step', best[n][0], best[n][1][:40])
