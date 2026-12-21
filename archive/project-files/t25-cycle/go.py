from start import *
import sys, time
c = start_at(int(sys.argv[1]))
t0=time.time()
seen, halts, stats, big, work = explore(c, max_events=int(sys.argv[2]), max_len=int(sys.argv[3]))
print('seen', len(seen), 'halts', len(halts), stats, 'big', big, 'pending', len(work), 'rules', sum(1 for v in RULES.values() if v), '%.1fs'%(time.time()-t0))
for h in halts[:5]: print('HALT from', h)
import collections
lens = collections.Counter(len(k.split()) for k in seen)
print(sorted(lens.items())[-10:])
if len(sys.argv)>4:
    for k in list(seen)[:int(sys.argv[4])]: print(k)
