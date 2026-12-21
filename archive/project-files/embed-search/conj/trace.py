from corr import mstep, nxt
import sys
ds = [int(x) for x in sys.argv[1].split(',')]
s = (2, [4, 6, 7, 14] + ds, [])
target = nxt(ds); print('next', target)
for n in range(1, 400):
    s = mstep(*s)
    if s in ('halt', 'stuck'): print(n, s); break
    print(n, s[0], s[1][:8], s[2][:8], '...' if len(s[1]) > 8 else '')
    if s[2] == [] and s[0] == 2 and target and s[1] == [4, 6, 7, 14] + target: print('REACHED at', n); break
