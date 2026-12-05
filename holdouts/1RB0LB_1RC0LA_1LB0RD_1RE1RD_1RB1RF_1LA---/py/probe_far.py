#!/usr/bin/env python3
"""Try a far-end collapse ahead of time, fast (4 December 2026).

Takes a lean.py checkpoint (state.pkl, with its cache.pkl), sets the oldest plain digit to K blocks, and before
each carry to the far end sets every digit between the oldest and the low system to T (runs kept). Then the next
carry out of the low system goes straight to the far end, in minutes instead of a whole counter cycle. The far end
and the oldest digits only see each carry's arrival, so they go through the same steps as on the real tape. The
middle digits lose a few blocks per carry, which the real run would spread over many cycles. It prints the far end
after each arrival. Exact for the tape it builds (the same lean.py sweeps), a forecast for the real one.

    PYTHONHASHSEED=7 python3 py/probe_far.py b2 CKDIR K ARRIVALS [KEEP_LOW=6] [SECONDS]
"""
import os
import sys
import time

which, ck, k, narr = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
keep_low = int(sys.argv[5]) if len(sys.argv) > 5 else 6
secs = float(sys.argv[6]) if len(sys.argv) > 6 else 6600
os.environ['LCACHE_FILE'] = os.path.join(ck, 'cache.pkl')
os.environ.setdefault('LCACHE', '3')
os.environ.setdefault('LEARN_MAX', '2e9')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lean  # noqa: E402
import __main__  # noqa: E402
__main__.Period = lean.Period

lean.C.use(which)
S3 = os.path.join(ck, 'probe_far.pkl')        # resumes from here when it exists
fresh = not os.path.exists(S3)
st, T, nsw = lean.load(S3 if not fresh else os.path.join(ck, 'state.pkl'))
lean.cache_load()
if fresh:
    dig = list(st[1])
    i0 = next(i for i, (w, _) in enumerate(dig) if w in ('Z', 'O', 'T'))
    dig[i0] = (dig[i0][0], k)
    st = (st[0], dig, st[2], st[3])
print('start far:', lean.far_view(st, 8), '%.4e' % T, flush=True)
t0 = time.time()
for a in range(narr):
    dig = list(st[1])
    i0 = next(i for i, (w, _) in enumerate(dig) if w in ('Z', 'O', 'T'))
    for i in range(i0 + 1, len(dig) - keep_low):
        dig[i] = ('T', dig[i][1])
    st = (st[0], dig, st[2], st[3])
    lean.C.register(st)
    head, P = tuple(dig[:i0 + 1]), None
    while tuple(st[1][:i0 + 1]) == head and time.time() - t0 < secs:
        st, T, nsw, P = lean.advance(st, T, nsw, P, seconds=60, log=open(os.devnull, 'w'))
    lean.pickle.dump((st, T, nsw), open(S3 + '.tmp', 'wb'))
    os.replace(S3 + '.tmp', S3)
    print('arrival %d: far:' % (a + 1), lean.far_view(st, 8), '%.4e' % T, flush=True)
    if time.time() - t0 >= secs:
        break
