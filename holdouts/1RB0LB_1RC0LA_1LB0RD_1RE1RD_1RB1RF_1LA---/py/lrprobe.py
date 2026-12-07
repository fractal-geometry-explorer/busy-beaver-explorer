#!/usr/bin/env python3
"""py/probe_far.py as a longrun job: a far-end collapse tried ahead of time, with checkpoints (7 December 2026).

Same method as probe_far.py (set the oldest plain digit to K blocks; before each carry to the far end set every digit
between the oldest and the low system to T, so the next carry reaches the far end soon), but the state is saved to
$LR_CKPT/probe.pkl every few minutes, also inside an arrival, so a chunk boundary loses nothing.  Written for the
odd case left open by py/margins.py: both far-end collapses seen so far had the oldest digit even at [0]b2_3.

    PYTHONHASHSEED=7 python3 lrprobe.py run  b1|b2 SRC_STATE.pkl SRC_CACHE.pkl K ARRIVALS
    PYTHONHASHSEED=7 python3 lrprobe.py verify b1|b2

The result is $LR_CKPT/result.txt (the far end after each arrival, rewritten whole each time); the job ends (exit 0)
after ARRIVALS arrivals, or when the machine halts (the line HALT and the exception text).
"""
import os
import pickle
import shutil
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
cmd, which = sys.argv[1], sys.argv[2]
CK = os.environ['LR_CKPT']
STATE = os.path.join(CK, 'probe.pkl')
if os.environ.get('PYTHONHASHSEED') != '7':
    sys.exit('PYTHONHASHSEED must be 7 (the period cache is keyed by hash())')

if cmd == 'verify':
    import lean
    lean.C.use(which)
    d = pickle.load(open(STATE, 'rb'))
    assert d['st'][0] is False and all(isinstance(r, int) and r >= 0 for _, r in d['st'][1])
    print('ok: arrival %d of %d, step %.6e' % (d['arr'], d['narr'], float(d['T'])))
    sys.exit(0)

src, src_cache, K, narr = sys.argv[3], sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
keep_low = 6
# the period cache (280 MB) is not part of the checkpoint: a local copy per machine, read at start
local_cache = os.path.join('/var/tmp', 'lrprobe-cache-%s.pkl' % which)
if not os.path.exists(local_cache) and os.path.exists(src_cache):
    part = '%s.%d.part' % (local_cache, os.getpid())
    shutil.copy(src_cache, part)
    os.replace(part, local_cache)
os.environ['LCACHE_FILE'] = local_cache
os.environ.setdefault('LCACHE', '3')
os.environ.setdefault('LEARN_MAX', '2e9')
import lean  # noqa: E402
import __main__  # noqa: E402
__main__.Period = lean.Period
lean.cache_save = lambda: None      # never rewrite the cache copy
lean.C.use(which)
lean.cache_load()


def save(d):
    pickle.dump(d, open(STATE + '.tmp', 'wb'))
    os.replace(STATE + '.tmp', STATE)
    with open(os.path.join(CK, 'result.txt.tmp'), 'w') as f:
        f.write('\n'.join(d['log']) + '\n')
    os.replace(os.path.join(CK, 'result.txt.tmp'), os.path.join(CK, 'result.txt'))
    with open(os.path.join(CK, 'PROGRESS.tmp'), 'w') as f:
        f.write('%s K=%d arrival %d/%d step %.6e far %s\n' % (which, K, d['arr'], d['narr'], float(d['T']),
                                                             lean.far_view(d['st'], 4)))
    os.replace(os.path.join(CK, 'PROGRESS.tmp'), os.path.join(CK, 'PROGRESS'))


if os.path.exists(STATE):
    d = pickle.load(open(STATE, 'rb'))
    lean.C.register(d['st'])
else:
    st, T, nsw = lean.load(src)
    dig = list(st[1])
    i0 = next(i for i, (w, _) in enumerate(dig) if w in ('Z', 'O', 'T'))
    orig = lean.far_view(st, 8)
    dig[i0] = (dig[i0][0], K)
    st = (st[0], dig, st[2], st[3])
    lean.C.register(st)
    d = dict(st=st, T=T, nsw=nsw, arr=0, narr=narr, head=None, K=K,
             log=['# lrprobe %s, oldest plain digit set to %d; source far end %s at %.4e steps' % (which, K, orig, T),
                  'start far: %s' % lean.far_view(st, 8)])
    save(d)

last = time.time()
while d['arr'] < d['narr']:
    st, T, nsw = d['st'], d['T'], d['nsw']
    if d['head'] is None:           # a new arrival: middle digits to T
        dig = list(st[1])
        i0 = next(i for i, (w, _) in enumerate(dig) if w in ('Z', 'O', 'T'))
        for i in range(i0 + 1, len(dig) - keep_low):
            dig[i] = ('T', dig[i][1])
        st = (st[0], dig, st[2], st[3])
        lean.C.register(st)
        d.update(st=st, head=(i0, tuple(dig[:i0 + 1])))
        save(d)
    i0, head = d['head']
    P = None
    try:
        while tuple(st[1][:i0 + 1]) == head:
            st, T, nsw, P = lean.advance(st, T, nsw, P, seconds=60, log=open(os.devnull, 'w'))
            if time.time() - last > 300:
                d.update(st=st, T=T, nsw=nsw)
                save(d)
                last = time.time()
    except Exception as ex:          # noqa: BLE001
        if 'Halt' in type(ex).__name__ or 'halt' in str(ex).lower():
            d['log'].append('HALT near step %.4e: %s %s' % (float(T), type(ex).__name__, ex))
            d.update(st=st, T=T, nsw=nsw, arr=d['narr'])
            save(d)
            sys.exit(0)
        raise
    d['arr'] += 1
    d['log'].append('arrival %d: far: %s %.4e' % (d['arr'], lean.far_view(st, 8), float(T)))
    d.update(st=st, T=T, nsw=nsw, head=None)
    save(d)
    last = time.time()
print('\n'.join(d['log']))
sys.exit(0)
