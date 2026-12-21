"""longrun driver for the lean accelerator (py/lean.py) of the collapse pair
1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA--- (b1) and 1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC--- (b2).

    PYTHONHASHSEED=7 python3 lrjob.py run b1|b2       resume from $LR_CKPT/state.pkl, run until stopped
    PYTHONHASHSEED=7 python3 lrjob.py verify b1|b2    check that $LR_CKPT/state.pkl loads and has the digit shape

$LR_CKPT holds state.pkl ((st, T, nsw), written by lean.save via rename), state.pkl.learn (a learn in progress,
tagged by its nsw, 29 November 2026) and cache.pkl (the last LCACHE=3 learned
periods, so a restart does not learn the current period again; the cache index uses hash(), hence the fixed seed).
The job never finishes by itself: it runs until the wrapper ends the chunk.
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'holdouts', '1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---', 'py'))
CK = os.environ['LR_CKPT']
os.environ['LCACHE_FILE'] = os.path.join(CK, 'cache.pkl')
os.environ.setdefault('LCACHE', '3')
os.environ.setdefault('LEARN_MAX', '2e9')   # periods now grow past the default 3e7 sweeps of a learn
os.environ.setdefault('LEARN_CK', '900')    # a learn in progress is saved every 15 minutes (state.pkl.learn)
if os.environ.get('PYTHONHASHSEED') != '7':
    sys.exit('PYTHONHASHSEED must be 7 (the cache index is keyed by hash())')

import lean  # noqa: E402
import __main__  # noqa: E402

__main__.Period = lean.Period   # caches written by `python3 py/lean.py run` pickled it as __main__.Period

cmd, which = sys.argv[1], sys.argv[2]
lean.C.use(which)
st, T, nsw = lean.load(os.path.join(CK, 'state.pkl'))
if cmd == 'verify':
    assert st[0] is False and all(w and isinstance(r, int) and r >= 0 for w, r in st[1]), 'bad digit list'
    assert isinstance(T, int) and T > 0 and nsw > 0
    print('ok: step %s, %d sweeps, %d digits' % (lean.sci(T), nsw, len(st[1])))
    sys.exit(0)

_save = lean.save


def save(path, st, T, nsw):
    _save(path, st, T, nsw)
    p = os.path.join(CK, 'PROGRESS')
    with open(p + '.tmp', 'w') as f:
        f.write('%s step %s (%d decimal digits) after %d sweeps, %d cached periods\n' % (
            which, lean.sci(T), len(T.__str__()), nsw, len(lean.CACHE)))
    os.replace(p + '.tmp', p)


lean.save = save
print('start %s at step %s, %d sweeps, %s' % (which, lean.sci(T), nsw, time.ctime()), flush=True)
lean.run(st, T, nsw, None, os.path.join(CK, 'state.pkl'))
