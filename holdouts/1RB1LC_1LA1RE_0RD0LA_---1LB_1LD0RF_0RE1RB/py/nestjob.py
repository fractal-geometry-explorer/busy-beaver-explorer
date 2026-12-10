"""longrun job: the run of 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB continued with py/nest.py from one overflow event.

State (state.pkl): 'last' = the last event (t, z, W), a whole configuration C>0 (1 0)^z W, from which a chunk
resumes (the anchors are found again, about a minute); 'ev' = (t, z, len W, trailing 1 digits of W) for every event;
'full' = (t, z, W) for every event where z falls (a rebuild) or the trailing count changes; 'edges' = every arrival of
the head on blank tape at the right end (t, state, last 24 cells); 'end' = ('HALT', t) or ('DONE', t).
'cfg' = a whole configuration (t, h, q, cells, lo) taken between two ticks, saved every 10 minutes when no event
came (from epoch 36, 9.07e182 steps, events are far apart); a chunk resumes from it when it is later than 'last'.
Saves after an event at most once every 4 minutes, and before the chunk's deadline.

usage (in the job's src folder, with start.txt = `t z W`):  python3 nestjob.py TMAX_ABSOLUTE
"""
import sys, time
import longrun
from nest import Nest, sci

# an exact integer: a float bound (1e300) clips the batches long before it is reached, and the run passes 1.8e308
TMAX = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 10 ** 100000


class Stop(Exception): pass


def kk(W): return len(W) - len(W.rstrip('1'))


first = open('start.txt').read().split()
t0, z0, W0 = int(first[0]), int(first[1]), first[2]
st = longrun.load(default={'last': (t0, z0, W0), 'ev': [(t0, z0, len(W0), kk(W0))], 'full': [(t0, z0, W0)],
                           'edges': [], 'end': None})
st.setdefault('cfg', None)
if st['end']: sys.exit(0)
last_save = [time.time()]


def prog():
    t, z, W = st['last']
    nreb = sum(1 for x, y in zip(st['ev'], st['ev'][1:]) if y[1] < x[1])
    return 't=%s z=%d len=%d k=%d events=%d rebuilds=%d end_visits=%d' % (sci(t, 4), z, len(W), kk(W), len(st['ev']), nreb, len(st['edges']))


class J(Nest):
    def record_event(s):
        super().record_event()
        e = s.events[-1]
        if e[1] is None: return
        t, z, W = e
        p = st['ev'][-1]
        st['ev'].append((t, z, len(W), kk(W)))
        if z < p[1] or kk(W) != p[3]: st['full'].append(e)
        st['edges'].extend(s.edges[s._ne:]); s._ne = len(s.edges)
        st['last'] = e; st['cfg'] = None
        if time.time() - last_save[0] > 240 or longrun.time_left() < 150:
            longrun.save(st, progress=prog()); last_save[0] = time.time()
        if longrun.time_left() < 120: raise Stop


def hook(s):
    if time.time() - last_save[0] > 600 or longrun.time_left() < 120:
        st['edges'].extend(s.edges[s._ne:]); s._ne = len(s.edges)
        st['cfg'] = s.cfg()
        longrun.save(st, progress=prog() + ' cfg t=%s' % sci(s.t, 4)); last_save[0] = time.time()
        if longrun.time_left() < 120: raise Stop


a = J(log=lambda *x: None)
a._ne = 0
if st['cfg'] is not None and st['cfg'][0] > st['last'][0]: a.load_cfg(*st['cfg'])
else: a.load_event(*st['last'])
a.hook = hook
try:
    r = a.run(TMAX)
except Stop:
    longrun.save(st, progress=prog()); sys.exit(10)
st['edges'].extend(a.edges[a._ne:])
st['end'] = r
longrun.save(st, progress=prog() + ' END %s %s' % r)
sys.exit(0)
