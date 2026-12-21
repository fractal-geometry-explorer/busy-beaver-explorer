"""longrun job: extend the accelerated run of 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB past 1.5e67 steps.
State (state.pkl): {'events': [(t, z, W), ...]} starting with the last event of events_to_1.5e67.txt.
Saves after every event at most once a minute; stops at TMAX steps or a halt."""
import sys, time, longrun
from ext import run, Stop
TMAX = float(sys.argv[1]) if len(sys.argv) > 1 else 1e300
first = open('start.txt').read().split()
st = longrun.load(default={'events': [(int(first[0]), int(first[1]), first[2])], 'end': None})
st.setdefault('edges', [])
if st['end']: sys.exit(0)
last = [time.time()]
def prog():
    t, z, W = st['events'][-1]
    ne = len(st['edges']); nreb = sum(1 for x, y in zip(st['events'], st['events'][1:]) if y[1] < x[1])
    return 't=%.4g z=%d len=%d k=%d events=%d rebuilds=%d end_visits=%d' % (t, z, len(W), len(W) - len(W.rstrip('1')), len(st['events']), nreb, ne)
def hook():
    if time.time() - last[0] > 60 or longrun.time_left() < 120:
        longrun.save(st, progress=prog()); last[0] = time.time()
    if longrun.time_left() < 90: raise Stop
t, z, W = st['events'][-1]
try:
    r = run((t, z, W), TMAX, st['events'], hook, st['edges'])
except Stop:
    longrun.save(st, progress=prog()); sys.exit(10)
st['end'] = r
longrun.save(st, progress=prog() + ' END %s %s' % r)
sys.exit(0)
