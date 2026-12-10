"""Shifted-cycle sweep: run rsim on each machine of a shard; log every sample period whose run counts never shrink
(rsim's jump with J = None: an unbounded shifted cycle, if the period behaves the same for all larger counts).
Usage: sweep.py SHARD NSHARDS BUDGET_S  (machines from open.txt).  longrun checkpoint contract."""
import sys, os, time, signal, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import longrun
from rsim import RSim, Halt
shard, nsh, budget = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
ms = [l.strip() for l in open('open.txt') if l.strip()][shard::nsh]
st = longrun.load(default={'done': {}})
class TO(Exception): pass
def al(*a): raise TO()
signal.signal(signal.SIGALRM, al)
last = time.time()
for m in ms:
    if m in st['done']: continue
    sim = RSim(m); sim.jlog = []
    t0 = time.time(); res = 'running'
    signal.alarm(int(budget))
    try:
        tgt = 10**5
        while sim.steps < 1e40:
            sim.run(tgt); tgt = int(tgt * 1.5)
    except Halt: res = 'halt'
    except TO: pass
    except Exception as e: res = 'error ' + repr(e)[:80]
    signal.alarm(0)
    none = [x for x in sim.jlog if x[1] is None]
    st['done'][m] = {'res': res, 'steps': sim.steps, 'jumps': sim.njumps, 'samples': sim.nsamp,
                     'shift_hits': len(none), 'first': [list(map(str, x)) for x in none[:3]], 'sec': round(time.time() - t0, 1)}
    if time.time() - last > 120:
        longrun.save(st, progress='%d/%d hits=%d' % (len(st['done']), len(ms), sum(1 for v in st['done'].values() if v['shift_hits'])))
        last = time.time()
longrun.atomic_write('results.json', json.dumps(st['done'], indent=1))
longrun.save(st, progress='%d/%d done' % (len(st['done']), len(ms)))
