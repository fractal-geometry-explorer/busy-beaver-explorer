import sys, time, json
sys.path.insert(0, '/mnt/project-files/shifted-cycle')
from rsim import RSim, Halt
m = sys.argv[1]; budget = float(sys.argv[2])
sim = RSim(m); sim.jlog = []
t0 = time.time(); res = None
try:
    tgt = 10**5
    while time.time() - t0 < budget and sim.steps < 1e30:
        sim.run(tgt); tgt = int(tgt * 1.5)
except Halt:
    res = 'halt'
except Exception as e:
    res = repr(e)[:100]
none = [x for x in sim.jlog if x[1] is None]
print(json.dumps({'m': m, 'steps': sim.steps, 'res': res, 'jumps': sim.njumps, 'logged': len(sim.jlog), 'J_none': len(none), 'first_none': none[:3]}))
