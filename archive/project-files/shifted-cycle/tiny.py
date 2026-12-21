import sys, itertools, random, signal
sys.path.insert(0,'.')
from rsim import RSim, Halt
random.seed(1)
hits=0
class TO(Exception): pass
def al(*a): raise TO()
signal.signal(signal.SIGALRM, al)
for trial in range(300):
    rows=[]
    for s in range(3):
        rows.append(''.join(f"{random.randint(0,1)}{random.choice('LR')}{random.choice('ABC')}" for r in range(2)))
    m='_'.join(rows)
    sim=RSim(m); sim.jlog=[]
    signal.alarm(2)
    try: sim.run(10**7)
    except (Halt,TO, Exception): pass
    signal.alarm(0)
    n=[x for x in sim.jlog if x[1] is None]
    if n: hits+=1; print(m, len(n), n[0], sim.steps)
print('hits',hits)
