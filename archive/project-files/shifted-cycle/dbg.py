import sys
sys.path.insert(0,'.')
from rsim import RSim, Halt
m=sys.argv[1]
sim=RSim(m); sim.jlog=[]
orig=sim.sample
def samp():
    sig,refs,counts=sim.signature()
    print(sim.steps, sim.s, sig%1000, counts, [ (it[0][:12]) for it in sim.L+sim.R[::-1]][:12])
    orig()
sim.sample=samp
try: sim.run(int(float(sys.argv[2])))
except Halt: print('halt')
print(sim.jlog)
