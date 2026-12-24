"""validate.py STEPS: run the exact simulator (bsim) to STEPS, remember every checkpoint; then run the jump simulator
and check that every checkpoint it reaches (after a reload the grid is the true one) is a checkpoint of the exact run."""
import sys,io
from bsim import *
import jump
s=Sim(); maxs=int(float(sys.argv[1])); known=set(); top=0
while s.steps<maxs:
    s.step(); c=jump.ckpt(s)
    if c: known.add(c[0]); top=max(top,jump.split(c[0])[2][-1] if jump.split(c[0]) else 0)
print('exact checkpoints',len(known),'largest top block',top)
bad=[0]; seen=[0]
class Done(Exception): pass
def hook(s,L,r,rest,z,trips):
    sp=jump.split(L)
    if sp and sp[2][-1]>top: raise Done
    seen[0]+=1
    if L not in known: bad[0]+=1; print('MISMATCH',L[:300])
log=io.StringIO()
try: jump.run(1e30,log,hook=hook)
except Done: pass
nj=sum(1 for l in log.getvalue().split('\n') if l.startswith('jump'))
print('jump simulator: checkpoints compared',seen[0],'jumps',nj,'mismatches',bad[0])
sys.exit(1 if bad[0] else 0)
