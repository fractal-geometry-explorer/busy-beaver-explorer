"""longrun --verify: the restored state.pkl must load, and Sim6 (without block jumps) and the old Sim5 must agree
on the next 300 rounds from it (tape, `| 1` count, steps)."""
import os, pickle, sys
import hunt_mach
M = sys.argv[1]; hunt_mach.setup(M)
from skip import Sim5, canon
from skip6 import Sim6
ck = os.path.join(os.environ.get('LR_CKPT', '.'), 'state.pkl')
if not os.path.exists(ck): print('no checkpoint: fresh start'); sys.exit(0)
d = pickle.load(open(ck, 'rb'))
def load(cls):
    s = cls(); s.__dict__.update(d['sim'])
    if hasattr(s, 'reset_cache'): s.reset_cache()
    return s
a = load(Sim5); R = a.rounds + 300
while a.rounds < R and not a.halted: a.step_any()
b = load(Sim6)
while b.rounds < a.rounds and not b.halted: b.step_once()
b.unstash()
ok = (canon(a.main, a.K), a.steps, a.rounds) == (canon(b.main, b.K), b.steps, b.rounds)
print('verify', 'AGREE' if ok else 'DIFFER', a.rounds, a.steps)
sys.exit(0 if ok else 1)
