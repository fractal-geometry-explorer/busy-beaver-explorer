"""Cross-checks of Sim6 against Sim5 from a checkpoint.
  python3 validate.py MACHINE STATE.pkl ROUNDS NCAP
1) Sim5 and Sim6 without block jumps, run to the same round count >= ROUNDS: same tape, | 1 count, steps.
2) Sim6 with block jumps of at most NCAP periods vs Sim6 without block jumps, at the round count of the first
   block jump's end: same tape, | 1 count, steps."""
import pickle, sys, time
import engine, hunt_mach
M, ST, R, NCAP = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
hunt_mach.setup(M)
from skip import Sim5, canon
import skip6
from skip6 import Sim6
d = pickle.load(open(ST, 'rb'))
def load(cls):
    s = cls(); s.__dict__.update(d['sim'])
    if hasattr(s, 'reset_cache'): s.reset_cache()
    return s
def key(s):
    if hasattr(s, 'unstash'): s.unstash()
    return (canon(s.main, s.K), s.steps, s.rounds)
def upto(s, r, op):
    while s.rounds < r and not s.halted: op(s)
t0 = time.time()
a = load(Sim5); upto(a, a.rounds + R, lambda s: s.step_any())
b = load(Sim6); upto(b, a.rounds, lambda s: s.step_once())
print('1)', 'AGREE' if key(a) == key(b) else 'DIFFER', a.rounds, b.rounds, a.steps, b.steps, f'{time.time()-t0:.0f}s'); sys.stdout.flush()
# 2)
orig = skip6.Sim6.build
c = load(Sim6); c.bjumps = 0
nb = 0
while c.bjumps == 0 and not c.halted:
    MARG = skip6.MARGIN
    # cap n by temporarily shrinking the first run seen by the jump: done by patching min() through MARGIN
    r_before = c.rounds
    c.step_once(); c.record()
    if len(c.ring) >= 5:
        r0 = c.ring[-1]
        same = [r for r in list(c.ring)[:-1] if r[5] == r0[5]]
        if len(same) >= 2:
            skip6.MARGIN = max(MARG, c.main[0][0] - (NCAP + 3) * max(1, same[-1][2] - r0[2]))
    c.block_jump(); skip6.MARGIN = MARG
    if c.rounds - r_before > 0 and c.rounds > a.rounds + 10**7: break
print('block jumps', c.bjumps, 'at round', c.rounds, 'steps', c.steps)
e = load(Sim6); upto(e, c.rounds, lambda s: s.step_once())
print('2)', 'AGREE' if key(c) == key(e) else 'DIFFER', c.rounds, e.rounds, c.steps, e.steps, f'{time.time()-t0:.0f}s')
