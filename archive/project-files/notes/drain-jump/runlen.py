# For each machine: run rleaccel_rec with order splits (g) and record how many times the same order rule is
# applied back to back (a "geometric drain" taken one cycle at a time). Output: machine, setting, macro steps,
# log10 steps, order jumps, number of back-to-back runs, mean and max run length, share of macro steps in order jumps,
# share of order jumps that sit in runs of length >= 4, and whether the rule has a coefficient >= 2 (doubling).
import sys, time, math, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py/bbtools')
sys.set_int_max_str_digits(0)
from rleaccel_rec import RecSim

class M(RecSim):
    def __init__(s, *a, **k):
        super().__init__(*a, **k); s.cur = None; s.runs = []; s.last = -10; s.dbl = 0
    def apply_coll(s, rule, xs):
        ok = super().apply_coll(rule, xs)
        oc = rule[10] if len(rule) > 10 else None
        if ok and oc:
            if s.cur is rule and s.last == s.nmacro - 1:
                s.runs[-1] += 1
            else:
                s.runs.append(1)
                if any(abs(a) >= 2 for cc, ca in rule[9] for a in ca.values()): s.dbl += 1
            s.cur = rule; s.last = s.nmacro
        return ok

m, K, back, secs = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
s = M(m, K, back=back, ordsplit=True)
t0 = time.time()
while s.halted is None and s.nonhalt is None and s.overflow is None and time.time() - t0 < secs:
    s.run(s.nmacro + 2000)
r = s.runs; n = sum(r)
print(m, K, back, s.nmacro, '%.1f' % math.log10(max(s.steps, 1)), n, len(r),
      '%.2f' % (n / len(r) if r else 0), max(r) if r else 0, '%.3f' % (n / max(s.nmacro, 1)),
      '%.3f' % (sum(x for x in r if x >= 4) / n if n else 0), s.dbl, sep='\t', flush=True)
