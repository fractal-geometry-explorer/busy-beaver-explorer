import sys, time, math
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py/bbtools')
sys.set_int_max_str_digits(0)
import rleaccel_rec as R
from rleaccel_rec import RecSim, parse_k, once_only

class M(RecSim):
    def __init__(s, *a, **k):
        super().__init__(*a, **k); s.oo = 0; s.same = 0; s.lastsig = None; s.lastn = -10
    def apply_rule(s, rule):
        ok = super().apply_rule(rule)
        if ok:
            cond = rule[7] if len(rule) > 7 else None
            if (len(rule) <= 9 or rule[9] is None) and (len(rule) <= 8 or rule[8] is None) and once_only(cond, rule[3]):
                s.oo += 1
            sig = s.sig()
            if s.lastsig == sig: s.same += 1
            s.lastsig = sig
        return ok

m, setting, secs = sys.argv[1], sys.argv[2], float(sys.argv[3])
lab, _, opt = setting.partition(':')
if 'm' in lab:
    print(m, setting, 'skip-motif'); sys.exit()
k, w = parse_k(lab)
s = M(m, k, back=w, affine={'a':'all','o':'off'}.get(next((c for c in opt if c in 'ao'), ''), 'exp'), collatz='c' not in opt)
if 's' in opt: s.maxmod = 1
t0 = time.time()
while s.halted is None and s.nonhalt is None and s.overflow is None and time.time() - t0 < secs:
    s.run(s.nmacro + 5000)
print(m, setting, s.nmacro, '%.1f' % math.log10(max(s.steps,1)), s.njumps, s.oo, s.same, s.colljumps, s.affjumps, sep='\t', flush=True)
