import sys, time, math, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/tools/py/bbtools')
sys.set_int_max_str_digits(0)
from rleaccel_rec import RecSim, parse_k, ProofFail

class M(RecSim):
    def __init__(s, *a, **k):
        super().__init__(*a, **k); s.fails = collections.Counter()
    def try_prove(s, *a, **k):
        try:
            return super().try_prove(*a, **k)
        except ProofFail as e:
            a0 = e.args[0] if e.args else '?'
            s.fails[a0 if isinstance(a0, str) else 'other'] += 1
            raise

m, setting, secs, ge = sys.argv[1], sys.argv[2], float(sys.argv[3]), sys.argv[4] == '1'
lab, _, opt = setting.partition(':')
if 'm' in lab:
    print(m, setting, ge, 'skip-motif', sep='\t'); sys.exit()
k, w = parse_k(lab)
s = M(m, k, back=w, affine={'a':'all','o':'off'}.get(next((c for c in opt if c in 'ao'), ''), 'exp'),
      collatz='c' not in opt, ordsplit='g' in opt, gedrain=ge)
if 's' in opt: s.maxmod = 1
t0 = time.time()
while s.halted is None and s.nonhalt is None and s.overflow is None and time.time() - t0 < secs:
    s.run(s.nmacro + 5000)
lv = dict(sorted(s.levels.items())) if hasattr(s, 'levels') else {}
top = ','.join('%s:%d' % kv for kv in s.fails.most_common(4))
print(m, setting, int(ge), s.nmacro, '%.2f' % math.log10(max(s.steps,1)), s.njumps, s.ngedrain, s.nmultidec, lv, top,
      s.halted, s.nonhalt, sep='\t', flush=True)
