"""Differential test of the Lean sweep functions against the Python model, along the trimmed run T.

    python3 py/abs/difftest.py [N] [EVERY]

Runs N events of T (halt_evidence.py's trimmed run from sweep checkpoint 5000; default 100000) and records
  - every EVERY-th special sweep (default 20) and every sweep of a rare rule: absm.step's input and output,
    compared with Lean's `astep` (lean/Step.lean);
  - every EVERY-th fast_forward with K > 0: the segment, K and the result, compared with Lean's `ff`, and the
    plain-carry condition `ffOK ds K = true`, `ffOK ds (K + 1) = false` (lean/FF.lean);
  - every EVERY-th whole event (fast_forward, then the special sweep), compared with Lean's `evstep`
    (lean/Run.lean), which computes K itself.
It then evaluates lean/test/DiffTest.lean on them.  Needs the Lean files built (lean/check.sh) and LEAN, LEANLIB
as for tools/lean/check.sh.  Under 2 minutes for the defaults.
"""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..'))
import absm
from counter import first_K, drive, build, next_special, fast_forward, value
from tparse import parse_tokens
from fastabs import split

N = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
EVERY = int(sys.argv[2]) if len(sys.argv) > 2 else 20
H = 2 ** 700; TH = 2 ** 30


def trim(it):
    for i, x in enumerate(it):
        if i >= 6 and isinstance(x, tuple) and len(x) == 3 and x[1] >= TH and x[2] >= TH:
            return it[:i] + [(1, H, H)]
    return it


def start():
    st, s0, k0 = first_K('A'); cnt = [0]; got = [None]

    def lg(steps, sweeps, state, why, pre):
        cnt[0] += 1
        if cnt[0] >= 5000:
            got[0] = parse_tokens(build(*state)); return False
        return True
    drive(st, s0, k0, lg)
    return got[0]


def tok(x):
    if x in ('M', 'I'): return x
    if x[0] == 'Y': return 'Y %d' % x[1]
    return 'D %d %d %d' % x


def toks(it): return ' '.join(tok(x) for x in it) + ' |'


lines = []; ns = nf = ne = 0
it, a, b = start(); it = trim(it)
for n in range(N):
    it0, a0, b0 = it, a, b
    top, seg = split(it); ds = seg[::-1]
    if ds:
        X = value(ds); j, why = next_special(ds, X); K = j - 1
        if K > 0:
            ds2, a, b, _ = fast_forward(ds, a, b, X, K)
            if n % EVERY == 0:
                lines.append('F %s %d %s' % (toks(ds), K, toks(ds2))); nf += 1
            it = top + ds2[::-1]
    r = absm.step(it, a, b)
    if n % EVERY == 0 or r[3] not in ('carry', 'wall', 'O-Z', 'wall-Y', 'O-M0'):
        lines.append('S %s %d %d %s %d %d' % (toks(it), a, b, toks(r[0]), r[1], r[2])); ns += 1
    if n % EVERY == 0:
        lines.append('E %s %d %d %s %d %d' % (toks(it0), a0, b0, toks(r[0]), r[1], r[2])); ne += 1
    it, a, b = trim(r[0]), r[1], r[2]
    if a < H: a = H + a % 2
    if b < H: b = H + b % 2

lean = os.path.join(HERE, '..', '..', 'lean')
lib = os.environ.get('LEANLIB', '/opt/lean-4.34.0/lib/lean')
env = dict(os.environ, LEAN_PATH=':'.join([lib, os.path.join(lean, 'out'),
                                           os.path.join(HERE, '..', '..', '..', '..', 'tools', 'lean', 'out')]))
with tempfile.TemporaryDirectory() as d:
    with open(os.path.join(d, 'cases.tok'), 'w') as f:
        f.write('\n'.join(lines) + '\n')
    print('%d events: %d step cases, %d fast_forward cases, %d event cases' % (N, ns, nf, ne))
    p = subprocess.run([os.environ.get('LEAN', 'lean'), os.path.join(os.path.abspath(lean), 'test', 'DiffTest.lean')],
                       cwd=d, env=env, capture_output=True, text=True)
    sys.stdout.write(p.stdout + p.stderr)
    sys.exit(0 if p.returncode == 0 and ' 0 mismatches' in p.stdout and 'step' in p.stdout else 1)
