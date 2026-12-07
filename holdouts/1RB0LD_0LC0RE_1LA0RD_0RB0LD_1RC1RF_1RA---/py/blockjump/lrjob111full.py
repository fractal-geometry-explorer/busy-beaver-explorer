"""longrun job: the block-cycle accelerator from blank tape, with a 111-window logger on every direct stretch.

Every write that creates a `1 1 1` window is classified by (transition, offset of the window from the written cell).
The only kind that can ever lead to a halt is P2: C reads 0 at cell a with cells a+1, a+2 already 1, writes 1 and
moves left (every other kind is erased on the next step or lies right of the head; see the README of the machine).  Each P2 window
is followed until the head next enters cell a: the line records its state there (B, E or F would halt), the steps,
how far left the head went, and the tape left of a at birth."""
import sys, time, os
from collections import Counter
import longrun
import run, sideacc, driver
from sideacc import Tape, T, E1, sci
TMAX = 10 ** int(os.environ.get('TMAXEXP', '280'))
LOG = None          # list of output lines (the job state's log)
WCLS = Counter()    # window creations by kind, over the whole run

def ctx(tp, a, left, right):
    return ''.join(str(tp.get(q)) for q in range(a - left, a)) + '|' + ''.join(str(tp.get(q)) for q in range(a, a + right))

def run111(self, n, stop=None):
    get = self.get
    if not hasattr(self, 'p2'): self.p2 = []
    for _ in range(n):
        p = self.pos; s = self.st; r = get(p)
        tr = T[(s, r)]
        if tr is None:
            return 'HALT'
        if (s, r) == E1:
            self.e1 += 1
            if hasattr(self, 'e1log'):
                self.e1log.append((self.t, p - self.lo(), ''.join(str(get(q)) for q in range(p - 12, p)) + '[' + ''.join(str(get(q)) for q in range(p, p + 13))))
        if self.p2:
            keep = []
            for w in self.p2:
                if p == w['a']:
                    LOG.append('P2RET t=%d a=%d state=%s steps=%d minrel=%d bounces=%d win=%d%d%d' % (
                        w['t'], w['a'] - self.lo(), 'ABCDEF'[s], self.t - w['t'], w['min'] - w['a'], w['nb'],
                        get(p), get(p + 1), get(p + 2)))
                else:
                    if p < w['min']: w['min'] = p
                    if p == w['a'] - 1 and tr[1] < 0: w['nb'] += 1
                    keep.append(w)
            self.p2 = keep
        if tr[0] == 1 and r == 0:
            self.set(p, 1)
            for a in (p - 2, p - 1, p):
                if get(a) and get(a + 1) and get(a + 2):
                    WCLS['%s0 off%+d' % ('ABCDEF'[s], a - p)] += 1
                    if s == 2 and a == p:
                        self.p2.append({'a': a, 't': self.t, 'min': p, 'nb': 0})
                        LOG.append('P2 t=%d a=%d lo=%d hi=%d nested=%d ctx=%s' % (self.t, a - self.lo(), self.lo(), self.hi(), len(self.p2) - 1, ctx(self, a, (a - self.lo() + 2) if (get(a-1) and not get(a-2) and get(a-3)) else min(400, a - self.lo() + 2), 8)))
            self.set(p, 0)
        self.set(p, tr[0]); self.pos += tr[1]; self.st = tr[2]; self.t += 1
        if stop and stop(self): return 'STOP'
    return None
Tape.run = run111

_apply = run.apply
def apply111(tape, best):
    for w in getattr(tape, 'p2', []):
        LOG.append('P2OPEN-AT-JUMP t=%d a=%d jumpstart=%d' % (w['t'], w['a'] - tape.lo(), tape.t))
    tape.p2 = []
    return _apply(tape, best)
run.apply = apply111

class Out:
    def __init__(self, lines): self.lines = lines
    def write(self, s):
        if s.strip(): self.lines.extend(x for x in s.split('\n') if x.strip())
    def flush(self): pass
def tline(tape):
    lo, s = run.norm(tape)
    return 'T %d %d %d %s %d %s' % (tape.t, lo, tape.pos, 'ABCDEF'[tape.st], tape.e1, s)
if __name__ == '__main__':
    if '--check' in sys.argv:
        st = longrun.load(default=None)
        if st is None: sys.exit(0)
        if st['T'] is None: sys.exit(0)
        tp = run.load(st['T']); assert tp.t > 0
        LOG = []; tp.e1log = []; tp.run(1000)
        sys.exit(0)
    st = longrun.load(default={'T': None, 'log': [], 'state': None, 'done': False, 'wcls': {}})
    if st['done']: sys.exit(0)
    LOG = st['log']; WCLS.update(st.get('wcls', {}))
    last = [time.time()]
    def stop(tape, state):
        if getattr(tape, 'p2', []): return False      # never checkpoint with a P2 window open
        st['T'] = tline(tape); st['state'] = state; st['wcls'] = dict(WCLS)
        if time.time() - last[0] > 300:
            longrun.save(st, progress='t=%s e1=%d visits=%d P2=%d' % (sci(tape.t, 4), tape.e1, -tape.lo(), sum(1 for l in LOG if l.startswith('P2 '))))
            last[0] = time.time()
        return False
    out = Out(LOG)
    tape = run.main(TMAX, None, start=st['T'], out=out, state=st['state'], stop=stop)
    st['T'] = tline(tape); st['done'] = True; st['wcls'] = dict(WCLS)
    longrun.save(st, progress='DONE t=%s e1=%d halted=%s P2=%d' % (sci(tape.t, 4), tape.e1, getattr(tape, 'halted', False), sum(1 for l in LOG if l.startswith('P2 '))))
    sys.exit(0)
