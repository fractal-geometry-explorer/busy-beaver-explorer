"""longrun job: the block-cycle accelerator from blank tape to 10^TMAXEXP steps, every E1 logged with its context."""
import sys, time, os
import longrun
import run
from sideacc import Tape
TMAX = 10 ** int(os.environ.get('TMAXEXP', '120'))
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
        tp = run.load(st['T']); assert tp.t > 0 and st['T'].split()[6].count('1') > 0
        tp.e1log = []; tp.run(1000)   # the state runs
        sys.exit(0)
    st = longrun.load(default={'T': None, 'log': [], 'state': None, 'done': False})
    if st['done']: sys.exit(0)
    last = [time.time()]
    def stop(tape, state):
        st['T'] = tline(tape); st['state'] = state
        if time.time() - last[0] > 300:
            longrun.save(st, progress='t=%.4e e1=%d visits=%d lines=%d' % (tape.t, tape.e1, -tape.lo(), len(st['log'])))
            last[0] = time.time()
        return False
    out = Out(st['log'])
    tape = run.main(TMAX, None, start=st['T'], out=out, state=st['state'], stop=stop)
    st['T'] = tline(tape); st['done'] = True
    longrun.save(st, progress='DONE t=%.4e e1=%d halted=%s' % (tape.t, tape.e1, getattr(tape, 'halted', False)))
    sys.exit(0)
