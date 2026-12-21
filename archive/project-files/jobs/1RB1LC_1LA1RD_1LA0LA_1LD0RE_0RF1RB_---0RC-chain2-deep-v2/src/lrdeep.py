"""longrun job (with --mirror the stored tape is in the mirrored frame): deep run of a machine with chain2 (exact).  State: tape, head, state, step count, all events
(step, tape length) and the tape at every cut (restructure).  args: MACHINE [--mirror]"""
import sys, time, os
import longrun
import chain2
m = sys.argv[1]; mir = '--mirror' in sys.argv
mm = chain2.mirror(m) if mir else m
st = longrun.load(default={'m': m, 't': 0, 'tape': [], 'h': 0, 'q': 0, 'events': [], 'cuts': [], 'halted': None})
cuts = st['cuts']
e = None
def log(msg):
    if e is not None and e.tape:
        cuts.append((e.t, msg, chain2.rle(e.tape, e.h, e.q)))
cl = int(sys.argv[sys.argv.index('--cl')+1]) if '--cl' in sys.argv else 4
cr = int(sys.argv[sys.argv.index('--cr')+1]) if '--cr' in sys.argv else 4
e = chain2.Engine(mm, cl, cr, log=log)
e.tape = {x: 1 for x in st['tape']}; e.h = st['h']; e.q = st['q']; e.t = st['t']
last = time.time()
class Stop(Exception): pass
def save():
    st.update(t=e.t, tape=sorted(e.tape), h=e.h, q=e.q)
    lines = ['%d %d' % x for x in st['events']]
    longrun.atomic_write('events.txt', ('\n'.join(lines) + '\n').encode())
    longrun.atomic_write('cuts.txt', ''.join('%d %s\n%s\n' % c for c in cuts).encode())
    longrun.save(st, progress='t=%.6g events=%d cuts=%d' % (e.t, len(st['events']), len(cuts)))
orig = e.step_engine
def se():
    global last
    if time.time() - last > 240:
        save(); last = time.time()
    ok = orig()
    if ok:
        st['events'].append((e.t, max(e.tape) - min(e.tape) + 1))
    return ok
e.step_engine = se
try:
    r = e.run(10**400)
except Stop:
    save(); sys.exit(10)
st['halted'] = e.halted
save()
sys.exit(0)
