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
if '--ropecap' in sys.argv: e.rope_cap = int(float(sys.argv[sys.argv.index('--ropecap')+1]))
e.guess_r = '--guess' in sys.argv
memcap = float(sys.argv[sys.argv.index('--memcap')+1]) if '--memcap' in sys.argv else 4.5e9
e.hard_mem = float(sys.argv[sys.argv.index('--hardmem')+1]) if '--hardmem' in sys.argv else 1.3 * memcap
e.tape = {x: 1 for x in st['tape']}; e.h = st['h']; e.q = st['q']; e.t = st['t']
e.search_hint = st.get('search')
def on_search(hint):
    # mid-step checkpoint: the configuration has not moved during the search, so (tape, t, hint) is consistent
    global last
    st['search'] = hint
    if time.time() - last > SAVE_S:
        save(); last = time.time()
e.on_search = on_search
last = time.time()
SAVE_S = float(os.environ.get("LRDEEP_SAVE_S", 240))
floor = 0
class Stop(Exception): pass
def eng_state():
    # what the engine has learned, so a resumed chunk continues the same step instead of starting over
    if getattr(e, 'b', None) is None or not hasattr(e, 'Rs'): return None
    if not (e.b - e.cl <= e.h <= e.b + e.cr): return None
    return {'b': e.b, 'core': dict(e.core_rho['R']), 'rho': [dict(d) for d in e.Rs.rho]}
def save():
    st.update(t=e.t, tape=sorted(e.tape), h=e.h, q=e.q, eng=eng_state())
    lines = ['%d %d' % x for x in st['events']]
    longrun.atomic_write('events.txt', ('\n'.join(lines) + '\n').encode())
    longrun.atomic_write('cuts.txt', ''.join('%d %s\n%s\n' % c for c in cuts).encode())
    longrun.save(st, progress='t=%.6g events=%d cuts=%d' % (e.t, len(st['events']), len(cuts)))
orig = e.step_engine
def se():
    global last
    if time.time() - last > SAVE_S:
        save(); last = time.time()
    try:
        rss = int(open('/proc/self/statm').read().split()[1]) * 4096
    except Exception:
        rss = 0
    global floor
    if rss > max(memcap, floor + 1.5e9):
        # memory cap: drop every table (they are rebuilt from the tape as needed)
        import chain
        e.cache = {}; e.R = chain.Ropes(); e.memo = {}; e.nodes = {}; e.ninfo = []
        e.Rs.memo = [dict() for _ in e.Rs.memo]; e._rv = None
        e.rebuild_keep()
        import gc; gc.collect()
        floor = rss
    ok = orig()
    if ok:
        st['events'].append((e.t, max(e.tape) - min(e.tape) + 1))
    return ok
e.step_engine = se
warm = False
if st.get('eng') and '--cold' not in sys.argv:
    g = st['eng']
    e.build(g['b'])
    e.core_rho['R'].update(g['core'])
    for k, d in enumerate(g['rho']):
        if d:
            e.Rs.ensure(k); e.Rs.rho[k].update(d)
    e._rv = None
    warm = True
try:
    r = e.run(int(float(os.environ.get('TMAX','1e400'))), start_engine=warm)
except Stop:
    save(); sys.exit(10)
st['halted'] = e.halted
save()
sys.exit(0)
