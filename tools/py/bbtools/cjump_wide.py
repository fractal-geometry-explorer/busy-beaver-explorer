"""cjump with wider separators: separators and fixed stretches up to 40 cells (cjump's default is 24), and models
with a stretch after the lowest digit tried as soon as a plain model leaves less than 2^12 events of room.
Separators learned in earlier layouts are kept and tried again when an event changes cells beyond a parse.
Optionally logs the tape at every relearn (in these two-counter machines: every relayout).

usage: python3 tools/py/bbtools/cjump_wide.py MACHINE SECONDS [LOG.jsonl]
Trust: trusted computation, as cjump.py (models with a stretch must pass cjump's probation)."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cjump
cjump.GAPMAX = 40; cjump.SEPMAX = 40
_learn = cjump.learn

def learn2(sim, key, nev=64, log=None):
    cjump.ALLOW_GAP = False
    m = _learn(sim, key, nev, log)
    if m is not None and cjump.room(m, sim)[0] >= 1 << 12: return m
    cjump.ALLOW_GAP = True
    m2 = _learn(sim, key, nev, log)
    return m2 if m2 is not None else m
cjump.learn = learn2

# separators seen in earlier layouts: a relayout keeps old stretches of tape, so a separator learned before may
# reappear further out; when an event changes cells beyond a side's parse, try them (kept only if the event is then
# predicted exactly, as for cjump's own online learning)
KNOWN = {'L': set(), 'R': set()}
_lso = cjump.learn_sep_online

def lso(model, before, after, lo):
    _lso(model, before, after, lo)
    for side in ('L', 'R'):
        cur = tuple(model.sepL if side == 'L' else model.sepR)
        KNOWN[side].update(cur)
    if after is None or len(before) != len(after): return
    pr = cjump.predict_one(model, before, lo, lo + 4, lo + len(before) - 5)
    if pr is not None and pr[0] == after: return
    for side in ('L', 'R'):
        for sw in sorted(KNOWN[side], key=len):
            cur = tuple(model.sepL if side == 'L' else model.sepR)
            if sw in cur: continue
            if side == 'L': model.sepL = cur + (sw,)
            else: model.sepR = cur + (sw,)
            pr = cjump.predict_one(model, before, lo, lo + 4, lo + len(before) - 5)
            if pr is not None and pr[0] == after: return
            if side == 'L': model.sepL = cur
            else: model.sepR = cur
cjump.learn_sep_online = lso

if __name__ == '__main__':
    out = open(sys.argv[3], 'a') if len(sys.argv) > 3 else None
    _lb = cjump.learn_best
    def lb(sim, keys, nev):
        m = _lb(sim, keys, nev)
        if m is not None and out is not None:
            t = bytes(sim.seg(sim.lo, sim.hi + 1))
            out.write(json.dumps(dict(steps=sim.steps, lo=sim.lo, head=sim.head, state=sim.state,
                                      tape=''.join(map(str, t)), model=m.desc(), counters=m.counters(sim))) + '\n')
            out.flush()
        return m
    cjump.learn_best = lb
    s, info = cjump.accel(sys.argv[1], 10 ** 3000, float(sys.argv[2]), verbose=1)
    print(('HALT' if s.halted else 'running'), s.steps, 'width', s.hi - s.lo + 1, info)
