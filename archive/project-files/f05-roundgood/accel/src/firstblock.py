"""(accelerated copy, f05-roundgood/accel, 9 Dec 2026; log rows also carry a hash of the list after the first block)
Run one F05 start-A (or start-C) machine with the exact block-list map (f05_run: hybrid.py / hybrid2.py) far,
resumably, and log the first block at every left-end event.

The state at a left-end event is just (step, head position, block list): the tape left of the head is blank, the
head is in frame-A state A reading the 0 in front of enc(list).  So a checkpoint at an event resumes exactly (the
first round after a resume is stepped at the top level instead of through go(list), which the hybrid does exactly
either way; the memo is rebuilt).

usage: firstblock.py MACHINE TARGET_DIGITS [--verify]
  runs until the first left-end event at step >= 10^TARGET_DIGITS (exit 0), checkpointing via longrun.
  --verify: replay from the previous recorded event to the newest one and compare.
"""
import sys, os, time, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.setrecursionlimit(1000000)
import longrun, frames, f05_run, hybrid, hybrid2, hashlib  # noqa
import accel
accel.install()

class Stop(Exception):
    pass

def make(machine):
    fr, fa, st = frames.info(machine)
    H = hybrid2.Hybrid2   # accelerated (accel.py); exact for every table of the family
    return H(fa), ord(st) - 65

def run_from(machine, ev0, on_event, N=None):
    """ev0 = None (blank tape) or (step, pos, list). on_event(step, pos, list, h) is called at each left-end event
    after ev0 (events at ev0 itself are skipped). Returns h."""
    h, st = make(machine)
    sim = hybrid.FastRLE(h.m)
    if ev0 is None:
        sim.q = st
    else:
        t, p, l = ev0
        sim.q = 0
        sim.right = hybrid.runs_of(((0,), list(l)))
        sim.steps = t
        sim.pos = p
    h.sim = sim
    h.top = []
    def ev(s, l):
        if s.pos <= 0 and all(all(c == 0 for c in w) for w, n in s.left):
            if ev0 is not None and s.steps == ev0[0]:
                return
            on_event(s.steps, s.pos, list(l), h)
    try:
        r = h._run(sim, 0, stop_left=False, N=N, on_event=ev)
    except Stop:
        r = "stopped"
    return h, r

def main():
    machine, digits = sys.argv[1], int(sys.argv[2])
    target = 10 ** digits
    st = longrun.load(default=None)
    if "--verify" in sys.argv:
        if st is None or st["prev"] is None:
            print("verify: nothing to check"); return
        got = []
        def oe(t, p, l, h):
            got.append((t, p, l)); raise Stop()
        run_from(machine, st["prev"], oe)
        assert got and got[0] == st["cur"], "replayed event differs"
        print("verify ok: event", st["events"], "step digits", len(str(st["cur"][0]))); return
    if st is None:
        st = {"machine": machine, "events": 0, "cur": None, "prev": None, "log": [], "fcount": 0, "fctx": {},
              "halted": None, "done": False, "secs": 0.0}
    if st["done"]:
        print("already done"); return
    t_start = time.time(); last = [time.time()]
    nf0 = [0]
    def flush_f(h):
        for (t, y, c) in h.fev[nf0[0]:]:
            st["fcount"] += 1
            st["fctx"][(y, c)] = st["fctx"].get((y, c), 0) + 1
        nf0[0] = len(h.fev)
    def save(h):
        flush_f(h)
        st["secs"] += time.time() - last[0]; last[0] = time.time()
        fb = [e[1] for e in st["log"][3:]]
        longrun.save(st, progress="ev=%d step~1e%d first=%s min_first(ev>=3)=%s blocks=%d F=%d F1=%d" % (
            st["events"], len(str(st["cur"][0])) - 1, st["cur"][2][0] if st["cur"][2] else None,
            min(fb) if fb else None, len(st["cur"][2]), st["fcount"],
            sum(n for (y, c), n in st["fctx"].items() if y == 1)))
    lastsave = [time.time()]
    def oe(t, p, l, h):
        st["prev"], st["cur"] = st["cur"], (t, p, l)
        # log: index, first block, number of blocks, step digits, first three blocks (capped), the second block's size digits
        st["log"].append((st["events"], l[0] if l else None, len(l), len(str(t)), [x if x < 10**6 else -len(str(x)) for x in l[:3]],
                          hashlib.sha256(repr(tuple(l[1:])).encode()).hexdigest()[:16]))
        st["events"] += 1
        # the memo of unclean visits is only a cache (2% hits) and its keys are long lists of big numbers: bound it
        if h.memo is not None and len(h.memo) > 2000:
            h.memo.clear()
        if getattr(h, "rawmemo", None) is not None and len(h.rawmemo) > 2000:
            h.rawmemo.clear()
        if t >= target:
            st["done"] = True
            save(h); raise Stop()
        if time.time() - lastsave[0] > 240:
            lastsave[0] = time.time(); save(h)
        if longrun.time_left() < 90:
            save(h)
            time.sleep(10 ** 6)   # the wrapper stops us at the deadline and publishes this checkpoint
    h, r = run_from(machine, st["cur"], oe)
    if r == "halt" or h.halted:
        st["halted"] = str(h.halted); st["done"] = True; save(h)
        print("HALT", h.halted); return
    if st["done"]:
        print("DONE", st["events"]); return
    sys.exit(3 if r != "stopped" else 10)

if __name__ == "__main__":
    main()
