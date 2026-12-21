import sys
PY = "/home/user/busy-beaver-explorer/holdouts/1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---/py"
sys.path.insert(0, PY)
import fastdeep, hybrid, rle, frames
fastdeep.drop_steps()
class Stop(Exception): pass
def run_from(fa, blocks, events, cls=fastdeep.Deep):
    """frame-A table fa from 0^inf A> 0 enc(blocks): next `events` left-end lists (the start not included)."""
    h = cls(fa); sim = hybrid.FastRLE(fa)
    sim.right = hybrid.runs_of(((0,), tuple(blocks))); sim.q = 0
    h.sim = sim; out = []
    def ev(s, l):
        if all(all(c == 0 for c in w) for w, n in s.left):
            out.append(list(l))
            if len(out) > events: raise Stop
    try:
        h._run(sim, 0, stop_left=False, N=None, on_event=ev); r = "end"
    except Stop: r = "events"
    except rle.Halt: r = "halt"
    return out, r, h
def fa_of(m): return frames.info(m)[1]
