"""Continue the accelerated run of 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB from one overflow event.

The tape at an event is C>0 (1 0)^z W (W in digits, `1 0` = 0, `1 1` = 1), so an event line `t z W` is a whole
configuration.  `py/accel.py` is started on it without waiting for the next event (`wait0=False`) and run on; every
later event and every arrival of the head on blank tape at the right end is recorded.  Used for the run from the last
event of 1.497·10^67 to 1.275·10^127 steps (longrun job `1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB-tail-ext`, results in
`runs/tail_ext_1e127.txt`); at 1.275·10^127 the run enters epochs with two alternating tick bases, which this simulator
cannot jump (one event per minutes, doubling), and the run was continued with chain2x.

usage:
  python3 tailext.py EVENTS IDX N        start from event IDX of an events file (lines `t z W ...`), compare the next
                                         N events with the file (exit 1 on a difference)
  python3 tailext.py run 'T Z W' TMAX    run from one event to TMAX steps; print each event whose k (trailing 1
                                         digits of W) changes or whose z falls, and each right-end arrival
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from accel import Acc, Edges, Halt


class Stop(Exception): pass


def load_tape(a, t, z, W):
    a.c = {}; a.h = 0; a.q = 2; a.t = t
    cells = [0] + [1, 0] * z
    for d in W: cells += [1, 1] if d == '1' else [1, 0]
    for i, v in enumerate(cells):
        if v: a.c[i] = 1
    a.lo = 0; a.hi = len(cells)


class A(Edges):
    tick_cap = 15 * 10 ** 7
    def record_event(s):
        super().record_event()
        e = s.events[-1]
        if e[1] is None: return
        s.out.append(e)
        s.hook()


def run(start, tmax, out, hook, edges=None):
    """Run from the event start = (t, z, W) to tmax steps; out receives the events, edges the right-end arrivals
    (step, state letter, last 24 cells); hook() is called after each event and may raise Stop."""
    a = A(log=print); a.out = out; a.hook = hook
    if edges is not None: a.edges = edges
    load_tape(a, *start)
    try: a.main(tmax=tmax, wait0=False)
    except Halt as h: return ('HALT', h.args[0])
    return ('DONE', a.t)


def kk(W): return len(W) - len(W.rstrip('1'))


def main():
    if len(sys.argv) == 4 and sys.argv[1] == 'run':
        t, z, W = sys.argv[2].split()[:3]
        out, edges = [], []; seen = [0]
        def hook():
            e = out[-1]; p = out[-2] if len(out) > 1 else None
            if p is None or kk(e[2]) != kk(p[2]) or e[1] < p[1]:
                print('E %.6g z=%d len=%d k=%d ...%s' % (e[0], e[1], len(e[2]), kk(e[2]), e[2][-60:]), flush=True)
            for x in edges[seen[0]:]: print('END %.6g %s ...%s' % x, flush=True)
            seen[0] = len(edges)
        print(run((int(t), int(z), W), float(sys.argv[3]), out, hook, edges))
    elif len(sys.argv) == 4:
        ev = [l.split() for l in open(sys.argv[1]) if l[0].isdigit()]
        i = int(sys.argv[2]); n = int(sys.argv[3])
        out = []
        def hook():
            if len(out) >= n: raise Stop
        try: run((int(ev[i][0]), int(ev[i][1]), ev[i][2]), 1e300, out, hook)
        except Stop: pass
        ref = [(int(x[0]), int(x[1]), x[2]) for x in ev[i + 1:i + 1 + n]]
        bad = sum(1 for a, b in zip(out, ref) if a != b) + abs(len(out[:n]) - len(ref))
        print('compared %d events, %d differ' % (len(ref), bad))
        sys.exit(1 if bad else 0)
    else:
        print(__doc__); sys.exit(2)


if __name__ == '__main__':
    main()
