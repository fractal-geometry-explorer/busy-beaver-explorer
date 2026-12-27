"""Compare the arithmetic machine (atm.py) with the exact simulator (rsim.py) at every round start up to a step
bound: step number and blocks.  The arithmetic machine starts at the third round start.

usage: atmcheck.py <machine> <steps>"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import atm                      # noqa: E402
from rsim import Sim            # noqa: E402


def main():
    m = sys.argv[1]; N = int(float(sys.argv[2])); P = atm.MACHINES[m]
    ref = []
    s = Sim(m)
    while s.steps < N and not s.halted:
        if s.is_stop() and not s.L:
            ref.append((s.steps, s.blocks()))
        s.step()
    assert ref[2] == (atm.START_STEPS, atm.START[2]), ref[:3]
    ref = ref[2:]
    got = []
    try:
        atm.run(P, len(ref) - 1, on_round=lambda st, B: got.append((st, list(B))))
    except atm.Degenerate as e:
        print('DEGENERATE after %d round starts: %s' % (len(got), e)); return 1
    if got != ref:
        i = next(i for i in range(len(ref)) if got[i] != ref[i])
        print('DIFFERS at round start %d: %s, simulator %s' % (i + 3, got[i], ref[i])); return 1
    print('%d round starts agree (steps and blocks), the last at step %d: %s; no move outside the domain'
          % (len(ref), ref[-1][0], ref[-1][1]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
