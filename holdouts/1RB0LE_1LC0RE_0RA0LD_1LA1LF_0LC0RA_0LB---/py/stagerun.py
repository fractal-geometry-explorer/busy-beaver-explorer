"""Follow another sibling of the two-word sweeper family with the stage law of stage_law.py from early on.

1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA--- and 1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0RE--- never show the plain event
shape of the family: from about step 10^7 on the head turns back inside the chain (their "undecoded middle").  That
middle is the stage layout of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE--- (base-3 left words parted by 1010, an
empty Z, and the chain of binary words on the right), reached at once instead of after 10^128 events.  This script
runs the machine cell by cell from blank tape for START steps, then hands the tape to stage_law.run, which finds the
event cell, checks every event run cell by cell against the ported Lean law (chain_event: left words + 1 with
x2 at each wrap, right side by evNext), jumps by the law iterated, spot-checks each jump, and runs every change of
stage cell by cell.

(stage_law.run's last line says "after 10^128 events" because it was written for 1LE; here the stages start after
START steps.)

usage (from the repository root):
  python3 .../py/stagerun.py MACHINE START STAGES
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import latestage  # noqa: E402
import stage_law  # noqa: E402
from wordchain import Sim  # noqa: E402


def main():
    M, START, STAGES = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    latestage.M = M
    stage_law.M = M

    def start(tr):
        s = Sim(tr)
        s.v = None
        t, p, st = s.t, s.p, s.st
        lo = hi = p
        for _ in range(START):
            x = tr.get((st, t[p]))
            if x is None:
                print('HALT within the first %d steps' % START)
                sys.exit()
            t[p] = x[0]
            p += x[1]
            st = x[2]
            lo, hi = min(lo, p), max(hi, p)
        s.p, s.st, s.lo, s.hi = p, st, lo, hi
        return s, p, START, None
    stage_law.TEST_START = start
    latestage.TEST_START = start
    stage_law.run(STAGES, 2)


if __name__ == '__main__':
    main()
