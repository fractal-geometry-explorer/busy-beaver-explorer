"""Follow 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- with the stage law, through its mirror image.

Mirrored, with the states renamed (C, A, B, E, D, F as A, B, C, D, E, F), this machine is the table
1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC--- started in state **B** (this machine starts in A, renamed B; checked
cell for cell against a direct run, `--check`).  This is `stagerun.py` of the family folder with that start state:
it runs START steps cell by cell from blank tape in state B, then hands the tape to the stage follower
(`stage_law.run`), which checks every event run cell by cell against the law that `lean/MStage.lean` proves for
this table (`chain_event`), jumps by the law iterated with spot checks, and runs every change of stage cell by cell.

usage (from the repository root):
  python3 holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/py/mstagerun.py START STAGES
  python3 holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/py/mstagerun.py --check N
"""
import os
import sys

FAM = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---', 'py')
sys.path.insert(0, FAM)
import latestage  # noqa: E402
import stage_law  # noqa: E402
from wordchain import Sim  # noqa: E402

M = '1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---'
ORIG = '1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---'
START_STATE = 1  # B
REN = {0: 1, 1: 2, 2: 0, 3: 4, 4: 3, 5: 5}  # this machine's A..F -> the mirrored table's states


def tab(m):
    t = {}
    for i, s in enumerate(m.split('_')):
        for r in range(2):
            x = s[3 * r:3 * r + 3]
            if x[2] != '-':
                t[(i, r)] = (int(x[0]), 1 if x[1] == 'R' else -1, ord(x[2]) - 65)
    return t


def check(n):
    """Run both machines n steps and compare every configuration through the mirror."""
    a, b = tab(ORIG), tab(M)
    ta, tb = {}, {}
    pa = pb = 0
    sa, sb = 0, START_STATE
    for i in range(n):
        assert REN[sa] == sb and pa == -pb, i
        xa, xb = a[(sa, ta.get(pa, 0))], b[(sb, tb.get(pb, 0))]
        ta[pa] = xa[0]; pa += xa[1]; sa = xa[2]
        tb[pb] = xb[0]; pb += xb[1]; sb = xb[2]
        assert ta.get(pa - xa[1]) == tb.get(pb - xb[1])
    assert all(ta.get(k, 0) == tb.get(-k, 0) for k in set(ta) | {-k for k in tb})
    print('mirror check: %d steps, every configuration matches' % n)


def main():
    if sys.argv[1] == '--check':
        check(int(sys.argv[2]))
        return
    START, STAGES = int(sys.argv[1]), int(sys.argv[2])
    latestage.M = M
    stage_law.M = M

    def start(tr):
        s = Sim(tr)
        s.v = None
        t, p, st = s.t, s.p, START_STATE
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
