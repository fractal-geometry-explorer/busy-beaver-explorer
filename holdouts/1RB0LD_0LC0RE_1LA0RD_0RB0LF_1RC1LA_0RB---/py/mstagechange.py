"""The family's change-of-stage checker (`stage_change.py` of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---) on
1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---, mirrored and renamed (1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC--- from B, as
in `mstagerun.py`): every change of stage with Z empty is run cell by cell and compared with the family's rule of the
return in C, and the transients after it.

usage (from the repository root):
  python3 holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB---/py/mstagechange.py check|transient|settle STAGES [START]
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mstagerun  # noqa: E402  (puts the family folder on the path)
import latestage  # noqa: E402
import stage_law  # noqa: E402
from wordchain import Sim  # noqa: E402

latestage.M = stage_law.M = mstagerun.M
START = int(sys.argv[3]) if len(sys.argv) > 3 and not sys.argv[3].endswith('.json') else 100000000


def start(tr):
    s = Sim(tr)
    s.v = None
    t, p, st = s.t, s.p, mstagerun.START_STATE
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


import stage_change  # noqa: E402
stage_change.M = mstagerun.M
stage_change.reach_stage = start
latestage.TEST_START = stage_law.TEST_START = start
_predict = stage_change.predict


def predict(e, r):
    # The rule predicts no cells for a chain with no item after item 0 (seen in the first stages here): count apart.
    cells, why = _predict(e, r)
    if cells is not None and not cells:
        return None, 'no cells predicted (no item after item 0)'
    return cells, why


stage_change.predict = predict


def diffs(stages):
    """As stage_change.check, and for each change that differs from the rule print where (cells relative to the
    old event cell, the separators of the old chain, the phases (a, b) of each item)."""
    import inspect
    src = inspect.getsource(stage_change.check)
    src = src.replace("tally['match' if ok else 'differ'] += 1",
                      "tally['match' if ok else 'differ'] += 1\n"
                      "                            if not ok:\n"
                      "                                bad = sorted(p for p, b in cells.items() if t[p] != b)\n"
                      "                                print('stage', stage, 'differ at', [p - e for p in bad][:20], 'of', len(cells),"
                      " 'seps', [(x[0] - e, x[1] - e, len(x[2]), len(x[3])) for x in separators(e, r)],"
                      " 'phases', phases(r[2] + [r[3]]), 'new cell', v - e, 'D1 at', d1at[:12])\n"
                      "                                DUMP.append({'stage': stage, 'e': e, 'p': s.p - e, 'st': s.st, 'tape': ''.join(str(s.t[q]) for q in range(e - 400, e + 1200)), 'off': 400, 'r': repr(r), 'want': {str(k - e): b for k, b in cells.items()}, 'newcell': v - e})\n"
                      "                                _rv = read(c, v); _st = phases(r[2] + [r[3]]); _sp = separators(e, r)\n"
                      "                                print('   old seps', [(x[0]-e, x[1]-e, len(x[2]), len(x[3]), val(x[2]), val(x[3])) for x in _sp])\n"
                      "                                print('   rule seps', [(x[0]-e+(2 if a==1 else -2), x[1]-e+(2 if b==1 else -2)) for x, (a, b) in zip(_sp, _st)])\n"
                      "                                print('   new seps', None if _rv is None else [(x[0]-e, x[1]-e, len(x[2]), len(x[3]), val(x[2]), val(x[3])) for x in separators(v, _rv)])\n"
                      "                                lo_, hi_ = min(bad) - 8, max(bad) + 8\n"
                      "                                print('   old ', ''.join(str(s.t[q]) for q in range(lo_, hi_)), 'from', lo_ - e)\n"
                      "                                print('   want', ''.join(str(cells.get(q, '.')) for q in range(lo_, hi_)))\n"
                      "                                print('   got ', ''.join(str(t[q]) for q in range(lo_, hi_)))\n"
                      "                            else:\n"
                      "                                print('stage', stage, 'match; D1 at', d1at[:12], 'new cell', v - e)")
    src = src.replace("t, steps, out, end = c.t, 0, False, max(cells)", "t, steps, out, end = c.t, 0, False, max(cells); nd1 = 0; d1at = []")
    src = src.replace("y = c.tr[(c.st, t[c.p])]", "y = c.tr[(c.st, t[c.p])]\n                            nd1 += (c.st == 3 and t[c.p] == 1)\n                            (c.st == 3 and t[c.p] == 1) and d1at.append(c.p - e)")
    src = src.replace("tally['match' if ok else 'differ'] += 1\n", "tally['match' if ok else 'differ'] += 1\n"
                      "                            tally['D1 in a match' if ok else 'D1 in a differ'] = tally.get('D1 in a match' if ok else 'D1 in a differ', 0) + (nd1 > 0)\n")
    ns = dict(vars(stage_change))
    ns['DUMP'] = DUMP = []
    exec(src.replace('def check(', 'def check_v('), ns)
    ns['check_v'](stages)
    if len(sys.argv) > 3 and sys.argv[3].endswith('.json'):
        import json
        json.dump(DUMP, open(sys.argv[3], 'w'))

if __name__ == '__main__':
    {'diffs': diffs, 'check': stage_change.check, 'transient': stage_change.transient, 'settle': stage_change.settle}[sys.argv[1]](int(sys.argv[2]))
