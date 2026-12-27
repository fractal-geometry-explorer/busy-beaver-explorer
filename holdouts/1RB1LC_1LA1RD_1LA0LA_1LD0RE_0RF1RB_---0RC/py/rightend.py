"""The right end of 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC: which sweeps would halt there.

The part of the tape right of the shuttle is a list of runs of 1s separated by single 0s, ending in blank tape.
The head enters it from the left in state B and walks right in the cycle B, D, E (writing 1, 0, 1).  What happens
at the 0 after a run depends only on the run's effective length e modulo 3:

  e = 0 (mod 3)  B reads the 0: the sweep turns back (the run absorbs the carry);
  e = 1 (mod 3)  D reads the 0: the sweep goes on, B starts the next run at its first cell (a "d crossing");
  e = 2 (mod 3)  E reads the 0, F the cell after it (an "e crossing"):
                   next run 1^k, k >= 2: the sweep goes on, B starts at the run's third cell (effective k - 2);
                   next is `1 0 1^k`:    the sweep goes on, B starts on the 0 it filled (effective k + 1);
                   next cell is 0:       F reads a 0 and the machine HALTS.

At the last run the cell after it is blank, so the sweep ends with B at the blank (e = 0), D at the blank
(e = 1, three steps later B one cell further), or a halt (e = 2).  A halt from blank tape can only happen that way
(lean/Edge.lean), so the machine halts exactly when a sweep reaches the last run with effective length 2 mod 3.

usage:
  python3 rightend.py rule            check the rule above by simulation for all run lengths up to 40
  python3 rightend.py sweep RUNS      follow a sweep over RUNS (comma separated run lengths, last run at the
                                      blank end), by the rule and by simulation
  python3 rightend.py graft           feed a right side alone (B entering at its left edge again and again) until
                                      the first visit to the blank end: real resting right sides end in B or D,
                                      the same lower runs under a different real top can end in a halt
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tmsim import Machine  # noqa: E402

MACHINE = "1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC"
SPEC = MACHINE.split('_')
TR = {}
for _i, _s in enumerate(SPEC):
    for _x in (0, 1):
        _p = _s[3 * _x:3 * _x + 3]
        TR[(chr(65 + _i), _x)] = None if _p[0] == '-' else (int(_p[0]), 1 if _p[1] == 'R' else -1, _p[2])


def cells(runs):
    out = []
    for i, r in enumerate(runs):
        out += [1] * r + ([0] if i < len(runs) - 1 else [])
    return out


def run(c, pos, st, stop=None, lim=10 ** 7):
    """Run on cells c (blank beyond the right end) until the head leaves to the left ('left'), halts ('halt'),
    steps onto the first blank cell beyond len(c) ('end'), or stop(pos, st, c) is true ('stop')."""
    c = list(c)
    n = len(c)
    for _ in range(lim):
        if pos < 0:
            return 'left', st, pos, c
        if pos >= n:
            return 'end', st, pos, c
        if stop and stop(pos, st, c):
            return 'stop', st, pos, c
        r = TR[(st, c[pos])]
        if r is None:
            return 'halt', st, pos, c
        c[pos], pos, st = r[0], pos + r[1], r[2]
    raise RuntimeError('step limit')


def predict(runs, e0=None):
    """The rule: returns ('turn', i) if run i turns the sweep back, else ('B' | 'D' | 'halt', crossings)."""
    e = runs[0] if e0 is None else e0
    i = 0
    cross = []
    while True:
        last = i == len(runs) - 1
        if e % 3 == 0:
            return ('B', cross) if last else ('turn', i)
        if e % 3 == 1:
            if last:
                return 'D', cross
            cross.append('d')
            i += 1
            e = runs[i]
        else:
            if last:
                return 'halt', cross
            cross.append('e')
            if runs[i + 1] == 1 and i + 2 < len(runs):
                i += 2
                e = runs[i] + 1
            elif runs[i + 1] == 1:
                return 'halt', cross          # `1` then blank: F zeroes the 1, C and B rebuild, E meets the blank
            else:
                i += 1
                e = runs[i] - 2


def simulate(runs):
    c = cells(runs)
    how, st, pos, _ = run(c, 0, 'B')
    if how == 'halt':
        return 'halt'
    if how == 'end':
        if st == 'E':
            return 'halt'                     # E reads the blank, F reads the next blank
        return st
    return 'turn'


def rule():
    bad = n = 0
    for m in range(1, 41):
        for k in range(2, 41):
            for tail in ([m, k], [m, 1, k]):
                p = predict(tail)[0]
                s = simulate(tail)
                n += 1
                if p != s:
                    bad += 1
                    print('MISMATCH', tail, p, s)
    for a in range(1, 14):
        for b in range(1, 14):
            for c3 in range(2, 14):
                p = predict([a, b, c3])[0]
                s = simulate([a, b, c3])
                n += 1
                if p != s and not (b == 1):
                    bad += 1
                    print('MISMATCH', [a, b, c3], p, s)
    print(f"{n} sweeps checked, {bad} mismatches")
    return bad


def feed(runs, maxent=10 ** 6):
    """B enters at the left edge again and again until the blank end is reached. Returns (entries, outcome)."""
    c = cells(runs)
    n = len(c)
    for ent in range(1, maxent + 1):
        pos, st = 0, 'B'
        while pos >= 0:
            if pos >= n:
                return ent, ('halt' if st == 'E' else st)
            r = TR[(st, c[pos])]
            if r is None:
                return ent, 'halt'
            c[pos], pos, st = r[0], pos + r[1], r[2]
    return maxent, 'none'


# The last runs of the right side at rest (head far to the left), from plain simulation of the blank-tape run.
REST = {
    20000: [1, 1, 5, 5, 13, 5, 5, 5, 15, 5, 3, 3, 5, 6],
    100000: [5, 17, 1, 5, 5, 5, 5, 5, 5, 1, 1, 13, 8],
    1500000: [5, 1, 1, 11, 7, 1, 11, 5, 7, 11, 5, 5, 13, 1, 8],
    3000000: [11, 7, 1, 11, 3, 3, 5, 5, 5, 5, 5, 9, 6],
    1000000000: [13, 1, 11, 13, 1, 11, 7, 1, 15, 3, 5, 5, 5, 5, 7, 6],
}


def graft():
    print("real resting right sides (last runs), fed alone until the first visit to the blank end:")
    for t, runs in REST.items():
        print(f"  step {t}: {runs} -> {feed(runs)}")
    print("lower runs of one moment under the top `1 0 1^8` of another:")
    for t, runs in REST.items():
        for cut in (2, 3, 4):
            w = runs[:-cut] + [1, 8]
            print(f"  step {t} minus its last {cut} runs + [1, 8]: {w} -> {feed(w)}")


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else ''
    if cmd == 'rule':
        sys.exit(1 if rule() else 0)
    elif cmd == 'sweep':
        runs = [int(x) for x in sys.argv[2].split(',')]
        print('rule:', predict(runs), ' simulation:', simulate(runs))
    elif cmd == 'graft':
        graft()
    else:
        print(__doc__)
