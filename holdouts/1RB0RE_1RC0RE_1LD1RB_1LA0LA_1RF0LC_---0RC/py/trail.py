"""1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC: an active zone on the left and a static trail on the right.

Takes a snapshot of the tape each time the head reaches a new cell on the right in state C behind the runs
14, 7, 1 (once per period) and prints, for the snapshots of the second half of the run,
  - how far the right end moved per period (always 14 cells),
  - the part of the tape that is the same in every later snapshot when the right ends are aligned (the trail),
  - the size of the part that still changes (the zone),
and the last snapshot in words of runs of 1s: a = runs 1 3, b = 1 7, c = 1 5, d = 1 9, e = 1 14, X = 12, W = 10.

    python3 trail.py [STEPS]      (default 6*10^6; plain Python, about 3 s per 10^6 steps)
"""
import sys
from collections import defaultdict
M = "1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC"
T = {}
for i, s in enumerate(M.split('_')):
    for b in (0, 1):
        x = s[3 * b:3 * b + 3]
        T['ABCDEF'[i], b] = None if x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, x[2])
MARK = '0' + '1' * 14 + '0' + '1' * 7 + '010'


def snapshots(steps):
    t = defaultdict(int); p = 0; q = 'A'; hi = 0; lo = 0; out = []
    for n in range(steps):
        w, d, q = T[q, t[p]]; t[p] = w; p += d
        if p < lo: lo = p
        if p > hi:
            hi = p
            if q == 'C' and ''.join(str(t[k]) for k in range(p - 26, p)) == MARK:
                out.append((n, hi, ''.join(str(t[k]) for k in range(lo, hi))))
    return out


def common_suffix(a, b):
    n = 0
    while n < min(len(a), len(b)) and a[-1 - n] == b[-1 - n]: n += 1
    return n


def words(cells):
    r = [len(x) for x in cells.strip('0').split('0')]; out = []; i = 0
    while i < len(r):
        if r[i] == 1 and i + 1 < len(r) and r[i + 1] in (3, 5, 7, 9, 14):
            out.append({3: 'a', 7: 'b', 5: 'c', 9: 'd', 14: 'e'}[r[i + 1]]); i += 2
        else:
            out.append({12: 'X', 10: 'W'}.get(r[i], '<%d>' % r[i])); i += 1
    return ''.join(out)


if __name__ == '__main__':
    S = snapshots(int(float(sys.argv[1])) if len(sys.argv) > 1 else 6 * 10 ** 6)
    k = len(S) // 2
    print(len(S), 'periods; right end moves by', sorted({b[1] - a[1] for a, b in zip(S, S[1:])}), 'cells per period')
    trail = min(common_suffix(S[k][2], S[j][2]) for j in range(k + 1, len(S)))
    zone = [len(b[2]) - common_suffix(a[2], b[2]) for a, b in zip(S[k:], S[k + 1:])]
    print('snapshot', k, 'at step', S[k][0], ': tape', len(S[k][2]), 'cells, of which the last', trail,
          'are the same in every later snapshot')
    print('cells that change in one period, later snapshots: min', min(zone), 'max', max(zone),
          '; tape at the end', len(S[-1][2]))
    print('last snapshot in words:', words(S[-1][2]))
