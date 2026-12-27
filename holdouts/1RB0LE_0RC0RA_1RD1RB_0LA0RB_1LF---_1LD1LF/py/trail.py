"""1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: the tape at right-end visits is a list of units (01)^k 0.

Takes a snapshot each time the head reaches a new cell on the right in state D.  At these moments the whole
tape is  1 (01)^k1 0 (01)^k2 0 ... : a list of numbers k.  Prints
  - how often a snapshot is exactly of that form,
  - how the list changes between two such snapshots: units added on the left, units changed at the right end,
  - which k occur in the part that does not change, and the last snapshot as a list of k.

    python3 trail.py [STEPS]      (default 4*10^6; plain Python, about 3 s per 10^6 steps)
"""
import sys, re
from collections import defaultdict, Counter
M = "1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF"
T = {}
for i, s in enumerate(M.split('_')):
    for b in (0, 1):
        x = s[3 * b:3 * b + 3]
        T['ABCDEF'[i], b] = None if x[0] == '-' else (int(x[0]), 1 if x[1] == 'R' else -1, x[2])


def snapshots(steps):
    t = defaultdict(int); p = 0; q = 'A'; hi = 0; lo = 0; out = []
    for n in range(steps):
        w, d, q = T[q, t[p]]; t[p] = w; p += d
        if p < lo: lo = p
        if p > hi:
            hi = p
            if q == 'D': out.append((n, lo, hi, ''.join(str(t[k]) for k in range(lo, hi))))
    return out


def units(cells):
    """The list of k if cells (blank ends stripped) are 1 (01)^k 0 (01)^k 0 ... (01)^k, else None."""
    s = cells.strip('0')
    if not s.startswith('1'): return None
    ks = []; body = s[1:]; i = 0
    while i < len(body):
        k = 0
        while body.startswith('01', i): i += 2; k += 1
        ks.append(k)
        if i < len(body):
            if body[i] != '0': return None
            i += 1
    return ks


if __name__ == '__main__':
    S = snapshots(int(float(sys.argv[1])) if len(sys.argv) > 1 else 4 * 10 ** 6)
    n = len(S)
    S = [s for s in S if units(s[3]) is not None]
    U = [units(s[3]) for s in S]
    print(n, 'snapshots,', len(S), 'of them lists of units (01)^k 0 (the others have one more 1 near the right end)')
    zone = []; shifts = Counter()
    for a, b in zip(U[len(U) // 2:], U[len(U) // 2 + 1:]):
        best = (0, 0)
        for d in range(0, 30):                    # the old list without its first unit, d units further in
            m = 0
            while 1 + m < len(a) and 1 + d + m < len(b) and a[1 + m] == b[1 + d + m]: m += 1
            best = max(best, (m, d))
        zone.append(len(a) - 1 - best[0]); shifts[best[1]] += 1
    print('between two snapshots: new units on the left', sorted(shifts.items()),
          '; units at the right end that changed: min', min(zone), 'max', max(zone), 'of', len(U[-1]))
    last = U[-1]; cut = len(last) - max(zone)
    print('k in the part that did not change:', sorted(Counter(last[1:cut]).items()))
    print('last snapshot, first 60 units:', ' '.join(map(str, last[:60])))
    print('last snapshot, the units that still change:', ' '.join(map(str, last[cut:])))
