#!/usr/bin/env python3
"""The near end of a restart tape as a binary counter, one digit per level (observed law, checked cycle by cycle).

Usage: python3 levels_check.py pure [cycles=3000]          the pure run (walkers from blank tape right of L0)
       python3 levels_check.py STATE [cycles=2000]         a far2.py checkpoint (far_state.pkl.z)

Level j = 0, 1, 2, ... belongs to e = 2^(j+5) - 3. Its marks have the gaps  2^e + D(m),
    D(m) = (6e - 38 + 9(e+17)(-4)^m) / 10,   so D(m+2) = 16 D(m) - 9e + 57,
for m = c, c-2, c-4, ... down to 1 or 2 (nearest mark first: smallest m). The count c is the level's only state:
  c odd:  the group m = 1, 3, ..., c is followed by the staircase of 2^(j+4) - 3 gaps;
  c even: the group m = 2, 4, ..., c, no staircase.
One visit changes c to c + 1, until the group is full (c = C_j); from then on visits switch between C_j - 1 and C_j.
Between two events at the far end the levels work like a binary counter: a restart changes level j exactly when
all levels below it have odd c, and those then become even. Cycles alternate with a short one below level 0, so only
every second restart is looked at. Prints the counts, the full sizes seen and every departure from the law."""
import sys, pickle, zlib
import model
from sp import run, pack
sys.set_int_max_str_digits(0)
def D(e, m):
    q = 6 * e - 38 + 9 * (e + 17) * (-4) ** m
    assert q % 10 == 0
    return q // 10
TAB = {}
def table(j):
    if j not in TAB:
        e = 2 ** (j + 5) - 3; t = {}; m = 1
        while abs(D(e, m)) < 1 << e: t[(1 << e) + D(e, m)] = m; m += 1
        TAB[j] = t
    return TAB[j]
def counts(B):
    """c_j for j = 0, 1, ... as far as the tape follows the law, from the tape stored far end first; and the lead gaps"""
    n = len(B); i = 6; out = []; lead = []; j = 0      # three marks before level 0: 1296, 8628, the lead gap 2^26.78
    get = lambda q: B[n - 1 - q] if q < n else None
    i = 4
    while i + 3 < n:
        t = table(j); e = 2 ** (j + 5) - 3; g = get(i)[1]
        if get(i + 1) != [1, 6] or g.bit_length() > e + 1: break
        q = i + 2; ms = []
        while q + 1 < n and get(q + 1) == [1, 6] and get(q)[1].bit_length() <= e + 2:
            m = t.get(int(get(q)[1]))
            if m is None: break
            ms.append(m); q += 2
        if not ms or ms[0] not in (1, 2) or any(b != a + 2 for a, b in zip(ms, ms[1:])): break
        c = ms[-1]; N = 2 ** (j + 4) - 3
        if c % 2:                                      # the staircase 2*4^N - 2, ..., 30, then 0^6 1^12 0^2 1^4
            if any(get(q + 2 * a) != [0, 2 * 4 ** (N - a) - 2] or get(q + 2 * a + 1) != [1, 6] for a in range(N - 1)): break
            q += 2 * (N - 1)
            if [get(q + a) for a in range(4)] != model.E: break
            q += 4
        out.append(c); lead.append(int(g)); i = q; j += 1
    return out, lead
if __name__ == '__main__':
    src = sys.argv[1] if len(sys.argv) > 1 else 'pure'; N = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    if src == 'pure': B = []; k = 0; N = N or 3000
    else:
        S = pickle.loads(zlib.decompress(open(src, 'rb').read())); k = S['k']; N = N or 2000
        B = [run(a, pack(b)) for a, b in reversed(S['r'])]; del S
    prev = None; full = {}; leads = {}; bad = 0; inc = 0; sat = 0; seen = 0; depth = 0; k0 = k
    for _ in range(N):
        model.cycle_rev(B); k += 1
        if len(B) < 5 or B[-1][1] != 1296 or B[-3][1] != 8628: continue        # the short cycle in between
        c, ld = counts(B); seen += 1; depth = max(depth, len(c))
        for j, g in enumerate(ld):
            if j not in leads: leads[j] = {}
            if j == 0 or j - 1 in full: leads[j].setdefault((c[j] % 2, c[j - 1] % 2 if j else 0), set()).add(g)     # the level below is full
        if prev is not None:
            z = 0                                       # the levels below z are odd: they must become even, level z must change
            while z < len(prev) and prev[z] % 2: z += 1
            for j in range(min(len(prev), len(c))):
                a, b = prev[j], c[j]
                if j > z: ok = a == b
                else:
                    if b == a + 1: inc += 1; ok = full.get(j, b) >= b
                    elif b == a - 1: sat += 1; full.setdefault(j, a); ok = full[j] == a and a % 2 == 1
                    else: ok = False
                if not ok: print('cycle', k, 'level', j, 'c', a, '->', b); bad += 1
            if len(c) < min(len(prev), z + 1): print('cycle', k, 'levels visible', len(prev), '->', len(c))
        prev = c
    print('restarts', k0, '..', k, 'looked at', seen, 'levels seen', depth, 'last counts', prev)
    print('full sizes C_j', dict(sorted(full.items())), 'steps c -> c+1:', inc, 'steps C -> C-1:', sat)
    for j, t in sorted(leads.items()):      # one value for each pair of parities (c_j, c_(j-1)): p_j + q_j + constant
        if not t: continue
        e = 2 ** (j + 5) - 3; one = all(len(x) == 1 for x in t.values()); t = {a: min(x) for a, x in t.items()}
        g = min(t.values()); b = g.bit_length()
        own = {t[0, y] - t[1, y] for y in (0, 1) if (0, y) in t and (1, y) in t}
        low = {t[x, 0] - t[x, 1] for x in (0, 1) if (x, 0) in t and (x, 1) in t}
        ok = one and own <= {(3 * e + 39) // 2} and len(low) <= 1; bad += not ok
        print('level', j, 'lead gap %.6f * 2^%d;' % ((g >> max(0, b - 50)) / 2 ** (min(b, 50) - 1), b - 1), 'c_j even minus odd:', sorted(own),
              '(3e+39)/2 = %d;' % ((3 * e + 39) // 2), 'c_(j-1) even minus odd: 2^%.4f' % (min(low).bit_length() - 53 + __import__('math').log2(min(low) >> (min(low).bit_length() - 53)) if low and min(low) >> 53 else __import__('math').log2(min(low)) if low else 0), '' if ok else 'DIFFERS')
    print('LAW HOLDS' if not bad else '%d DEPARTURES' % bad)
