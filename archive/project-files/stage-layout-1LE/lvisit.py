"""Left-unit visit table for the 1LE table: a unit (digit 0/1/2 or separator s, in the original alignment) entered from
the right in state q; when the head leaves to the left in state x it 'calls' the units further left, which are assumed
to give the head back on the unit's leftmost cell boundary (entering from the left) in some state r; the visit ends when
the head leaves to the right. Prints, per (unit, q), the call states and, for each assumed return r, the outcome."""
M = '1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---'
S = 'ABCDEF'
TR = {}
for i, blk in enumerate(M.split('_')):
    for r in (0, 1):
        x = blk[3 * r:3 * r + 3]
        if x[0] != '-':
            TR[(S[i], r)] = (int(x[0]), 1 if x[1] == 'R' else -1, x[2])
CELLS = {'0': [1, 0, 0], '1': [1, 1, 0], '2': [0, 1, 0], 's': [1, 0, 1, 0]}
def name(c):
    for k, v in CELLS.items():
        if v == c: return k
    return ''.join(map(str, c))
def go(c, p, st, n=0):
    while 0 <= p < len(c):
        if (st, c[p]) not in TR: return ('HALT',)
        w, d, s2 = TR[(st, c[p])]
        c[p] = w; p += d; st = s2; n += 1
        if n > 500: return ('LOOP',)
    return ('L' if p < 0 else 'R', st, c)
def visit(u, q, depth=0, rets=None):
    """returns list of (path of calls/returns, exit state, final unit)"""
    res = []
    def rec(c, p, st, path):
        r = go(c, p, st)
        if r[0] in ('HALT', 'LOOP'):
            res.append((path, r[0], name(c))); return
        if r[0] == 'R':
            res.append((path, r[1], name(r[2]))); return
        if len(path) >= 3:
            res.append((path + ['call ' + r[1] + '...'], '?', name(r[2]))); return
        for back in S:
            rec(list(r[2]), 0, back, path + ['%s>%s' % (r[1], back)])
    rec(list(CELLS[u]), len(CELLS[u]) - 1, q, [])
    return res
for q in 'DEFA':
    for u in CELLS:
        out = visit(u, q)
        direct = [o for o in out if not o[0]]
        if direct:
            print('%s on %s: returns right in %s, unit -> %s' % (q, u, direct[0][1], direct[0][2]))
        else:
            calls = sorted(set(o[0][0].split('>')[0] for o in out))
            print('%s on %s: calls left in %s; per return: %s' % (q, u, calls, '; '.join('%s => %s %s' % (o[0][0].split('>')[1], o[1], o[2]) for o in out if len(o[0]) == 1)))
