"""Two neighbouring units far apart: which kinds, at which distance mod 4, can the head leave behind again and again?
Every start (two units of the list, any even gap class, head on the left) and every phase of every arrival, from both sides,
is followed; a gap enters only mod 4.  Prints the smallest closed sets, how soon a start falls into one, and the table of gaps.
usage: python3 neighbours.py left_units.txt [rows.txt]     (rows.txt: rows of the run, made by rowtokens.py; checked against the table)"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import depth
ONE = bytes([1, 1, 1])
def unit(s):
    """cells -> clusters and gaps, as in macro.py: 10 or more alternating cells split a unit"""
    z = len(s) - len(s.rstrip('0')); k = len(s) - 3 - z
    return ((ONE, bytes(z)), (k,)) if s.startswith('111') and k >= 10 else ((bytes(map(int, s)),), ())
def name(u):
    """a unit of the list, with its length, or None"""
    c, g = u[0], u[1]; s = ''.join(map(str, c[0])) if c else ''
    for y, d in zip(g, c[1:]):
        for _ in range(y): s += str(1 - int(s[-1]))
        s += ''.join(map(str, d))
    return s
def moves(p):
    """p = (a, b, place of the head: 0 left, 1 between, 2 right; phase of a head travelling right between them)"""
    a, b, h, e = p; out = []
    if h == 0:
        for ph in range(4):
            r = depth.unit_step(a, ph)
            if r: out.append((r[0], b, 0, None) if r[1] is None else (r[0], b, 1, r[1]))
    elif h == 1:
        r = depth.unit_step(b, e)
        if r:
            if r[1] is not None: out.append((a, r[0], 2, None))
            else:
                q = depth.unit_step(a, None); out.append((q[0], r[0], 0, None) if q[1] is None else (q[0], r[0], 1, q[1]))
    else:
        r = depth.unit_step(b, None)
        if r[1] is not None: out.append((a, r[0], 2, None))
        else:
            q = depth.unit_step(a, None); out.append((q[0], r[0], 0, None) if q[1] is None else (q[0], r[0], 1, q[1]))
    return out
if __name__ == '__main__':
    us = [l.split()[0] for l in open(sys.argv[1])]; starts = {}
    for a in us:
        for b in us:
            for gap in range(4):                                        # number of cells between them, mod 4
                if (int(a[-1]) + gap) % 2 == int(b[0]): continue         # alternating cells must fit
                x = (len(a) + gap) % 4
                for s in range(4): starts[(a, gap, b, s)] = (unit(a) + ('L', s), unit(b) + ('L', (s + x) % 4), 0, None)
    ids = {}; V = []; E = []
    def node(p):
        if p not in ids: ids[p] = len(V); V.append(p)
        return ids[p]
    for p in starts.values(): node(p)
    i = 0
    while i < len(V): E.append([node(q) for q in moves(V[i])]); i += 1
    # strongly connected components (Tarjan, no recursion)
    n = len(V); low = [0] * n; num = [0] * n; comp = [-1] * n; st = []; t = 0; k = 0
    for r in range(n):
        if num[r]: continue
        work = [(r, 0)]
        while work:
            v, j = work.pop()
            if not num[v]: t += 1; num[v] = low[v] = t; st.append(v)
            for j in range(j, len(E[v])):
                w = E[v][j]
                if not num[w]: work.append((v, j)); work.append((w, 0)); break
                if comp[w] < 0: low[v] = min(low[v], low[w])
            else:
                if low[v] == num[v]:
                    while True:
                        w = st.pop(); comp[w] = k
                        if w == v: break
                    k += 1
                if work: u = work[-1][0]; low[u] = min(low[u], low[v])
    last = set(range(k))
    for v in range(n):
        for w in E[v]:
            if comp[w] != comp[v]: last.discard(comp[v])
    inside = [comp[v] in last for v in range(n)]
    # components come out in reverse topological order: longest way outside, if there is no cycle there
    size = [0] * k
    for v in range(n): size[comp[v]] += 1
    cyc = sum(1 for v in range(n) if not inside[v] and (size[comp[v]] > 1 or v in E[v]))
    print('starts', len(starts), 'states', n, 'closed sets', len(last), 'sizes', sorted(size[c] for c in last), '; states on cycles outside them', cyc)
    # how often the head can travel right between the two units before the pair is inside a closed set
    mix = [c for c in range(k) if c not in last and size[c] > 1 and len({V[v][2] == 1 for v in range(n) if comp[v] == c}) == 2]
    if not mix:                                                         # components come out in reverse topological order
        best = [0] * k
        for v in sorted((v for v in range(n) if not inside[v]), key=lambda v: comp[v]):
            c = comp[v]; best[c] = max([best[c]] + [(size[c] == 1 and V[v][2] == 1) + best[comp[w]] for w in E[v] if comp[w] != c and not inside[w]] + [int(size[c] == 1 and V[v][2] == 1)])
        print('on such a cycle the head never comes between the units; before a closed set is reached it travels right between them at most %d times' % max(best))
    else: print('cycles outside on which the head comes between the units:', len(mix))
    good = {}
    lu = set(us)
    for v in range(n):
        a, b, h, e = V[v]
        if inside[v] and h == 0 and name(a) in lu and name(b) in lu: good.setdefault((name(a), name(b)), set()).add((b[3] - a[3] - len(name(a))) % 4)
    print('settled neighbours: %d of %d' % (sum(map(len, good.values())), len({s[:3] for s in starts})))
    U = sorted({a for a, b in good}, key=lambda s: (len(s), s)); print('gap mod 4 (row: left unit, column: right unit; * both 0 and 2)')
    for a in U: print(a.rjust(24), ' '.join('-' if (a, b) not in good else '*' if len(good[a, b]) > 1 else str(min(good[a, b])) for b in U))
    if len(sys.argv) > 2:
        m = bad = 0
        for l in open(sys.argv[2]):
            r = l.split()
            for i in range(1, len(r) - 3):
                if r[i] in lu and r[i + 2] in lu: m += 1; bad += (int(r[i + 1][1]) - 2) % 4 not in good.get((r[i], r[i + 2]), ())
        print('neighbours in the rows of the run: %d, outside the table: %d' % (m, bad))
