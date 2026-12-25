"""stage32.py: the numbers in lean/Ladder.lean, and the length condition along the three runs.

    python3 py/stage32.py rungs [N]     print the theorems of the first N rungs (default 6) of lean/Ladder.lean
    python3 py/stage32.py safe [N]      the runs from blank tape (states A, B, D): the first knee from which the condition
                                        Graph.Safe holds, and the condition on N stages (default 30000), by the map

A knee is the head in C on the 1 in front of m blocks 001 (read leftwards) and the left end, with the word X right of it.
The words X of the runs are the branch rungs of ladder32.py: X_0 = 1, X_1 = 1011, X_i = 10 (111)^k 11011.  From X_i an even m goes
to an earlier rung and an odd m to X_(i+1); see lean/Stage.lean.  Visits are followed on a tape with blocks forever to
the left, so what is printed holds for every number of blocks beyond those used; Lean checks each of them again.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
MACHINE = '1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---'
T = [[None if MACHINE[7 * i + 3 * b + 2] == '-' else
      (int(MACHINE[7 * i + 3 * b]), 1 if MACHINE[7 * i + 3 * b + 1] == 'R' else -1, ord(MACHINE[7 * i + 3 * b + 2]) - 65)
      for b in (0, 1)] for i in range(6)]


def visit(Y):
    """The visit to the word Y (a list): (is it a conversion, steps, blank cells used, blocks used, blocks left, new word), or None
    if the machine halts.  A visit ends when the head goes left in C onto a block it has not been on, or, for a conversion, stands
    in C on a 1 with only whole blocks left of it."""
    room = 3 * (len(Y) + 20)
    t = [1, 0, 0] * room + list(Y) + [0] * (3 * len(Y) + 60)
    base = lo = p = 3 * room; s = 3; n = 0; hi = base + len(Y)
    while True:
        cut = lo - (lo - base) % 3                      # the blocks left of cut are untouched
        if s == 2:
            if p < lo and (base - 1 - p) % 3 == 0:
                return False, n, hi - base - len(Y), (base - 1 - p) // 3, 0, t[p + 1:hi]
            if t[p] and p >= cut and (p - cut) % 3 == 0 and all(t[x] == ((x - cut) % 3 == 0) for x in range(cut, p)):
                return True, n, hi - base - len(Y), (base - cut) // 3, (p - cut) // 3, t[p + 1:hi]
        lo = min(lo, p); hi = max(hi, p + 1)
        q = T[s][t[p]]
        if q is None:
            return None
        t[p] = q[0]; p += q[1]; s = q[2]; n += 1


def trim(w):
    w = list(w)
    while w and not w[-1]:
        w.pop()
    return w


def climb(X, j):
    """The visits from 0 1^j X to the next conversion: rows (steps, blanks, blocks used) and the word there."""
    Y = [0] + [1] * j + X; rows = []; tot = []
    while True:
        v = visit(Y)
        if v is None:
            return None
        conv, n, p, c, d, Z = v
        rows.append((n, p, c)); tot.append((c + 1, d + 1))
        if conv:
            K = 3
            for c, d in reversed(tot):
                K = max(c, K + c - d)
            return rows, trim(Z), K, sum(d for _, d in tot), sum(c for c, _ in tot)
        Y = [0] + trim(Z)


def lst(X):
    return '[%s]' % ', '.join('true' if x else 'false' for x in X)


def word(X):
    """X as a Lean term: the general rung has the form 1 0 (111)^k 1 1 0 1 1"""
    s = ''.join(map(str, X))
    if len(X) > 7 and s == '10' + '1' * (len(X) - 7) + '11011':
        return 'rungW %d' % ((len(X) - 7) // 3)
    return lst(X)


def graph(count):
    X = [[1]]; out = []
    for i in range(count):
        row = []
        for j in (1, 2):
            r = climb(X[i], j)
            if r is None:
                raise SystemExit('halt on rung %d, j = %d' % (i, j))
            rows, Z, K, g, l = r
            if Z not in X:
                X.append(Z)
            row.append((X.index(Z), rows, K, g, l))
        out.append(row)
    return X, out


def rungs(count):
    X, G = graph(count)
    for i, row in enumerate(G):
        for j, (to, rows, K, g, l) in zip((1, 2), row):
            cost = sum(r[0] for r in rows)
            print('theorem %s%d : Climb (after %d (%s)) (app (%s) blank) %d %d %d :=\n  chain_ok (rows := %s)\n    (by %s)\n' % (
                'drop' if j == 1 else 'up', i, j, word(X[i]), word(X[to]), K, g, l,
                '[%s]' % ', '.join('(%d, %d, %d)' % r for r in rows), 'decide +kernel' if cost < 60000 else 'native_decide'))


def nodes(count):
    """The first `count` words in the numbers of ladder32.py: for word i the pairs (next word, K, constant) for even and odd m, with
    m' = (3m + 3 - j)/2 + constant.  K as proved in Lean for words 0 to 5; beyond, 3 - constant + 50 (a margin: K exceeds
    3 - constant by at most 3 on words 0 to 5)."""
    from ladder32 import Ladder
    L = Ladder(900); branch = []; i = 0; out = []
    while len(branch) < count + 1:
        L.need(i)
        if L.rule[i][0] == 'branch':
            branch.append(i)
        i += 1

    def settle(r, c):               # forced rungs in between belong to the same stage
        while L.rule[r][0] == 'forced':
            c += L.rule[r][1]; r += 1
        return branch.index(r), c
    for b in branch[:count]:
        _, d, a0, b0 = L.rule[b]
        out.append([settle(d, (a0 - 2) // 2), settle(b + 1, (b0 - 1) // 2)])
    _, G = graph(6)
    res = []
    for i, row in enumerate(out):
        r2 = []
        for j, (to, c) in enumerate(row):
            if i < 6:
                t, _, K, g, l = G[i][j]
                assert (t, g - l) == (to, c), (i, j)
            else:
                K = max(3, 3 - c) + 50
            r2.append((to, K, c))
        res.append(r2)
    return res


def orbit(N, i, m, count):
    """Follow the map; (stages done, highest word, least ratio of the main block to the needed length with its stage, m)"""
    top = i; low = (10 ** 9, 1, -1)
    for k in range(count):
        to, K, c = N[i][m % 2]
        n = (3 * m + 2 - m % 2) // 2
        if m < 3 or n < K:
            return k, top, low, m
        if n * low[1] < low[0] * K:
            low = (n, K, k)
        i, m = to, n + c; top = max(top, i)
    return count, top, low, m


def starts(limit=3 * 10 ** 6):
    """For each start state the first knee on a word 0..5 from which the condition holds for 2000 stages"""
    N = nodes(24); X, _ = graph(6); found = {}
    for q in 'ABD':
        t = [0] * 12000; p = 6000; s = ord(q) - 65; lo = hi = p
        for n in range(limit):
            if s == 2 and t[p]:
                w = trim(t[p + 1:hi + 1])
                if w in X:
                    left = ''.join(map(str, t[lo - 1:p][::-1])).rstrip('0')      # read leftwards
                    m = 0
                    while left.startswith('001'):
                        left = left[3:]; m += 1
                    if left in ('', '01') and orbit(N, X.index(w), m, 2000)[0] == 2000:
                        found[q] = (n, X.index(w), m, left == '01'); break
            r = T[s][t[p]]
            t[p] = r[0]; p += r[1]; s = r[2]; lo = min(lo, p); hi = max(hi, p)
    return N, found


def safe(count):
    N, F = starts()
    for q, (n, i, m, t) in F.items():
        done, top, low, last = orbit(N, i, m, count)
        print('start %s: after %d steps word %d, m = %d, left end %s; condition holds at %d of %d stages, m has %d digits at the end, '
              'highest word %d, least blocks / needed %.2f (stage %d)' % (q, n, i, m, str(t).lower(), done, count, len(str(last)), top, low[0] / low[1], low[2]))


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[:1] == ['rungs']:
        rungs(int(a[1]) if len(a) > 1 else 6)
    elif a[:1] == ['safe']:
        safe(int(a[1]) if len(a) > 1 else 30000)
    else:
        sys.exit(__doc__)
