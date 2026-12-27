#!/usr/bin/env python3
"""Reading any old tape of tokens is a finite machine, and it at least keeps the digits (27 December 2026).

After an overflow the old tape is a row of converted groups. Let it be any row of the tokens W w a d f P F (2.2, 2.3,
2.5, 4.3, 3.5, 3.3, 3.6), nothing assumed about their order or runs. What a pass reads depends only on

- the 01's left in front of the unread cells, and the unread cells of a token that is half read;
- whether the front group is p.1, and p (as in lean/ReadCert.lean).

`build` follows every choice of the next tokens and finds finitely many states. An edge knows the tokens it uses up
and the groups it writes, so a linear bound on (written) - (used up), for every old tape at once, is the question
whether the graph has a cycle of negative weight. `least` answers it exactly (Bellman-Ford) and gives the least value
over all paths. D is the digit count of race_cert.py.

    python3 read_graph.py graph     # the states and the bounds (exact)
    python3 read_graph.py check     # the digit bound on 600 random old tapes, read by the pass of epoch_jump.py
    python3 read_graph.py size      # the bound of lean/Grow.lean on 1,500 random old tapes
    python3 read_graph.py laws      # the bounds of lean/Runs.lean and lean/Laws.lean on 1,500 random old tapes
    python3 read_graph.py orbits N  # N s: random old tapes cut to 16 tokens each epoch, overflows with tape left over
"""
import collections, random, sys, time
from epoch_jump import GRP, Old, TOK, after_overflow, cvw, epoch, push, show, used_up
from race_cert import CL, D

TOKENS = 'W w a d f P F'.split()
DIG = dict(zip(TOKENS, (0, 0, 1, 1, 1, 0, 1))); PP = dict(zip(TOKENS, (0, 0, 0, 0, 0, 1, 1)))
START = (0, (0, 0, 1, 0), 1)                 # after the first pass of an epoch: groups 1.2, tape 00010 and the old groups


def reads(p, q, buf, names):
    """Every reading from the open group p.q: (groups nearest first, 01's left, cells left, names used up)."""
    out = []; todo = [(p, q, 0, (), buf, ())]
    while todo:
        p, q, i, acc, b, used = todo.pop()
        if len(b) < i + 4:
            todo += [(p, q, i, acc, b + tuple(c for t in n for c in cvw(*GRP[t])), used + (n,)) for n in names]
            continue
        t = b[i:i + 4]
        if t[:2] == (1, 0):
            todo.append((p, q + 1, i + 2, acc, b, used))
        elif t == (0, 1, 0, 0):
            todo.append((p + 2, 0, i + 4, acc, b, used) if q == 0 else (2, 0, i + 4, ((p, q),) + acc, b, used))
        elif t == (0, 0, 1, 0):
            todo.append((p + 2, 0, i + 4, acc, b, used) if q == 0 else (p + 3, 0, i + 4, acc, b, used) if q == 1 else
                        (3, 0, i + 4, ((p, q - 1),) + acc, b, used))
        else:
            assert t == (0, 1, 0, 1)
            out.append((acc, p, b[i + 4:], used) if q == 0 else (((p, q),) + acc, 0, b[i + 4:], used))
    return out


def build(names):
    """state -> edges (names used up, groups written without a front p.1, a 2.1 taken back, next state)."""
    graph = {}; todo = [START]
    while todo:
        s = todo.pop()
        if s in graph:
            continue
        p0, rem, fr = s; graph[s] = []
        for P, Q in {0: [(2, 0), (3, 2)], 1: [(2, 0)]}.get(fr, [(fr + 1, 2)]):
            for acc, p1, left, used in reads(P, Q, (1, 0) * p0 + rem, names):
                assert all(CL(*g) for g in acc)
                f = 0 if not acc else acc[0][0] if acc[0][1] == 1 else 1
                t = (p1, left, f); graph[s].append((used, acc[1:] if f > 1 else acc, fr == 0 and P == 3, t)); todo.append(t)
    return graph


def written(e): return sum(D(*g) for g in e[1]) - e[2]


def least(graph, weight):
    """The least total weight of a path from START, or None if a cycle has negative weight."""
    d = {START: 0}
    for _ in range(len(graph) + 1):
        done = True
        for s in list(d):
            for e in graph[s]:
                v = d[s] + weight(e)
                if v < d.get(e[3], 1 << 30):
                    d[e[3]] = v; done = False
        if done:
            return min(d.values())
    return None


def tok(e, val): return sum(val[t] for n in e[0] for t in n)


def graph_report():
    g = build(TOKENS)
    print('any old tape: %d states, %d edges' % (len(g), sum(map(len, g.values()))))
    a = least(g, lambda e: written(e) - tok(e, DIG)); print('  digits written - digits read >= %s' % a)
    b = least(g, lambda e: written(e) - tok(e, DIG) - tok(e, PP))
    print('  digits written - digits read - P and F read: %s' % ('not bounded below' if b is None else '>= %s' % b))
    h = build(['W', 'w', 'P'] + [t + 'W' for t in 'adfF'])
    c = least(h, lambda e: written(e) - 2 * tok(e, DIG))
    print('at least one W after every digit: %d states\n  digits written - 2 * digits read >= %s' % (len(h), c))
    return (a, b, c) == (-2, None, -4)


def size(g):
    """Digits, and one more if the group holds a 3.3 (`cp` in lean/Grow.lean)."""
    p, q = g; e = p + 1 if q == 1 else p + q - 4
    return 0 if p == 1 else e // 3 + (e % 3 == 2 and q != 1)


def clusters(gs):
    """(a) clusters that end before a W, (b) those of them that end in P or F, (c) a's and d's inside clusters."""
    a = b = c = 0; last = 'W'
    for p, q, n in reversed([g for g in gs if g[0] > 1]):
        t = TOK.get((p, q), '?')
        if t == 'W':
            a += last != 'W'; b += last in 'PF'
        elif t in 'ad':
            c += n - (last == 'W')
        last = t
    return a, b, c


def size_check():
    """lean/Grow.lean on random tapes: when the tokens are used up, size of the groups >= size + a - 2 b - c - 2."""
    rnd = random.Random(28); n = low = 0; least = 99
    for _ in range(1500):
        w = rand_word(rnd, [], rnd.randint(4, 12)); a, b, c = clusters(w)
        need = sum(size(g[:2]) * g[2] for g in w) + a - 2 * b - c - 2
        gs, y = after_overflow(w, Old([], [])); left = []

        def trace(k, g, u):
            if g and len(g) > 1 and not u.runs and not left:
                left.append(sum(size(x[:2]) * x[2] for x in g))
        epoch(gs, y, trace)
        if left:
            n += 1; low += left[0] < need; least = min(least, left[0] - need)
    print('random old tapes: %d read to the end, %d below the bound, closest %d above it' % (n, low, least))
    return low == 0


def up(gs):
    """The upper potential of lean/Runs.lean (`up`), for groups nearest first with the far group last."""
    x = 4 - gs[-1][1]
    for p, q, n in reversed(gs[:-1]):
        e = p + 1 if q == 1 else p + q - 4
        c = e // 3 + (e % 3 != 0 if q == 1 else e % 3 == 2)
        b = (1 << (q - 1) // 3) - 1 if q > 1 else 2
        for _ in range(n if c or b else 0):
            x = (x << c) + b
    return x


def laws_check():
    """lean/Runs.lean and lean/Laws.lean on random tapes: every run of W's, and digits, size and 3.3's once all is read."""
    rnd = random.Random(29); runs = low = tapes = tight = 0; least = [99] * 3

    def count(gs):                                # digits, size, 3.3's (with p.1, p >= 3)
        gs = [g for g in gs if g[0] > 1]
        d = sum((p + 1 if q == 1 else p + q - 4) // 3 * n for p, q, n in gs); s = sum(size(g[:2]) * g[2] for g in gs)
        return d, s, s - d + sum(n for p, q, n in gs if q == 1 and p > 2)
    for _ in range(1500):
        w = rand_word(rnd, [], rnd.randint(3, 11)); d, s, t = count(w)
        good = bad = pa = cr = inner = 0; l = 0   # l: 0 two W's before, 1 one W, 2 another token, 3 a 3.3
        for p, q, n in w[-2::-1]:
            for _ in range(min(n, 3)):
                if (p, q) == (2, 2):
                    good += l == 2; bad += l == 3; l = 1 if l > 1 else 0
                else:
                    ad = (p, q) in ((2, 5), (4, 3)); pa += ad and l == 3; inner += ad and l > 1; cr += l > 0
                    l = 3 if (p, q) == (3, 3) else 2
        gs, y = after_overflow(w, Old([], [])); ends = []

        def trace(k, g, u):
            nonlocal runs, low, tight
            if not g or g[-1][0] != 1:
                return
            for i, (p, q, n) in enumerate(g[:-1]):
                if (p, q) == (2, 2):
                    L = g[i + 1:]; top = 5 << (sum(size(x[:2]) * x[2] for x in L if x[0] > 1) + inner + 1)
                    runs += 1; low += n + up(L) + 2 > top; tight = max(tight, 5 * n / (top >> inner + 1))
            if not u.runs:
                ends.append(count(g))
        epoch(gs, y, trace)
        if ends:
            tapes += 1
            for d1, s1, t1 in ends:
                gap = d1 - d - good, s1 - (s + good - bad - pa - 2), t - bad + cr + 2 - t1
                least = [min(a, b) for a, b in zip(least, gap)]
    print('%d runs of W looked at, %d above the bound, longest %.2f * 2^size' % (runs, low, tight))
    print('%d random old tapes read to the end; closest to the bound for digits, size, 3.3s: %s' % (tapes, least))
    return low == 0 and min(least) >= 0


def rand_word(rnd, head, n):
    far = [(1, 4, 1)] + head; dg = 2
    for _ in range(n):
        t = rnd.choice(TOKENS[1:]); dg += DIG[t] + PP[t]; push(far, GRP[t] + (1,))
        push(far, (2, 2, rnd.choice([0, 0, 1, 2, rnd.randint(0, 1 << dg)])))
    push(far, (2, 2, rnd.randint(4, 4 << dg)))
    return far[::-1]


def check():
    """At every pass of the reading: digits of the groups >= least digits still possible for the tokens used up."""
    rnd = random.Random(27); n = low = 0
    for _ in range(600):
        w = rand_word(rnd, [], rnd.randint(4, 12)); total = sum(D(p, q) * k for p, q, k in w[:-1])
        gs, y = after_overflow(w, Old([], []))

        def trace(k, g, u):
            nonlocal n, low
            if g and g[-1][0] == 1:
                left = sum(D(p, q) * m for p, q, m in u.runs if p != 'raw')
                n += 1; low += sum(D(p, q) * m for p, q, m in g[:-1]) < total - left - 4
        epoch(gs, y, trace)
    print('random old tapes: %d frames looked at, %d with fewer digits than the bound' % (n, low))
    return low == 0


def cut(gs, n):
    """The word up to its n-th token besides W, with the run after it."""
    out = []; c = 0
    for p, q, m in reversed(gs):
        if (p, q) != (2, 2):
            if c >= n:
                break
            m = min(m, n - c); c += m
        out.append((p, q, m))
    return out[::-1]


def orbits(sec):
    rnd = random.Random(1); t0 = time.time(); seen = collections.Counter(); left = collections.Counter(); heads = collections.Counter()
    while time.time() - t0 < sec:
        w = rand_word(rnd, [rnd.choice([(2, 6, 1), (2, 5, 1), (4, 3, 1)])], rnd.randint(5, 14))
        for e in range(1, 13):
            gs, y = after_overflow(w, Old([], [])); _, gs, y = epoch(gs, y); seen[e] += 1
            if not used_up(y):
                left[e] += 1; break
            w = cut(gs, 16)
            if e >= 4:
                heads[' '.join(show(w).split()[:4])[:12]] += 1
    print('epoch: tapes, not used up at the overflow: ' + ', '.join('%d: %d, %d' % (e, seen[e], left[e]) for e in sorted(seen)))
    print('first groups of the words from epoch 4 on:', dict(heads))
    return all(left[e] == 0 for e in range(4, 13))


if __name__ == '__main__':
    a = sys.argv[1:] or ['check']
    good = graph_report() if a[0] == 'graph' else size_check() if a[0] == 'size' else laws_check() if a[0] == 'laws' else \
        orbits(float(a[1])) if a[0] == 'orbits' else check()
    print('OK' if good else 'FAILED'); sys.exit(0 if good else 1)
