"""Tiny regex -> minimal DFA over {0,1} for dfa_ctl (prefix-closed use: every live state accepts).
Syntax: 0 1 . (any) ( ) | * + ? ; whitespace ignored."""
import itertools


class NFA:
    def __init__(self):
        self.eps = []; self.tr = []  # tr[s] = list of (c, t)

    def new(self):
        self.eps.append([]); self.tr.append([]); return len(self.eps) - 1


def parse(rx):
    s = [c for c in rx if not c.isspace()]
    pos = [0]
    n = NFA()

    def peek():
        return s[pos[0]] if pos[0] < len(s) else None

    def alt():
        a, b = cat()
        while peek() == '|':
            pos[0] += 1
            c, d = cat()
            x, y = n.new(), n.new()
            n.eps[x] += [a, c]; n.eps[b].append(y); n.eps[d].append(y)
            a, b = x, y
        return a, b

    def cat():
        x = n.new(); a, b = x, x
        while peek() not in (None, '|', ')'):
            c, d = rep()
            n.eps[b].append(c); b = d
        return a, b

    def rep():
        a, b = atom()
        while peek() in ('*', '+', '?'):
            op = s[pos[0]]; pos[0] += 1
            x, y = n.new(), n.new()
            n.eps[x].append(a); n.eps[b].append(y)
            if op in '*?':
                n.eps[x].append(y)
            if op in '*+':
                n.eps[b].append(a)
            a, b = x, y
        return a, b

    def atom():
        c = peek(); pos[0] += 1
        if c == '(':
            a, b = alt()
            assert peek() == ')', rx[:40]
            pos[0] += 1
            return a, b
        x, y = n.new(), n.new()
        if c in '01':
            n.tr[x].append((int(c), y))
        elif c == '.':
            n.tr[x] += [(0, y), (1, y)]
        else:
            raise ValueError("bad char %r at %d" % (c, pos[0]))
        return x, y

    a, b = alt()
    assert pos[0] == len(s), "trailing at %d" % pos[0]
    return n, a, b


def dfa(rx):
    """Minimal DFA of the prefix closure of rx; returns (delta, start) with delta[s] = [t0, t1], -1 = dead."""
    n, a, b = parse(rx)
    # co-reachable to accept: states from which b is reachable
    rev = [[] for _ in n.eps]
    for s_ in range(len(n.eps)):
        for t in n.eps[s_]:
            rev[t].append(s_)
        for c, t in n.tr[s_]:
            rev[t].append(s_)
    live = {b}; st = [b]
    while st:
        x = st.pop()
        for y in rev[x]:
            if y not in live:
                live.add(y); st.append(y)

    def clo(S):
        S = set(S); st = list(S)
        while st:
            x = st.pop()
            for y in n.eps[x]:
                if y not in S:
                    S.add(y); st.append(y)
        return frozenset(x for x in S if x in live)

    start = clo([a]); idx = {start: 0}; Q = [start]; D = []
    i = 0
    while i < len(Q):
        S = Q[i]; row = []
        for c in (0, 1):
            T = clo([t for x in S for cc, t in n.tr[x] if cc == c])
            if not T:
                row.append(-1)
            else:
                if T not in idx:
                    idx[T] = len(Q); Q.append(T)
                row.append(idx[T])
        D.append(row); i += 1
    return minimize(D, 0)


def minimize(D, start):
    n = len(D)
    part = [0] * n
    while True:
        sig = {}
        new = []
        for s_ in range(n):
            k = (part[s_], tuple(part[t] if t >= 0 else -1 for t in D[s_]))
            new.append(sig.setdefault(k, len(sig)))
        if len(sig) == len(set(part)):
            break
        part = new
    m = len(set(part))
    # renumber so start is 0, BFS order
    order = {part[start]: 0}; q = [start]; reps = {part[start]: start}
    for s_ in range(n):
        reps.setdefault(part[s_], s_)
    j = 0
    while j < len(q):
        x = q[j]; j += 1
        for t in D[x]:
            if t >= 0 and part[t] not in order:
                order[part[t]] = len(order); q.append(t)
    out = [None] * len(order)
    for p, k in order.items():
        r = reps[p]
        out[k] = [order[part[t]] if t >= 0 else -1 for t in D[r]]
    return out, 0


def run(D, s, bits):
    for c in bits:
        s = D[s][c]
        if s < 0:
            return -1
    return s


def write(D, fn):
    with open(fn, "w") as f:
        f.write("%d 0\n" % len(D))
        for r in D:
            f.write("%d %d\n" % (r[0], r[1]))
