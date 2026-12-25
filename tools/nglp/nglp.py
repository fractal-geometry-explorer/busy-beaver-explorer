#!/usr/bin/env python3
"""n-gram closed set with a counter found by linear programming.  nglp.decide(tm, n, W, tag, cap)"""
import sys, time, collections
import numpy as np, scipy.sparse as sp, highspy


def parse(s):
    T = {}
    for q, st in enumerate(s.split('_')):
        for a in (0, 1):
            t = st[3*a:3*a+3]
            T[q, a] = None if t[2] in '-Z' or t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2])-65)
    return T


def simulate(T, W):
    """configuration after W steps: dict-free tape with tags; None if it halts"""
    N = 2*W+10 if W < 200000 else 400010
    t, h, s = bytearray(N), N//2, 0
    for _ in range(W):
        x = T[s, t[h] & 1]
        if x is None:
            return None
        t[h] = x[0] | (s+1) << 1
        h += x[1]
        s = x[2]
        if h < 40 or h > N-40:
            return 'far'
    return t, h, s


def closure(T, conf, n, tag, cap):
    t, h, s = conf
    norm = (lambda c: c) if tag else (lambda c: c & 1)
    lo = next(i for i in range(len(t)) if t[i] or i == h)
    hi = next(i for i in range(len(t)-1, -1, -1) if t[i] or i == h)
    cell = lambda i: norm(t[i])
    lg = lambda i: tuple(cell(i-j) for j in range(n))      # nearest first, cells i, i-1, ...
    rg = lambda i: tuple(cell(i+j) for j in range(n))
    Lx, Rx = collections.defaultdict(set), collections.defaultdict(set)   # first n-1 cells -> last cell
    wL, wR = collections.defaultdict(set), collections.defaultdict(set)
    ctx, todo, rows, halts = {}, [], set(), []
    startL = [lg(i) for i in range(lo-1, h)]
    startR = [rg(i) for i in range(h+1, max(hi, h)+2)]
    z = (0,)*n

    def push(c):
        if c not in ctx:
            ctx[c] = len(ctx)
            todo.append(c)

    def add(X, w, g):
        if g[-1] not in X[g[:-1]]:
            X[g[:-1]].add(g[-1])
            todo.extend(w.get(g[:-1], ()))
    for g in startL+[z]:
        add(Lx, wL, g)
    for g in startR+[z]:
        add(Rx, wR, g)
    c0 = (lg(h-1), s, cell(h), rg(h+1))
    push(c0)
    while todo:
        c = todo.pop()
        l, s, a, r = c
        x = T[s, a & 1]
        if x is None:
            halts.append(c)
            continue
        b = x[0] | (s+1) << 1 if tag else x[0]
        if x[1] > 0:
            l2 = (b,)+l[:-1]
            add(Lx, wL, l2)
            wR[r[1:]].add(c)
            for y in list(Rx[r[1:]]):
                d = (l2, x[2], r[0], r[1:]+(y,))
                push(d)
                rows.add((c, d, 1))
        else:
            r2 = (b,)+r[:-1]
            add(Rx, wR, r2)
            wL[l[1:]].add(c)
            for y in list(Lx[l[1:]]):
                d = (l[1:]+(y,), x[2], l[0], r2)
                push(d)
                rows.add((c, d, -1))
        if len(ctx) > cap:
            return None
    return ctx, rows, sorted(set(halts)), Lx, Rx, c0, startL, startR


def behind(X, first):
    """windows on a path from `first` outward"""
    seen, st = {first}, [first]
    while st:
        g = st.pop()
        for y in X.get(g[1:], ()):
            d = g[1:]+(y,)
            if d not in seen:
                seen.add(d)
                st.append(d)
    return seen


def solve(cl, halt, limit=60.):
    ctx, rows, halts, Lx, Rx, c0, SL, SR = cl
    z = (0,)*len(c0[0])
    var, R, lo = {}, [], []
    V = lambda k: var.setdefault(k, len(var))

    def row(items, b):
        R.append(items)
        lo.append(b)
    for c, d, mv in rows:
        it = [(V(('h', d)), 1), (V(('h', c)), -1)]
        if mv > 0:
            it += [(V(('L', d[0])), 1), (V(('R', c[3])), -1)]
        else:
            it += [(V(('R', d[3])), 1), (V(('L', c[0])), -1)]
        row(it, 0)
    for side, X, g0 in (('L', Lx, halt[0]), ('R', Rx, halt[3])):
        B = behind(X, g0)
        for g in B:
            for y in X.get(g[1:], ()):
                d = g[1:]+(y,)          # d is one cell further out than g;  w(d) + p(d) <= p(g)  ,  p = sup of the rest
                row([(V((side, g)), -1), (V(('p', side, d)), -1), (V(('p', side, g)), 1)], 0)
    # p(side,g) >= w(g) + p(side,d): so p(g) bounds the sum of all windows from g outward; p(blank) = 0
    m = collections.Counter()
    for g in SL:
        m['L', g] += 1
    for g in SR:
        m['R', g] += 1
    m['h', c0] += 1
    m['h', halt] -= 1
    m['p', 'L', halt[0]] -= 1
    m['p', 'R', halt[3]] -= 1
    row([(V(k), v) for k, v in m.items() if v], 1)
    I, C, X = [], [], []
    for i, it in enumerate(R):
        for j, v in it:
            I.append(i); C.append(j); X.append(float(v))
    nv = len(var)
    M = sp.csr_matrix((X, (I, C)), shape=(len(R), nv))
    inf = highspy.kHighsInf
    lb, ub = np.full(nv, -inf), np.full(nv, inf)
    for k in (('L', z), ('R', z), ('p', 'L', z), ('p', 'R', z)):
        if k in var:
            lb[var[k]] = ub[var[k]] = 0
    hs = highspy.Highs()
    for k, v in (('output_flag', False), ('time_limit', limit), ('threads', 1)):
        hs.setOptionValue(k, v)
    hs.addVars(nv, lb, ub)
    hs.addRows(len(R), np.array(lo, float), np.full(len(R), inf), M.nnz, M.indptr[:-1].astype(np.int32),
               M.indices.astype(np.int32), M.data)
    hs.run()
    st = hs.modelStatusToString(hs.getModelStatus())
    if st != 'Optimal':
        return st, None
    x = hs.getSolution().col_value
    return st, (var, x)


def decide(s, n, W, tag, cap=20000, limit=60.):
    T = parse(s)
    conf = simulate(T, W)
    if conf is None:
        return 'HALTS', None
    if conf == 'far':
        return 'far', None
    cl = closure(T, conf, n, tag, cap)
    if cl is None:
        return 'cap', None
    if not cl[2]:
        return 'PROVED ngram', (cl, {})
    sols = {}
    for h in cl[2]:
        st, sol = solve(cl, h, limit)
        if sol is None:
            return f'no ({len(cl[0])} ctx, {len(cl[2])} halts, {st})', None
        sols[h] = sol
    return f'PROVED weights ({len(cl[0])} ctx, {len(cl[2])} halts)', (cl, sols)


if __name__ == '__main__':
    t0 = time.time()
    print(decide(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))[0], round(time.time()-t0, 1))
