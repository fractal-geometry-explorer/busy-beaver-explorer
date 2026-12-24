#!/usr/bin/env python3
"""Is there a weighted count of the whole tape that no pass ever lowers?

Wanted: Phi = (tail copies) - (sum over the region of c(window of J runs)), where every cyclic word of windows
weighs >= 0 and Phi never drops over a pass. With that the tail would be at least Phi minus a constant.
Every run carries a tag: the head state (state, pending, used) with which the last pass read the cell run it was
written from; with DEPTH 2 also that part of the tag of the run read there. Each pass gives one linear
inequality, so the question on a finite set of passes is a linear program (needs numpy, scipy, highspy).

    python3 weights.py J DEPTH TICKS NSPLICE SEED [TIMELIMIT]

Passes used: the real run up to TICKS ticks, and NSPLICE tapes, each a random walk of 120 runs in the graph of
the 4-run windows of the real run, followed by 200 tail copies and run for 60 ticks.
'Infeasible' is a proof-free but solid no for this J and DEPTH; 'Optimal' only says that these passes allow it.
"""
import collections, random, sys


class Tape:
    """tagged runs: val + 32*tag; tail runs (1) carry no tag"""
    def __init__(self, depth):
        self.depth, self.tag, self.cur = depth, {}, {}

    def one_pass(self, t, real=False):
        """pass from the rightmost empty run; returns (tape, first changed index bound, is_tick), None or 'halt'"""
        j = len(t)-1
        while j >= 0 and t[j] & 31:
            j -= 1
        if j < 1 and not real:          # a spliced tape has no left end of its own
            return None
        b = max(0, j-40)
        out, rest, st, p, e, i = t[b:max(0, j-1)], t[j+1:], 'B', (t[j-1] & 31)+2 if j > 0 else 2, 0, 0
        n = len(rest)
        R = [x & 31 for x in rest]
        at = lambda q: R[q] if q < n else 0

        def emit(v):
            if v == 1:
                out.append(1)
                return
            key = (cur, old)
            if key not in self.tag:
                self.cur[len(self.tag)] = cur
                self.tag[key] = len(self.tag)
            out.append(v | self.tag[key] << 5)
        while True:
            cur = (st, p if p < 13 else 13+p % 3, e)
            old = self.cur.get(rest[i] >> 5, 0) if self.depth > 1 and i < n and R[i] != 1 else 0
            k = at(i)-e
            i, e = i+1, 0
            while True:
                if st == 'B':
                    while k >= 3:
                        emit(p+2); p = 0; k -= 3
                    if k == 0:
                        if p == 0:
                            p = (out.pop() & 31)+2
                            break
                        emit(p)
                        return t[:b]+out+rest[i:], b, i >= n
                    if k == 1:
                        emit(p); p = 1
                        break
                    if at(i) >= 1:
                        p += 4; e = 1
                        break
                    if at(i+1) < 1:
                        return 'halt'
                    emit(p+2); p = 2; i += 1; st = 'F'; e = 1
                    break
                if k >= 1:
                    emit(p); p = 0; k -= 1; st = 'B'
                    continue
                if at(i) >= 1:
                    p += 2; e = 1; st = 'B'
                    break
                if at(i+1) < 1:
                    return 'halt'
                emit(p); p = 2; i += 1; e = 1
                break


def region_end(t):
    m = len(t)
    while m and t[m-1] == 1:
        m -= 1
    return m


def main(J, depth, ticks, nsplice, seed, limit):
    import numpy as np, scipy.sparse as sp, highspy
    random.seed(seed)
    T = Tape(depth)
    rows, S = set(), set()

    def record(t, new, b):
        m0, m1 = region_end(t), region_end(new)
        a = max(0, b-J+1)
        w = lambda s: collections.Counter(tuple(s[i:i+J]) for i in range(len(s)-J+1))
        c0, c1 = w(t[a:m0]), w(new[a:m1])
        S.update(c0); S.update(c1)
        rows.add(((len(new)-m1)-(len(t)-m0),
                  tuple(sorted((x, c1[x]-c0[x]) for x in c0.keys() | c1.keys() if c0[x] != c1[x]))))
    # run list of the machine after 4 ticks (rsim 4 dump 4)
    t, tick, W = START[:], 4, collections.defaultdict(set)
    while tick < ticks:
        new, b, tk = T.one_pass(t, True)
        if tick >= 600:
            record(t, new, b)
        if 1400 < tick < 4600:
            m = region_end(new)
            for i in range(max(0, b-4), m-3):
                W[tuple(new[i:i+3])].add(new[i+3])
        t, tick = new, tick+tk
    real = len(rows)
    changed = True
    while changed:
        changed = False
        for k in list(W):
            W[k] = {x for x in W[k] if k[1:]+(x,) in W}
            if not W[k]:
                del W[k]; changed = True
    keys, halts, low = sorted(W), 0, 0
    for _ in range(nsplice):
        w = list(random.choice(keys))
        while len(w) < 120:
            w.append(random.choice(sorted(W[tuple(w[-3:])])))
        t, tick, npass = w+[1]*200, 0, 0
        while tick < 60 and npass < 600:
            z = T.one_pass(t)
            if z is None:
                break
            if z == 'halt':
                halts += 1
                break
            record(t, z[0], z[1])
            t, tick, npass = z[0], tick+z[2], npass+1
            low = min(low, len(t)-region_end(t)-200)
    var = {}
    V = lambda k: var.setdefault(k, len(var))
    I, C, X, lo = [], [], [], []
    for dn, d in rows:
        for x, v in d:
            I.append(len(lo)); C.append(V(x)); X.append(-float(v))
        lo.append(-dn)
    for x in S:
        I.append(len(lo)); C.append(V(x)); X.append(1.)
        if x[:-1] != x[1:]:
            I += [len(lo)]*2; C += [V(('p', x[:-1])), V(('p', x[1:]))]; X += [1., -1.]
        lo.append(0)
    M = sp.csr_matrix((X, (I, C)), shape=(len(lo), len(var)))
    n, inf, h = len(var), highspy.kHighsInf, highspy.Highs()
    for k, v in (('output_flag', False), ('solver', 'ipm'), ('run_crossover', 'off'), ('time_limit', limit)):
        h.setOptionValue(k, v)
    h.addVars(n, np.full(n, -inf), np.full(n, inf))
    h.addRows(len(lo), np.array(lo, float), np.full(len(lo), inf), M.nnz, M.indptr[:-1].astype(np.int32),
              M.indices.astype(np.int32), M.data)
    h.run()
    print(f'J {J} depth {depth}: {real} real + {len(rows)-real} spliced inequalities, {len(S)} windows, '
          f'halts {halts}, lowest tail change {low}:', h.modelStatusToString(h.getModelStatus()))


START = [4, 2, 0]
if __name__ == '__main__':
    a = sys.argv
    main(int(a[1]), int(a[2]), int(a[3]), int(a[4]), int(a[5]), float(a[6]) if len(a) > 6 else 300.)
