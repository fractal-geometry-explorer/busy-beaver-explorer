"""Multi-track automata over base-k digits, most significant digit first.

A `DFA` reads the base-k digits of a tuple of natural numbers in parallel, most significant first, all padded with
leading zeros to one length.  Every DFA here is complete, deterministic and *zero-closed*: it accepts a word w iff
it accepts 0w (the all-zero letter in front), so it defines a set of tuples of naturals.  Variables are kept in
sorted name order; a letter is the mixed-radix number of its digits with the first variable most significant.

This is the core of the decision procedure for first-order logic over (N, +, <, automatic sequences)
(Buchi, Bruyere; the method of Walnut).  Boolean connectives are products and complements, an existential
quantifier is a projection followed by the subset construction.
"""
from collections import deque
from itertools import product as _iproduct


LIMIT = 2000000         # refuse to build an automaton with more states than this (set autoseq.dfa.LIMIT to change)


STATS = {"raw_peak": 0}  # largest automaton built before minimization


class TooBig(RuntimeError):
    """An intermediate automaton passed dfa.LIMIT states."""


class DFA:
    __slots__ = ("k", "vars", "delta", "acc", "init")

    def __init__(self, k, vars, delta, acc, init=0):
        self.k = k
        self.vars = tuple(vars)
        self.delta = delta          # delta[state][letter] -> state
        self.acc = acc              # list of bool
        self.init = init

    # ---- basics -------------------------------------------------------------------------------------------------
    @property
    def n(self):
        return len(self.delta)

    def __repr__(self):
        return "DFA(k=%d, vars=%s, states=%d)" % (self.k, list(self.vars), self.n)

    def letter(self, digits):
        l = 0
        for d in digits:
            l = l * self.k + d
        return l

    def accepts(self, *vals, **named):
        """Is the tuple accepted?  Values in variable order, or by name."""
        if named:
            vals = tuple(named[v] for v in self.vars)
        if len(vals) != len(self.vars):
            raise ValueError("expected values for %s" % (self.vars,))
        k = self.k
        digs = []
        for v in vals:
            d = []
            while v:
                d.append(v % k)
                v //= k
            digs.append(d)
        L = max([len(d) for d in digs], default=0)
        s = self.init
        for pos in range(L - 1, -1, -1):
            l = 0
            for d in digs:
                l = l * k + (d[pos] if pos < len(d) else 0)
            s = self.delta[s][l]
        return self.acc[s]

    def truth(self):
        """Truth value of a sentence (no free variables)."""
        if self.vars:
            raise ValueError("free variables left: %s" % (self.vars,))
        return bool(self.acc[self.init])

    # ---- emptiness, witnesses, finiteness ----------------------------------------------------------------------------
    def witness(self):
        """A tuple in the set with the shortest representation (dict var -> value), or None."""
        prev = {self.init: None}
        dq = deque([self.init])
        hit = self.init if self.acc[self.init] else None
        while dq and hit is None:
            s = dq.popleft()
            for l, t in enumerate(self.delta[s]):
                if t not in prev:
                    prev[t] = (s, l)
                    if self.acc[t]:
                        hit = t
                        break
                    dq.append(t)
        if hit is None:
            return None
        word = []
        s = hit
        while prev[s] is not None:
            s, l = prev[s]
            word.append(l)
        word.reverse()
        return self._decode(word)

    def _decode(self, word):
        k, nv = self.k, len(self.vars)
        vals = [0] * nv
        for l in word:
            ds = []
            for _ in range(nv):
                ds.append(l % k)
                l //= k
            ds.reverse()
            for i in range(nv):
                vals[i] = vals[i] * k + ds[i]
        return dict(zip(self.vars, vals))

    def is_empty(self):
        return self.witness() is None

    def is_universal(self):
        return complement(self).is_empty()

    def _live(self):
        """States on a path from a non-zero first letter to acceptance (the canonical, non-zero tuples)."""
        n = self.n
        start = set(self.delta[self.init][1:])
        seen = set(start)
        st = list(start)
        while st:
            s = st.pop()
            for t in self.delta[s]:
                if t not in seen:
                    seen.add(t)
                    st.append(t)
        rev = [[] for _ in range(n)]
        for s in range(n):
            for t in self.delta[s]:
                rev[t].append(s)
        co = set(s for s in range(n) if self.acc[s])
        st = list(co)
        while st:
            s = st.pop()
            for t in rev[s]:
                if t not in co:
                    co.add(t)
                    st.append(t)
        return start & co, seen & co

    def is_finite(self):
        """Is the set of tuples finite?"""
        _, live = self._live()
        # a cycle among live states means infinitely many canonical words
        color = {}
        for root in live:
            if root in color:
                continue
            stack = [(root, iter(self.delta[root]))]
            color[root] = 1
            while stack:
                s, it = stack[-1]
                for t in it:
                    if t not in live:
                        continue
                    c = color.get(t)
                    if c == 1:
                        return False
                    if c is None:
                        color[t] = 1
                        stack.append((t, iter(self.delta[t])))
                        break
                else:
                    color[s] = 2
                    stack.pop()
        return True

    def max(self):
        """Largest member of a set of naturals (one variable).  None if empty, float('inf') if infinite."""
        if len(self.vars) != 1:
            raise ValueError("max needs exactly one free variable")
        if not self.is_finite():
            return float("inf")
        start, live = self._live()
        if not start:
            return 0 if self.acc[self.init] else None
        memo = {}

        def best(s):                # longest, then largest, word from s to acceptance: (length, value)
            if s in memo:
                return memo[s]
            b = (0, 0) if self.acc[s] else None
            for d, t in enumerate(self.delta[s]):
                if t in live:
                    r = best(t)
                    if r is not None:
                        c = (r[0] + 1, d * self.k ** r[0] + r[1])
                        if b is None or c > b:
                            b = c
            memo[s] = b
            return b

        import sys
        sys.setrecursionlimit(max(sys.getrecursionlimit(), 10000 + 4 * self.n))
        top = None
        for d in range(1, self.k):
            t = self.delta[self.init][d]
            if t in live:
                r = best(t)
                c = (r[0] + 1, d * self.k ** r[0] + r[1])
                if top is None or c > top:
                    top = c
        return top[1]

    def min(self):
        """Smallest member of a set of naturals (one variable), or None."""
        if len(self.vars) != 1:
            raise ValueError("min needs exactly one free variable")
        if self.acc[self.init]:
            return 0
        # shortest canonical word, then smallest: BFS by layers keeping the least value per state
        layer = {}
        for d in range(1, self.k):
            t = self.delta[self.init][d]
            if t not in layer or d < layer[t]:
                layer[t] = d
        seen = set(layer)
        while layer:
            hits = [v for s, v in layer.items() if self.acc[s]]
            if hits:
                return min(hits)
            nxt = {}
            for s, v in layer.items():
                for d, t in enumerate(self.delta[s]):
                    if t in seen and t not in nxt:
                        continue
                    w = v * self.k + d
                    if t not in nxt or w < nxt[t]:
                        nxt[t] = w
            seen |= set(nxt)
            layer = nxt
        return None

    def members(self, limit):
        """Members below `limit` of a set of naturals (one variable)."""
        if len(self.vars) != 1:
            raise ValueError("members needs exactly one free variable")
        return [x for x in range(limit) if self.accepts(x)]

    def to_json(self):
        return {"k": self.k, "vars": list(self.vars), "init": self.init, "delta": [list(r) for r in self.delta],
                "acc": [int(a) for a in self.acc]}


# ---- constructions ---------------------------------------------------------------------------------------------------

def const_bool(k, value):
    return DFA(k, (), [[0]], [bool(value)], 0)


def _letter_maps(k, V, sub):
    """For each letter over variables V, the letter over the sub-tuple `sub` (a subsequence of V)."""
    idx = [V.index(v) for v in sub]
    out = []
    for digits in _iproduct(range(k), repeat=len(V)):
        l = 0
        for i in idx:
            l = l * k + digits[i]
        out.append(l)
    return out


def raw_product(k, varsA, deltaA, initA, varsB, deltaB, initB):
    """Reachable product of two complete transition tables.  Returns (vars, delta, pairs)."""
    V = tuple(sorted(set(varsA) | set(varsB)))
    la = _letter_maps(k, V, varsA)
    lb = _letter_maps(k, V, varsB)
    nB = len(deltaB)
    ids = {initA * nB + initB: 0}
    pairs = [(initA, initB)]
    delta = []
    i = 0
    letters = list(zip(la, lb))
    while i < len(pairs):
        a, b = pairs[i]
        ra, rb = deltaA[a], deltaB[b]
        row = []
        for x, y in letters:
            ta, tb = ra[x], rb[y]
            key = ta * nB + tb
            j = ids.get(key)
            if j is None:
                j = len(pairs)
                if j >= LIMIT:
                    raise TooBig("product automaton passes %d states" % LIMIT)
                ids[key] = j
                pairs.append((ta, tb))
            row.append(j)
        delta.append(row)
        i += 1
    if len(pairs) > STATS["raw_peak"]:
        STATS["raw_peak"] = len(pairs)
    return V, delta, pairs


def binop(A, B, op):
    """Product automaton with acceptance op(accA, accB)."""
    if A.k != B.k:
        raise ValueError("different bases")
    V, delta, pairs = raw_product(A.k, A.vars, A.delta, A.init, B.vars, B.delta, B.init)
    acc = [op(A.acc[a], B.acc[b]) for a, b in pairs]
    return minimize(DFA(A.k, V, delta, acc, 0))


def conj(A, B):
    return binop(A, B, lambda x, y: x and y)


def disj(A, B):
    return binop(A, B, lambda x, y: x or y)


def complement(A):
    return DFA(A.k, A.vars, A.delta, [not a for a in A.acc], A.init)


def exists(A, var):
    """Project a variable away (existential quantifier), keeping the result zero-closed."""
    if var not in A.vars:
        return A
    k = A.k
    V = tuple(v for v in A.vars if v != var)
    pos = A.vars.index(var)
    nv = len(A.vars)
    # old letters grouped by the new letter they project to
    groups = [[] for _ in range(k ** len(V))]
    for digits in _iproduct(range(k), repeat=nv):
        lo = 0
        ln = 0
        for i, d in enumerate(digits):
            lo = lo * k + d
            if i != pos:
                ln = ln * k + d
        groups[ln].append(lo)
    delta0 = A.delta
    # the projected variable may be longer than the others: close the start under the zero letter of V
    start = {A.init}
    st = [A.init]
    while st:
        s = st.pop()
        for lo in groups[0]:
            t = delta0[s][lo]
            if t not in start:
                start.add(t)
                st.append(t)
    start = frozenset(start)
    ids = {start: 0}
    sets = [start]
    delta = []
    i = 0
    while i < len(sets):
        S = sets[i]
        row = []
        for g in groups:
            T = set()
            for s in S:
                r = delta0[s]
                for lo in g:
                    T.add(r[lo])
            T = frozenset(T)
            j = ids.get(T)
            if j is None:
                j = len(sets)
                if j >= LIMIT:
                    raise TooBig("subset construction for 'exists %s' passes %d states" % (var, LIMIT))
                ids[T] = j
                sets.append(T)
            row.append(j)
        delta.append(row)
        i += 1
    if len(sets) > STATS["raw_peak"]:
        STATS["raw_peak"] = len(sets)
    accs = A.acc
    acc = [any(accs[s] for s in S) for S in sets]
    return minimize(DFA(k, V, delta, acc, 0))


def forall(A, var):
    return complement(exists(complement(A), var))


def minimize(A):
    """Moore partition refinement on the reachable part."""
    delta, acc = A.delta, A.acc
    # reachable part
    order = [A.init]
    idx = {A.init: 0}
    i = 0
    while i < len(order):
        for t in delta[order[i]]:
            if t not in idx:
                idx[t] = len(order)
                order.append(t)
        i += 1
    n = len(order)
    rows = [[idx[t] for t in delta[s]] for s in order]
    cls = [1 if acc[s] else 0 for s in order]
    ncls = len(set(cls))
    while True:
        sig = {}
        new = [0] * n
        for s in range(n):
            key = (cls[s],) + tuple([cls[t] for t in rows[s]])
            c = sig.get(key)
            if c is None:
                c = len(sig)
                sig[key] = c
            new[s] = c
        cls = new
        if len(sig) == ncls:
            break
        ncls = len(sig)
    # cls numbers are in order of first appearance, so class of state 0 (the start) is 0
    d2 = [None] * ncls
    a2 = [False] * ncls
    for s in range(n):
        c = cls[s]
        if d2[c] is None:
            d2[c] = [cls[t] for t in rows[s]]
            a2[c] = bool(acc[order[s]])
    return DFA(A.k, A.vars, d2, a2, 0)


def rename(A, mapping):
    """Rename variables (injective on A.vars) and re-sort the tracks."""
    new_names = [mapping.get(v, v) for v in A.vars]
    if len(set(new_names)) != len(new_names):
        raise ValueError("renaming is not injective")
    V = tuple(sorted(new_names))
    if list(V) == new_names:
        return DFA(A.k, V, A.delta, A.acc, A.init)
    # letter over V  ->  letter over the old order
    perm = _letter_maps(A.k, V, tuple(new_names))
    delta = [[row[perm[l]] for l in range(len(perm))] for row in A.delta]
    return DFA(A.k, V, delta, A.acc, A.init)


def equal_sets(A, B):
    """Do two automata define the same set (over the union of their variables)?"""
    return binop(A, B, lambda x, y: x != y).is_empty()


# ---- arithmetic atoms ---------------------------------------------------------------------------------------------------

def const_dfa(k, var, c):
    """The set {c} for one variable."""
    if c < 0:
        return DFA(k, (var,), [[0] * k], [False], 0)
    digs = []
    x = c
    while x:
        digs.append(x % k)
        x //= k
    digs.reverse()
    m = len(digs)
    sink = m + 1
    delta = [[sink] * k for _ in range(m + 2)]
    delta[0][0] = 0
    for i, d in enumerate(digs):
        delta[i][d] = i + 1
    acc = [False] * (m + 2)
    acc[m] = True
    return minimize(DFA(k, (var,), delta, acc, 0))


def linear(k, coefs, const, rel):
    """The set of tuples with  sum(coefs[v] * v) + const  rel  0,  rel in '=', '<', '<='."""
    coefs = {v: a for v, a in coefs.items() if a != 0}
    if const != 0:
        y = "#c"
        while y in coefs:
            y += "'"
        c2 = dict(coefs)
        c2[y] = 1 if const > 0 else -1
        return exists(conj(linear(k, c2, 0, rel), const_dfa(k, y, abs(const))), y)
    V = tuple(sorted(coefs))
    a = [coefs[v] for v in V]
    A = sum(abs(x) for x in a)
    if not V:
        ok = {"=": 0 == 0, "<": False, "<=": True}[rel]
        return const_bool(k, ok)
    # states: value v in [-A, A] -> index v + A ; POS = 2A+1 ; NEG = 2A+2
    POS, NEG = 2 * A + 1, 2 * A + 2
    sums = []
    for digits in _iproduct(range(k), repeat=len(V)):
        sums.append(sum(x * d for x, d in zip(a, digits)))
    delta = []
    for v in range(-A, A + 1):
        row = []
        for s in sums:
            w = k * v + s
            row.append(POS if w > A else NEG if w < -A else w + A)
        delta.append(row)
    delta.append([POS] * len(sums))
    delta.append([NEG] * len(sums))
    if rel == "=":
        acc = [v == 0 for v in range(-A, A + 1)] + [False, False]
    elif rel == "<":
        acc = [v < 0 for v in range(-A, A + 1)] + [False, True]
    elif rel == "<=":
        acc = [v <= 0 for v in range(-A, A + 1)] + [False, True]
    else:
        raise ValueError(rel)
    return minimize(DFA(k, V, delta, acc, A))
