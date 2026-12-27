"""k-automatic sequences as automata with output (DFAO), most significant digit first.

`AutSeq(k, delta, out, init, dim)`: s[n] = out[state after reading the base-k digits of n, msd first].  With
dim > 1 the sequence is indexed by tuples (a two-dimensional automatic sequence such as Pascal's triangle mod 2
has dim 2) and a letter is the mixed-radix number of the digits, first index most significant.

Constructors: a k-uniform morphism with a coding, a least-significant-digit-first automaton, a guess from a finite
prefix by the k-kernel.  Closure: letter-to-letter maps, products, and any finite-state transducer applied to the
sequence (Dekking's theorem), which gives running sums mod m, the prefix XOR among them.
"""
import hashlib
from itertools import product as _iproduct


class AutSeq:
    __slots__ = ("k", "dim", "delta", "out", "init")

    def __init__(self, k, delta, out, init=0, dim=1):
        self.k = k
        self.dim = dim
        self.delta = delta
        self.out = out
        self.init = init
        nl = k ** dim
        if any(len(r) != nl for r in delta) or len(out) != len(delta):
            raise ValueError("malformed automaton")

    @property
    def n(self):
        return len(self.delta)

    def __repr__(self):
        return "AutSeq(k=%d, dim=%d, states=%d, values=%s)" % (self.k, self.dim, self.n, sorted(set(self.out)))

    # ---- evaluation -------------------------------------------------------------------------------------------------
    def __getitem__(self, idx):
        if isinstance(idx, int):
            idx = (idx,)
        if len(idx) != self.dim:
            raise ValueError("expected %d indices" % self.dim)
        k = self.k
        digs = []
        for v in idx:
            if v < 0:
                raise IndexError("negative index")
            d = []
            while v:
                d.append(v % k)
                v //= k
            digs.append(d)
        L = max(len(d) for d in digs)
        s = self.init
        for pos in range(L - 1, -1, -1):
            l = 0
            for d in digs:
                l = l * k + (d[pos] if pos < len(d) else 0)
            s = self.delta[s][l]
        return self.out[s]

    def prefix(self, N):
        """The first N terms (dim 1), by expanding blocks."""
        if self.dim != 1:
            raise ValueError("prefix is for dim 1")
        if not self._zero_loop():
            return self.normalized().prefix(N)
        states = [self.init]
        while len(states) < N:
            states = [t for s in states for t in self.delta[s]]
        return [self.out[s] for s in states[:N]]

    # ---- normal forms ---------------------------------------------------------------------------------------------------
    def is_zero_invariant(self):
        """Do leading zeros never change the value?  If not, the sequence is defined by the representations
        without leading zeros, and `normalized` gives an automaton that ignores them."""
        return self.minimized()._zero_loop()

    def _zero_loop(self):
        return self.delta[self.init][0] == self.init

    def normalized(self):
        """The same sequence read on canonical representations only (no leading zero letter), made zero-invariant."""
        m = self.minimized()
        if m._zero_loop():
            return m
        delta = [list(r) for r in m.delta]
        new = len(delta)
        delta.append([new] + list(m.delta[m.init][1:]))
        return AutSeq(m.k, delta, list(m.out) + [m.out[m.init]], new, m.dim).minimized()

    def minimized(self):
        delta, out = self.delta, self.out
        order = [self.init]
        idx = {self.init: 0}
        i = 0
        while i < len(order):
            for t in delta[order[i]]:
                if t not in idx:
                    idx[t] = len(order)
                    order.append(t)
            i += 1
        n = len(order)
        rows = [[idx[t] for t in delta[s]] for s in order]
        vals = {}
        cls = []
        for s in order:
            cls.append(vals.setdefault(out[s], len(vals)))
        ncls = len(vals)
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
        d2 = [None] * ncls
        o2 = [None] * ncls
        for s in range(n):
            c = cls[s]
            if d2[c] is None:
                d2[c] = [cls[t] for t in rows[s]]
                o2[c] = out[order[s]]
        return AutSeq(self.k, d2, o2, 0, self.dim)

    def same_as(self, other):
        """Are two automatic sequences equal everywhere?  (Product reachability.)"""
        if (self.k, self.dim) != (other.k, other.dim):
            return False
        self, other = self.normalized(), other.normalized()
        seen = {(self.init, other.init)}
        st = [(self.init, other.init)]
        while st:
            a, b = st.pop()
            if self.out[a] != other.out[b]:
                return False
            for x, y in zip(self.delta[a], other.delta[b]):
                if (x, y) not in seen:
                    seen.add((x, y))
                    st.append((x, y))
        return True

    # ---- constructors ---------------------------------------------------------------------------------------------------
    @staticmethod
    def from_morphism(morph, start, coding=None):
        """The fixed point of a k-uniform morphism starting at `start` (morph[start] must begin with start),
        followed by a letter-to-letter coding (dict or function; default identity)."""
        letters = list(morph)
        k = len(morph[start])
        if any(len(w) != k for w in morph.values()):
            raise ValueError("morphism is not uniform")
        if morph[start][0] != start:
            raise ValueError("morph[start] must begin with start")
        ix = {a: i for i, a in enumerate(letters)}
        delta = [[ix[c] for c in morph[a]] for a in letters]
        if coding is None:
            out = list(letters)
        elif callable(coding):
            out = [coding(a) for a in letters]
        else:
            out = [coding[a] for a in letters]
        return AutSeq(k, delta, out, ix[start], 1).minimized()

    @staticmethod
    def from_lsd(k, delta, out, init=0, dim=1):
        """From an automaton that reads the least significant digit first."""
        n = len(delta)
        nl = k ** dim
        h0 = tuple(out)
        ids = {h0: 0}
        hs = [h0]
        d2 = []
        i = 0
        while i < len(hs):
            h = hs[i]
            row = []
            for c in range(nl):
                g = tuple([h[delta[q][c]] for q in range(n)])
                j = ids.get(g)
                if j is None:
                    j = len(hs)
                    ids[g] = j
                    hs.append(g)
                row.append(j)
            d2.append(row)
            i += 1
        # reading extra high zeros may change the state of an arbitrary lsd automaton: keep canonical words only
        return AutSeq(k, d2, [h[init] for h in hs], 0, dim).normalized()

    @staticmethod
    def periodic(k, period, preperiod=()):
        """An eventually periodic sequence (always k-automatic), built by the k-kernel."""
        period, preperiod = list(period), list(preperiod)
        P, Q = len(preperiod), len(period)

        def val(n):
            return preperiod[n] if n < P else period[(n - P) % Q]
        # a kernel element n -> s[a n + b] has preperiod <= P and period dividing Q: P + Q terms determine it
        W = P + 2 * Q + 2

        def key(a, b):
            return tuple(val(a * n + b) for n in range(W))
        ids = {key(1, 0): 0}
        elems = [(1, 0)]
        delta = []
        i = 0
        while i < len(elems):
            a, b = elems[i]
            row = []
            for c in range(k):
                e = (a * k, b + c * a)
                kk = key(*e)
                j = ids.get(kk)
                if j is None:
                    j = len(elems)
                    ids[kk] = j
                    elems.append(e)
                row.append(j)
            delta.append(row)
            i += 1
            if len(elems) > 100000:
                raise ValueError("kernel too large")
        out = [val(b) for a, b in elems]
        return AutSeq.from_lsd(k, delta, out, 0)

    @staticmethod
    def guess(data, k, support=8, max_states=5000):
        """Guess a k-automatic sequence from a finite prefix by its k-kernel: the subsequences n -> s[k^i n + j]
        that agree on the data are merged.  Two subsequences are only compared when both have at least `support`
        terms in the data; if a new one is too short to compare, ValueError says how much data is missing.

        Returns (sequence, info).  The result reproduces the data exactly (checked), but it is a *conjecture* about
        the rest of the sequence, to be proved by other means."""
        data = list(data)
        N = len(data)
        elems = [(0, 0)]
        delta = []
        minlen = N

        def terms(e):
            i, j = e
            return data[j::k ** i]
        cache = [terms((0, 0))]
        i = 0
        while i < len(elems):
            ei, ej = elems[i]
            row = []
            for c in range(k):
                e = (ei + 1, ej + c * k ** ei)
                t = terms(e)
                if len(t) < support:
                    raise ValueError("not enough data: kernel element s[%d n + %d] has %d terms (< support %d) "
                                     "after %d states" % (k ** e[0], e[1], len(t), support, len(elems)))
                found = None
                for j, u in enumerate(cache):
                    m = min(len(t), len(u))
                    if t[:m] == u[:m]:
                        found = j
                        minlen = min(minlen, m)
                        break
                if found is None:
                    found = len(elems)
                    elems.append(e)
                    cache.append(t)
                    if len(elems) > max_states:
                        raise ValueError("more than %d kernel elements: probably not %d-automatic" % (max_states, k))
                row.append(found)
            delta.append(row)
            i += 1
        out = [data[j] for (_, j) in elems]
        s = AutSeq.from_lsd(k, delta, out, 0)
        if s.prefix(N) != data:
            raise ValueError("guessed automaton does not reproduce the data (increase support)")
        return s, {"kernel_states": len(elems), "states": s.n, "weakest_merge": minlen, "data": N}

    # ---- closure ---------------------------------------------------------------------------------------------------
    def map(self, f):
        """Apply a function (or dict) to every term."""
        g = f if callable(f) else f.__getitem__
        return AutSeq(self.k, self.delta, [g(o) for o in self.out], self.init, self.dim).minimized()

    def zip(self, other, f=lambda a, b: (a, b)):
        """Termwise combination of two sequences of the same base and dimension."""
        if (self.k, self.dim) != (other.k, other.dim):
            raise ValueError("base or dimension differ")
        self, other = self.normalized(), other.normalized()
        ids = {(self.init, other.init): 0}
        pairs = [(self.init, other.init)]
        delta = []
        i = 0
        while i < len(pairs):
            a, b = pairs[i]
            row = []
            for x, y in zip(self.delta[a], other.delta[b]):
                j = ids.get((x, y))
                if j is None:
                    j = len(pairs)
                    ids[(x, y)] = j
                    pairs.append((x, y))
                row.append(j)
            delta.append(row)
            i += 1
        return AutSeq(self.k, delta, [f(self.out[a], other.out[b]) for a, b in pairs], 0, self.dim).minimized()

    def transduce(self, t0, step, outf, max_states=2000000):
        """Run a deterministic finite-state transducer over the sequence (dim 1):

            t_0 = t0,   y[n] = outf(t_n, s[n]),   t_{n+1} = step(t_n, s[n]).

        The result is again k-automatic (Dekking 1994).  Construction: the block of k^j terms below a state q acts
        on transducer states by a map M_j[q]; the maps are eventually periodic in j (preperiod p, period r).  The
        new automaton reads n msd first and keeps, besides q, the transducer state after the first
        (digits read so far) * k^j terms for every j < p + r."""
        if self.dim != 1:
            raise ValueError("transduce is for dim 1")
        if not self._zero_loop():
            base = self.normalized()
            return base.transduce(t0, step, outf, max_states)
        k, delta, out, nq = self.k, self.delta, self.out, self.n
        # transducer states reachable under the letters that occur
        letters = sorted(set(out), key=repr)
        T = [t0]
        tix = {t0: 0}
        i = 0
        while i < len(T):
            for a in letters:
                u = step(T[i], a)
                if u not in tix:
                    tix[u] = len(T)
                    T.append(u)
                    if len(T) > max_states:
                        raise ValueError("transducer has too many reachable states")
            i += 1
        nt = len(T)
        stepix = {a: [tix[step(t, a)] for t in T] for a in letters}
        # M_j[q] : tuple over transducer states
        M = [tuple(tuple(stepix[out[q]]) for q in range(nq))]
        seen = {M[0]: 0}
        while True:
            prev = M[-1]
            cur = []
            for q in range(nq):
                f = list(range(nt))
                for c in range(k):
                    g = prev[delta[q][c]]
                    f = [g[x] for x in f]
                cur.append(tuple(f))
            cur = tuple(cur)
            if cur in seen:
                p = seen[cur]
                r = len(M) - p
                break
            seen[cur] = len(M)
            M.append(cur)
        J = p + r                    # levels 0 .. J-1 ; level J is level p again
        nxt = [j + 1 if j + 1 < J else p for j in range(J)]
        start = (self.init, (0,) * J)
        ids = {start: 0}
        sts = [start]
        d2 = []
        i = 0
        while i < len(sts):
            q, f = sts[i]
            row = []
            g = [f[nxt[j]] for j in range(J)]      # after c = 0 smaller children
            for c in range(k):
                if c:
                    child = delta[q][c - 1]
                    g = [M[j][child][g[j]] for j in range(J)]
                key = (delta[q][c], tuple(g))
                j2 = ids.get(key)
                if j2 is None:
                    j2 = len(sts)
                    ids[key] = j2
                    sts.append(key)
                    if len(sts) > max_states:
                        raise ValueError("transduced automaton has more than %d states" % max_states)
                row.append(j2)
            d2.append(row)
            i += 1
        o2 = [outf(T[f[0]], out[q]) for q, f in sts]
        return AutSeq(k, d2, o2, 0, 1).minimized()

    def running_sum(self, m, inclusive=True):
        """y[n] = (s[0] + ... + s[n]) mod m   (or up to s[n-1] with inclusive=False).  m = 2 is the prefix XOR,
        which is division by 1 + z over GF(2)."""
        if inclusive:
            return self.transduce(0, lambda t, a: (t + a) % m, lambda t, a: (t + a) % m)
        return self.transduce(0, lambda t, a: (t + a) % m, lambda t, a: t)

    def shift(self, c):
        """n -> s[n + c] for a constant c >= 0 (dim 1)."""
        if self.dim != 1:
            raise ValueError("shift is for dim 1")
        if c == 0:
            return self
        # a transducer with a window would delay, not advance; use the first-order route instead
        from . import formula
        ck = formula.Checker(self.k)
        ck.add_seq("S", self)
        return ck.seq_from_formulas({v: "S[n+%d] = %r" % (c, v) for v in set(self.out)}, "n")

    def digest(self):
        m = self.minimized()
        return hashlib.sha256(repr((m.k, m.dim, m.delta, m.out)).encode()).hexdigest()[:16]

    def to_json(self):
        return {"k": self.k, "dim": self.dim, "init": self.init, "delta": [list(r) for r in self.delta],
                "out": list(self.out), "order": "msd"}

    @staticmethod
    def from_json(d):
        if d.get("order", "msd") == "lsd":
            return AutSeq.from_lsd(d["k"], d["delta"], d["out"], d.get("init", 0), d.get("dim", 1))
        return AutSeq(d["k"], d["delta"], d["out"], d.get("init", 0), d.get("dim", 1))


def kernel_profile(data, k, support=16, max_depth=None):
    """The screen for "is this data k-automatic?": for each depth i, the number of distinct subsequences
    n -> s[k^i n + j] (0 <= j < k^i) among those with at least `support` terms, compared on their common length.
    A k-automatic sequence levels off; k^i at every depth (the last column) means no sign of it.
    Returns rows (depth, distinct, k^i, terms per subsequence)."""
    data = list(data)
    rows = []
    i = 0
    while max_depth is None or i <= max_depth:
        m = len(data) // k ** i
        if m < support:
            break
        subs = {tuple(data[j::k ** i][:m]) for j in range(k ** i)}
        rows.append((i, len(subs), k ** i, m))
        i += 1
    return rows
