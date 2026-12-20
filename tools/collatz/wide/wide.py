"""A practical compiler for the moving-exponent Collatz construction.

The draft ``collatz_logspace.pdf`` (19 December 2026) simulates controlled adjacent
swaps on many labels.  Each label carries a record b + 3^a H, where H is the unread
part of the seed and b lies in Z[1/3].  A chunk of k steps substitutes
H = r + 2^k 3^(-s) H' and sends every record to T^k(b + 3^a r) + 3^(a+u-s) H'.

The draft proves that good residues r exist using probabilistic arguments at
astronomically large scales.  This module instead *searches* for them at small
practical scales and then checks the result end to end by running the real map T
on packed seeds.

Records are exact: an offset b = n / 3^e is stored as the pair (n, e).
"""

from __future__ import annotations

import random
from dataclasses import dataclass, field

import numpy as np

_P3 = [1]


def p3(e: int) -> int:
    while len(_P3) <= e:
        _P3.append(_P3[-1] * 3)
    return _P3[e]


# ---------------------------------------------------------------- records


@dataclass(frozen=True)
class Rec:
    n: int  # offset numerator
    e: int  # offset is n / 3^e, e >= 0
    a: int  # exponent of 3 in front of H

    def canon(self) -> "Rec":
        n, e = self.n, self.e
        while e and n % 3 == 0:
            n //= 3
            e -= 1
        return Rec(n, e, self.a)


def run_steps(n: int, e: int, k: int) -> tuple[int, int, int]:
    """Apply T k times to n/3^e.  Returns (n', e', odd count)."""
    u = 0
    for _ in range(k):
        if n & 1:
            u += 1
            if e:
                n = (n + p3(e - 1)) >> 1
                e -= 1
            else:
                n = (3 * n + 1) >> 1
        else:
            n >>= 1
    return n, e, u


def apply_chunk(rec: Rec, k: int, s: int, rn: int, re: int = 0) -> tuple[Rec, int]:
    """Substitute H = r + 2^k 3^-s H' with r = rn / 3^re.  Returns (new record, u)."""
    a = rec.a
    E = max(rec.e, re - a)
    num = rec.n * p3(E - rec.e) + rn * p3(a - re + E)
    n2, e2, u = run_steps(num, E, k)
    return Rec(n2, e2, a + u - s).canon(), u


def pair_relation(X: Rec, Y: Rec) -> tuple[int, int]:
    """For a_Y >= a_X return (d, c) with Y = 3^d X + c.  c must be an integer."""
    d = Y.a - X.a
    assert d >= 0
    # c = nY/3^eY - 3^d nX/3^eX
    E = max(X.e, Y.e)
    num = Y.n * p3(E - Y.e) - p3(d) * X.n * p3(E - X.e)
    q, rem = divmod(num, p3(E))
    if rem:
        return d, None  # not an integer (different histories)
    return d, q


def mod2k(n: int, e: int, k: int) -> int:
    m = 1 << k
    return (n * pow(3, -e, m)) % m if e else n % m


# ---------------------------------------------------------------- k-step table

_TABLES: dict[int, np.ndarray] = {}


def u_table(k: int) -> np.ndarray:
    """u_table(k)[x] = number of odd steps among the first k steps from x (x < 2^k)."""
    if k not in _TABLES:
        x = np.arange(1 << k, dtype=np.int64)
        u = np.zeros(1 << k, dtype=np.int16)
        for _ in range(k):
            odd = x & 1
            u += odd.astype(np.int16)
            x = np.where(odd == 1, (3 * x + 1) >> 1, x >> 1)
        _TABLES[k] = u
    return _TABLES[k]


# ---------------------------------------------------------------- program state


class Collision(RuntimeError):
    pass


@dataclass
class Chunk:
    k: int
    s: int
    rs: tuple  # one (rn, re) for a fixed chunk, two for a switch (bit 0, bit 1)
    switch: int = -1  # index of the controlling bit, -1 if fixed


@dataclass
class Compiler:
    w: int  # number of labels
    S: int = 16  # target exponent spacing between neighbouring labels
    kst: int = 12  # steering chunk length
    seed: int = 1
    chunks: list = field(default_factory=list)
    # labels[i] = list of records (1, or 2 while spectator copies are unmerged)
    labels: list = field(default_factory=list)
    stats: list = field(default_factory=list)
    nbits: int = 0  # number of control bits used
    collisions_avoided: int = 0
    margin: int = 6  # minimum exponent gap kept between neighbouring labels
    barrier: float = 50.0
    track: float = 1.0  # weight of the pull toward the target layout
    copy_w: float = 0.0  # weight pulling the two copies of a spectator together
    soft: float = 0.0  # weight against gaps wider than hi_gap
    hi_gap: int = 10**9
    approach_gap: int = 6
    launch_levels: int = 0  # 0 means S
    phase: str = ''
    exempt: int = -1  # neighbouring pair (exempt, exempt+1) excused from the barrier
    snapshots: list = field(default_factory=list)  # (chunk index, records by label, swapped pair)

    def __post_init__(self):
        self.rng = random.Random(self.seed)
        self.start_a = [i * self.S for i in range(self.w)]
        self.labels = [[Rec(0, 0, a)] for a in self.start_a]

    # -- bookkeeping
    @property
    def K(self) -> int:
        return sum(c.k for c in self.chunks)

    def all_recs(self):
        return [r for L in self.labels for r in L]

    def push(self, k: int, s: int, rs, switch: int = -1, new_labels=None):
        self.chunks.append(Chunk(k, s, tuple(rs), switch))
        if new_labels is not None:
            self.labels = new_labels

    def apply_fixed(self, k: int, rn: int, re: int = 0, s: int | None = None):
        outs = []
        for L in self.labels:
            outs.append([apply_chunk(r, k, 0, rn, re) for r in L])
        if s is None:
            s = min(rec.a for L in outs for rec, _ in L)
        new = [[Rec(rec.n, rec.e, rec.a - s) for rec, _ in L] for L in outs]
        new = self._dedupe(new)
        self.push(k, s, [(rn, re)], new_labels=new)

    def _dedupe(self, labels):
        """Merge identical copies inside a label; refuse collisions between labels."""
        seen = {}
        out = []
        for i, L in enumerate(labels):
            uniq = []
            for r in L:
                if r not in uniq:
                    uniq.append(r)
            out.append(uniq)
            for r in uniq:
                if r in seen and seen[r] != i:
                    raise Collision(f"labels {seen[r]} and {i} coalesced in {self.phase}")
                seen[r] = i
        return out

    # -- steering
    def targets(self, overrides=None):
        t = list(self.start_a)
        if overrides:
            for i, v in overrides.items():
                t[i] = v
        return t

    def steer_choice(self, t, k=None, weights=None):
        """Pick the residue r < 2^k minimising the squared tracking error."""
        k = k or self.kst
        U = u_table(k)
        m = (1 << k) - 1
        rr = np.arange(1 << k, dtype=np.int64)
        recs, tgt, wt = [], [], []
        for i, L in enumerate(self.labels):
            for r in L:
                recs.append(r)
                tgt.append(t[i])
                wt.append(1.0 if weights is None else weights[i])
        A = np.empty((len(recs), 1 << k), dtype=np.float64)
        for j, r in enumerate(recs):
            x0 = mod2k(r.n, r.e, k)
            c = pow(3, r.a, 1 << k)
            A[j] = r.a + U[(x0 + c * rr) & m] - tgt[j]
        newa = A + np.asarray(tgt, dtype=np.float64)[:, None]
        A -= A.mean(axis=0, keepdims=True)
        cost = self.track * (np.asarray(wt)[:, None] * A * A).sum(axis=0)
        lab = [i for i, L in enumerate(self.labels) for _ in L]
        idx = {}
        for jj, i in enumerate(lab):
            idx.setdefault(i, []).append(jj)
        # copies of one label should share an exponent so that they can merge
        for i, js in idx.items():
            if len(js) == 2:
                p = newa[js[1]] - newa[js[0]]
                cost += self.copy_w * p * p
        # neighbouring labels: keep every gap inside a band [margin, hi]
        for i in range(self.w - 1):
            if i == self.exempt:
                lo, hi = 2, self.approach_gap
            else:
                lo, hi = self.margin, self.hi_gap
            for p in idx[i]:
                for q in idx[i + 1]:
                    gap = newa[q] - newa[p]
                    cost += self.barrier * np.maximum(0.0, lo - gap) ** 2
                    cost += self.soft * np.maximum(0.0, gap - hi) ** 2
        order = np.argsort(cost + 1e-9 * np.random.default_rng(self.rng.randrange(1 << 30)).random(cost.size))
        return order[:8].tolist(), float(cost[order[0]])

    def min_gap(self, skip=-1):
        g = 10**9
        for i in range(self.w - 1):
            if i == skip:
                continue
            g = min(g, min(q.a for q in self.labels[i + 1]) - max(p.a for p in self.labels[i]))
        return g

    def ready(self, t, skip=-1):
        if self.track >= 0.5:
            return self.maxdev(t, skip) < self.S / 2
        return self.min_gap(skip) >= self.margin + 2

    def maxdev(self, t, skip=-1):
        a = np.array([r.a - t[i] for i, L in enumerate(self.labels) for r in L if i not in (skip, skip + 1)], float)
        a -= np.median(a)
        return float(np.abs(a).max())

    def error(self, t):
        a = np.array([r.a - t[i] for i, L in enumerate(self.labels) for r in L], float)
        a -= a.mean()
        return float(np.sqrt((a * a).sum()))

    def steer(self, t, chunks: int, weights=None):
        for _ in range(chunks):
            cands, _ = self.steer_choice(t, weights=weights)
            for r in cands:
                try:
                    self.apply_fixed(self.kst, int(r))
                    break
                except Collision as exc:
                    self.collisions_avoided += 1
                    self.last_collision = str(exc)
            else:
                raise Collision("every candidate collides: " + self.last_collision)

    # -- Lemma 2 on the active pair
    def _pair(self, i, j):
        X, Y = self.labels[i][0], self.labels[j][0]
        if X.a > Y.a:
            X, Y = Y, X
        d, c = pair_relation(X, Y)
        if d == 0 and c < 0:
            X, Y, c = Y, X, -c
        return X, Y, d, c

    def normalize_pair(self, i, j, cap=100000):
        """Lemma 2: bring labels i, j to equal exponents with offsets b, b+1."""
        steps = 0
        path = []  # pending forced parities for the (1,1) detour
        while True:
            X, Y, d, c = self._pair(i, j)
            if d == 0 and c == 1:
                return steps
            if path:
                x = path.pop(0)
            elif d > 0 and (d, c) == (1, 1):
                x = 0  # (1,1)->(2,2)
                path = [0, 1, 1]  # (2,2)->(2,1)->(1,-1)->(0,-1)
            elif d > 0:
                x = 1 if c == 0 else (0 if c % 2 == 0 else 1)
            else:
                x = 0 if c % 2 == 0 else 1
            r = (x - (X.n & 1)) & 1
            self.apply_fixed(1, r, 0, s=0)
            steps += 1
            if steps > cap:
                raise RuntimeError("normalize_pair did not converge")

    def launch(self, i, j, levels):
        """Separate the active pair after the switch.

        Label j holds the lower output offset b and label i holds b + 1.  Making the
        record of label i even at every step sends (d, -1) to (d + 1, -1): label i
        loses half a unit against a typical record and label j gains half a unit,
        so the pair opens symmetrically, one exponent unit per step (Lemma 2)."""
        for _ in range(levels):
            R = self.labels[i][0]
            r = (0 - (R.n & 1)) & 1
            self.apply_fixed(1, r, 0, s=0)
        X, Y = self.labels[i][0], self.labels[j][0]
        assert pair_relation(X, Y) == (levels, -1)

    # -- the switch
    def switch(self, i, j):
        """Seven-step switch on labels i < j (pair already at (0,1)).

        Bit 0 leaves the token where it is, bit 1 swaps labels i and j.
        Afterwards label j holds the lower output offset b, label i holds b + 1.
        Spectators get two copies (one per bit value).
        """
        X, Y, d, c = self._pair(i, j)
        assert d == 0 and c == 1
        x_is_i = X == self.labels[i][0]
        m = 128
        bx = mod2k(X.n, X.e, 7)
        inv = pow(3, -X.a, m)
        r0 = ((74 - bx) * inv) % m
        # r1 = r0 + 3^(-a), kept exact in Z[1/3]
        a = X.a
        if a >= 0:
            r1 = (r0 * p3(a) + 1, a)
        else:
            r1 = (r0 + p3(-a), 0)
        settings = [(r0, 0), r1]
        outs = []  # outs[bit] = list of per-label records
        for rn, re in settings:
            outs.append([apply_chunk(L[0], 7, 0, rn, re)[0] for L in self.labels])
        # which input label went to the lower output offset?
        # with r0: X -> 17+27q, Y -> 16+27q ; with r1: X -> 16+27q, Y -> 17+27q
        Xo0, Yo0 = (outs[0][i], outs[0][j]) if x_is_i else (outs[0][j], outs[0][i])
        Xo1, Yo1 = (outs[1][i], outs[1][j]) if x_is_i else (outs[1][j], outs[1][i])
        lo, hi = Yo0, Xo0
        assert Xo1 == lo and Yo1 == hi, "switch outputs disagree"
        # bit for r0: input label of Y goes to output i.  If Y came from i, r0 = identity.
        # the lower output offset goes to the upper label j (see launch)
        y_label = j if x_is_i else i
        bit_of_r0 = 0 if y_label == j else 1
        rs = [None, None]
        rs[bit_of_r0] = settings[0]
        rs[1 - bit_of_r0] = settings[1]
        out_by_bit = [None, None]
        out_by_bit[bit_of_r0] = outs[0]
        out_by_bit[1 - bit_of_r0] = outs[1]
        s = min(min(R.a for R in out_by_bit[0]), min(R.a for R in out_by_bit[1]))
        new = []
        for L in range(self.w):
            if L == i:
                recs = [hi]
            elif L == j:
                recs = [lo]
            else:
                recs = [out_by_bit[0][L], out_by_bit[1][L]]
            new.append([Rec(R.n, R.e, R.a - s) for R in recs])
        new = self._dedupe(new)
        self.push(7, s, rs, switch=self.nbits, new_labels=new)
        self.nbits += 1

    # -- one controlled adjacent swap
    def controlled_swap(self, i, max_merge_chunks=6000, retries=20):
        """Compile one controlled adjacent swap of labels i, i+1.

        If any phase runs into an unavoidable collision, roll back to the start of
        the instruction and search again with fresh random tie-breaks."""
        saved = (len(self.chunks), [list(L) for L in self.labels], self.nbits)
        K_start = self.K
        for attempt in range(retries + 1):
            try:
                # a retry starts from a different point: a few random chunks first
                for _ in range(min(attempt, 4)):
                    self.apply_fixed(self.kst, self.rng.randrange(1 << self.kst))
                self._controlled_swap(i, max_merge_chunks)
                self.stats[-1]["retries"] = attempt
                self.stats[-1]["total"] = self.K - K_start
                return
            except (Collision, RuntimeError) as exc:
                self.last_failure = str(exc)
                del self.chunks[saved[0]:]
                self.labels = [list(L) for L in saved[1]]
                self.nbits = saved[2]
                self.exempt = -1
        raise RuntimeError(f"swap {i} failed after {retries} retries: {self.last_failure}")

    def _controlled_swap(self, i, max_merge_chunks):
        approach_gap = self.approach_gap
        j = i + 1
        K0 = self.K
        mid = (self.start_a[i] + self.start_a[j]) / 2
        t = self.targets({i: mid - 2, j: mid + 2})
        self.exempt = i
        self.phase = f'approach {i}'
        n = 0
        while True:
            X, Y = self.labels[i][0], self.labels[j][0]
            if abs(Y.a - X.a) <= approach_gap + 2:
                break
            self.steer(t, 1)
            n += 1
            if n > 2000:
                raise RuntimeError("approach failed")
        K1 = self.K
        self.phase = 'lemma2'
        self.normalize_pair(i, j)
        self.phase = 'switch/launch'
        K2 = self.K
        self.switch(i, j)
        self.launch(i, j, self.launch_levels or self.S)
        self.exempt = -1
        K3 = self.K
        self.phase = 'merge'
        t = self.targets()
        n = 0
        while any(len(L) > 1 for L in self.labels) or not self.ready(t):
            self.steer(t, 1)
            n += 1
            if n > max_merge_chunks:
                raise RuntimeError("merge failed")
        K4 = self.K
        self.snapshots.append((len(self.chunks), [L[0] for L in self.labels], (i, j)))
        self.stats.append(dict(i=i, approach=K1 - K0, lemma2=K2 - K1, switch_launch=K3 - K2, merge=K4 - K3))

    # -- readout: make the parities of two labels' offsets differ
    def readout(self, lab1: int, others: list[int], kmax=24):
        """Append a chunk so that label lab1 ends odd and every label in `others` even."""
        for k in range(1, kmax + 1):
            for r in range(1 << k):
                outs = [apply_chunk(self.labels[L][0], k, 0, r)[0] for L in [lab1] + others]
                if outs[0].n & 1 and all(o.n & 1 == 0 for o in outs[1:]):
                    self.apply_fixed(k, r)
                    return k
        raise RuntimeError("no readout found")


# ---------------------------------------------------------------- packing


def div3pow_mod(v: int, s: int, p: int) -> int:
    """v * 3^-s mod 2^p, in linear time."""
    if s == 0:
        return v % (1 << p)
    q = p3(s)
    m = 1 << p
    v %= m
    t = (-v * pow(m, -1, q)) % q
    return ((v + t * m) // q) % m


def pack(comp: Compiler, bits: list[int], start_label: int = 0, keep=()):
    """Return (H0 mod 2^(K+1), y = start record value mod 2^(K+1), K).

    With `keep` (chunk indices), also return {index: H_index mod 2^(K+1-K_index)}."""
    K = comp.K
    V = 0  # terminal variable taken even (zero)
    Ks = []
    acc = 0
    for c in comp.chunks:
        Ks.append(acc)
        acc += c.k
    kept = {}
    keep = set(keep)
    if len(comp.chunks) in keep:
        kept[len(comp.chunks)] = 0
    for idx in range(len(comp.chunks) - 1, -1, -1):
        c = comp.chunks[idx]
        p = K + 1 - Ks[idx]
        rn, re = c.rs[bits[c.switch]] if c.switch >= 0 else c.rs[0]
        V = div3pow_mod(V << c.k, c.s, p)
        V = (V + div3pow_mod(rn, re, p)) % (1 << p)
        if idx in keep:
            kept[idx] = V
    M = 1 << (K + 1)
    y = (pow(3, comp.start_a[start_label], M) * V) % M
    if keep:
        return V, y, K, kept
    return V, y, K


def check_run(comp: Compiler, bits: list[int], start_label: int = 0) -> int:
    """Run the real map on the packed seed and compare with the records.

    At every instruction boundary the actual value must agree with the record of
    the label holding the token, modulo 2^(K+1-K_j).  Returns the number of
    boundaries checked; raises AssertionError on a mismatch."""
    idxs = [sn[0] for sn in comp.snapshots]
    V, y, K, kept = pack(comp, bits, start_label, keep=idxs)
    x = seed_from_y(y, K)
    Ks = [0]
    for c in comp.chunks:
        Ks.append(Ks[-1] + c.k)
    v = T_steps(x, 6)
    pos = 0  # steps of the chunk phase already applied
    tok = start_label
    for n, ((idx, recs, (i, j)), bit) in enumerate(zip(comp.snapshots, bits)):
        if bit and tok in (i, j):
            tok = i + j - tok
        v = T_steps(v, Ks[idx] - pos)
        pos = Ks[idx]
        p = K + 1 - Ks[idx]
        R = recs[tok]
        m = 1 << p
        pred = (div3pow_mod(R.n, R.e, p) + pow(3, R.a, m) * kept[idx]) % m if R.a >= 0 else None
        assert pred is not None and v % m == pred, f"mismatch at instruction {n}"
    return len(comp.snapshots)


PREFIX = [(4, 1), (8, 2), (24, 4), (34, 5), (49, 7), (48, 8)]


def seed_from_y(y: int, K: int) -> int:
    """The six-step prefix: x with exactly K+6 bits and T^6(x) = y mod 2^(K+1)."""
    N = 1 << K
    M = 2 * N
    inv9 = pow(9, -1, M)
    for b, c in PREFIX:
        q = ((y - c) * inv9) % M
        x = 64 * q + b
        if x.bit_length() == K + 6:
            return x
    raise RuntimeError("no prefix candidate has K+6 bits")


def T_steps(x: int, k: int) -> int:
    """Apply T k times to a big integer, 32 steps at a time."""
    while k > 0:
        j = min(32, k)
        low = x & ((1 << j) - 1)
        u = 0
        G = 0
        v = low
        for t in range(j):
            if v & 1:
                G = 3 * G + (1 << t)
                u += 1
                v = (3 * v + 1) >> 1
            else:
                v >>= 1
        x = (p3(u) * x + G) >> j
        k -= j
    return x


def F(x: int) -> int:
    return T_steps(x, x.bit_length()) & 1
