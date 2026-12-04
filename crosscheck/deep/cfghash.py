"""A hash of a Turing machine configuration that does not depend on how a simulator stores its tape.

A configuration is the state, the cells left of the head (nearest first) and the cells from the head rightwards (the
head's cell first).  A side is hashed as  H = sum of B^i over the cells i (counted from 0, nearest first) that hold a
1, modulo the prime P = 2^127 - 1.  Blank cells add nothing, so trailing blanks do not matter, and a run of a word w
repeated n times is hashed in closed form (a geometric series), so tapes with counts of 10^200000 hash in
microseconds.  Two configurations with equal hashes and states are equal unless a 127-bit hash collides.

Every simulator under comparison converts its own tape to runs (cells nearest first, count) and calls side_hash.
"""
P = (1 << 127) - 1
B = 0x3C6EF372FE94F82BA54FF53A5F1D36F1 % P     # fixed base
PM = P - 1                                     # B^PM = 1 (Fermat), so exponents are reduced mod PM


def _geo(r, n):
    """1 + r + ... + r^(n-1) mod P"""
    if r == 1:
        return n % P
    return (pow(r, n % PM, P) - 1) * pow(r - 1, P - 2, P) % P


_wcache = {}


def word_hash(w):
    """(hash of the cells w, nearest first; B^len(w))"""
    r = _wcache.get(w)
    if r is None:
        h = 0
        for i, c in enumerate(w):
            if c:
                h += pow(B, i, P)
        r = (h % P, pow(B, len(w), P))
        _wcache[w] = r
    return r


def side_hash(runs):
    """runs: iterable of (word as a tuple of 0/1 cells, nearest first; count). Returns the side's hash."""
    h = 0
    off = 1                        # B^offset of the next cell
    for w, n in runs:
        if n == 0 or not w:
            continue
        hw, bl = word_hash(tuple(w))
        if hw:
            h = (h + hw * _geo(bl, n) * off) % P
        off = off * pow(bl, n % PM, P) % P
    return h


def cfg_hash(q, left_runs, right_runs):
    """q: state 0..5; left_runs, right_runs as for side_hash (right side starts with the head's cell)"""
    return "%d:%032x:%032x" % (q, side_hash(left_runs), side_hash(right_runs))


def dense_hash(q, left, right):
    """left, right: cell lists nearest first (right[0] is the head's cell)"""
    return cfg_hash(q, [(tuple(left), 1)], [(tuple(right), 1)])
