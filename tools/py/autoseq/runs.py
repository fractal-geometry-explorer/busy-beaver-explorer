"""Direct algorithms on the block structure of an automatic sequence (dim 1): longest run, factors.

These do not go through the first-order machinery, so they are linear in the automaton per level and work on
automata with 10^5 states and more.  `selftest.py` checks them against the first-order route and brute force.

The block of level j below a state q is the word out(delta*(q, u)) over all digit strings u of length j, in order:
k^j terms.  The sequence itself starts with the block of level j below the start state, for every j.
"""
def max_run(seq, letters, max_pairs=30000000):
    """Longest run of consecutive terms whose value is in `letters` (a value, a set, or a predicate).

    Returns (length, start) with `start` the position of one longest run, or (float('inf'), None) when runs are
    unbounded, or (0, None) when no term qualifies.

    Each block is summarised by (all good?, good prefix, good suffix, longest inner run with its offset); level j+1
    follows from level j.  The set A_j of states whose level-j block is all good evolves by a fixed map on
    subsets, so it is eventually periodic: if a non-empty set recurs, runs are unbounded.  Otherwise A_J is empty
    at some level J, and then a run meets at most two level-J blocks: it lies inside one (the inner run of a
    state) or it is the good suffix of one plus the good prefix of the next, for two states that sit side by side
    at some depth of the tree.  Those pairs are the siblings (delta(q, c), delta(q, c+1)) and their descendants
    (a, b) -> (delta(a, k-1), delta(b, 0)); all of them are walked (at most `max_pairs`)."""
    if seq.dim != 1:
        raise ValueError("max_run is for dim 1")
    seq = seq.normalized()
    if callable(letters):
        good = [bool(letters(o)) for o in seq.out]
    else:
        try:
            S = set(letters)
        except TypeError:
            S = {letters}
        good = [o in S for o in seq.out]
    k, delta, n, q0 = seq.k, seq.delta, seq.n, seq.init
    size = 1                        # block length at the current level
    summ = [(g, 1 if g else 0, 1 if g else 0, 1 if g else 0, 0) for g in good]
    seenA = set()
    while True:
        A = tuple(i for i in range(n) if summ[i][0])
        if not A:
            break
        if A in seenA:
            return float("inf"), None
        seenA.add(A)
        new = []
        for q in range(n):
            row = delta[q]
            allg = True
            pre = 0
            best, bstart = 0, 0
            cur = 0                 # good suffix of what has been read so far
            off = 0
            for c in range(k):
                a, p, s, b, bs = summ[row[c]]
                if allg:
                    pre = off + p
                if cur + p > best:  # the run that crosses into this child
                    best, bstart = cur + p, off - cur
                if b > best:
                    best, bstart = b, off + bs
                cur = cur + size if a else s
                allg = allg and a
                off += size
            new.append((allg, pre, cur, best, bstart))
        summ = new
        size *= k
    # an address (digit string, as a number) for every state: the block below q starts at addr[q] * size
    addr = {q0: 0}
    order = [q0]
    for q in order:
        for c in range(k):
            t = delta[q][c]
            if t not in addr:
                addr[t] = addr[q] * k + c
                order.append(t)
    best, where = 0, None
    for q in order:
        if summ[q][3] > best:
            best, where = summ[q][3], addr[q] * size + summ[q][4]
    seen = set()
    last, first = k - 1, 0
    for q in order:
        row = delta[q]
        for c in range(k - 1):
            a, b = row[c], row[c + 1]
            left = addr[q] * k + c  # address of the left block of the pair
            while a * n + b not in seen:
                seen.add(a * n + b)
                if len(seen) > max_pairs:
                    raise RuntimeError("more than %d adjacent pairs" % max_pairs)
                v = summ[a][2] + summ[b][1]
                if v > best:
                    best, where = v, (left + 1) * size - summ[a][2]
                a, b = delta[a][last], delta[b][first]
                left = left * k + last
    return (best, where) if best else (0, None)


def _adjacent_pairs(seq):
    """All pairs of states that sit side by side at some level of the tree below the start state."""
    k, delta = seq.k, seq.delta
    pairs = set()
    st = []
    reach = {seq.init}
    rs = [seq.init]
    while rs:
        q = rs.pop()
        row = delta[q]
        for c in range(k):
            if row[c] not in reach:
                reach.add(row[c])
                rs.append(row[c])
            if c + 1 < k:
                pr = (row[c], row[c + 1])
                if pr not in pairs:
                    pairs.add(pr)
                    st.append(pr)
    while st:
        a, b = st.pop()
        pr = (delta[a][k - 1], delta[b][0])
        if pr not in pairs:
            pairs.add(pr)
            st.append(pr)
    return reach, pairs


def factors(seq, L):
    """The set of all words of length L that occur in the sequence (as tuples)."""
    if seq.dim != 1:
        raise ValueError("factors is for dim 1")
    seq = seq.normalized()
    k, delta, out = seq.k, seq.delta, seq.out
    j, size = 0, 1
    while size < max(L - 1, 1):
        j += 1
        size *= k
    reach, pairs = _adjacent_pairs(seq)
    memo = {}

    def block(q):
        if q not in memo:
            states = [q]
            for _ in range(j):
                states = [t for s in states for t in delta[s]]
            memo[q] = tuple(out[s] for s in states)
        return memo[q]
    res = set()
    for a, b in pairs:
        w = block(a) + block(b)
        for i in range(len(w) - L + 1):
            res.add(w[i:i + L])
    if L <= size:
        for q in reach:
            w = block(q)
            for i in range(len(w) - L + 1):
                res.add(w[i:i + L])
    return res


def occurs(seq, word):
    """Does the word occur in the sequence?"""
    return tuple(word) in factors(seq, len(word))
