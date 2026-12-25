"""Looks for a quantity that the seven moves of lean/Moves.lean keep, or only push one way.  Needs numpy, and scipy for `oneway`.

A quantity here is a sum over the tape of a weight for each block of K neighbouring cells (the weight may depend on the block's position modulo MOD, from the blank left
end) plus a weight for the row (goL or goR), its position modulo MOD and the R cells on each side of the head.

  kept.py kept K MOD R      how many independent quantities are kept, modulo 2, 3, 5 and 1000003 (the last stands for whole numbers)
  kept.py oneway K MOD R    whether some quantity never goes up and sometimes goes down
  kept.py fresh K MOD FILE  relations between the block counts of the right sides in FILE (c/freshright.c), beyond those that say that a block never occurs

`kept` and `oneway` use states met from random left tapes, 58 cells long, with a blank right side.  A quantity kept by every move is kept on these, so "none" is an
exact answer (up to rounding for `oneway`); a quantity found this way would still need a proof."""
import random
import sys

import numpy as np

N = 110
PRIMES = (2, 3, 5, 1000003)


def move(t, p, row):
    """goR reads t[p], t[p+1], ...; goL reads t[p-1], t[p-2], ..."""
    t = t[:]
    if row == 'L':
        if not t[p - 1]:
            t[p - 1] = 1
            return t, p, 'R'
        if not t[p - 2]:
            t[p - 2], t[p - 1] = 1, 0
            return t, p - 2, 'L'
        t[p - 2] = t[p - 1] = 0
        return t, p - 3, 'R'
    if t[p] != t[p + 1]:
        t[p], t[p + 1] = t[p + 1], t[p]
        return t, p + 2, 'R'
    if t[p]:
        t[p + 1] = 0
        return t, p, 'L'
    if not t[p + 2]:
        t[p] = t[p + 2] = 1
        return t, p, 'L'
    j = 0
    while t[p - 1 - j]:
        j += 1
    if not t[p - 2 - j]:
        sys.exit('HALT')
    t[p] = t[p + 1] = t[p - 1 - j] = 1
    return t, p - j - 3, 'R'


def samples(n, seed):
    rnd, out = random.Random(seed), []
    while len(out) < n:
        q = rnd.choice((.4, .5, .6, .7))
        s = [int(12 <= i < 70 and rnd.random() < q) for i in range(N)], 70, 'R'
        skip, take = rnd.randint(0, 300), 0
        for k in range(skip + 400):
            if not 16 < s[1] < 100:
                break
            d = move(*s)
            if k >= skip and not take and rnd.random() < .03:
                take = 6                   # moves in a row: a rare state is then both entered and left
            if take:
                take -= 1
                out.append((s, d))
            s = d
    return out


def features(K, MOD, R):
    blocks = MOD << K

    def f(t, p, row):
        v, w = np.zeros(blocks + (2 * MOD << 2 * R), dtype=np.int64), 0
        for i in range(N):
            w = (w << 1 | t[i]) & (1 << K) - 1
            if i >= K - 1:
                v[w * MOD + i % MOD] += 1
        near = int('0' + ''.join(map(str, t[p - R:p + R])), 2)
        v[blocks + (((row == 'L') * MOD + p % MOD) << 2 * R) + near] = 1
        return v
    return f, blocks + (2 * MOD << 2 * R)


def rank(M, p):
    M, r = M % p, 0
    for c in range(M.shape[1]):
        rows = np.nonzero(M[r:, c])[0]
        if len(rows) == 0:
            continue
        i = r + rows[0]
        M[[r, i]] = M[[i, r]]
        M[r] = M[r] * pow(int(M[r, c]), -1, p) % p
        o = np.nonzero(M[r + 1:, c])[0] + r + 1
        M[o] = (M[o] - np.outer(M[o, c], M[r])) % p
        r += 1
        if r == M.shape[0]:
            break
    return r


def kept(K, MOD, R):
    f, dim = features(K, MOD, R)
    s = samples(max(5000, 6 * dim), 5)
    a = np.array([f(*x) for x, _ in s])
    d = np.array([f(*y) for _, y in s]) - a
    d = np.unique(d, axis=0)
    a = np.unique(a - a[0], axis=0)
    # weights that vanish on every change, minus those that are constant on every state
    print('kept', K, MOD, R, 'weights', dim, {p: rank(np.vstack([a, d]), p) - rank(d, p) for p in PRIMES}, flush=True)


def oneway(K, MOD, R):
    from scipy.optimize import linprog
    f, dim = features(K, MOD, R)

    def changes(n, seed):
        return np.unique(np.array([f(*y) - f(*x) for x, y in samples(n, seed)]), axis=0)
    d = changes(5 * dim + 1500, 1)
    for i in range(20):
        r = linprog(d.sum(0) / len(d), A_ub=d, b_ub=np.zeros(len(d)), bounds=(-1, 1), method='highs')
        if r.x is None or r.fun > -1e-9:
            print('oneway', K, MOD, R, 'weights', dim, 'none' if r.x is not None else r.message, 'from', len(d), 'different changes', flush=True)
            return
        e = changes(3000, 100 + i)
        e = e[e @ r.x > 1e-7]
        if len(e) == 0:
            print('oneway', K, MOD, R, 'CANDIDATE', r.x.tolist())
            return
        d = np.unique(np.vstack([d, e]), axis=0)
    print('oneway', K, MOD, R, 'undecided')


def fresh(K, MOD, name):
    rnd = random.Random(4)
    Z = '0' * max(K, 4)                    # `0000` is met only at the end (checked below), so a right side is cut at the first run of zeros
    words = [w for w in (l.strip() for l in open(name)) if len(w) >= K]
    inside = sum(Z in w[1:] for w in words)
    words = [w + Z for w in words if Z not in w[1:]]
    rnd.shuffle(words)
    seen = sorted({(w[i:i + K], i % MOD) for w in words for i in range(len(w) - K + 1)})
    starts = sorted({w[:K] for w in words})
    at, st = {b: i for i, b in enumerate(seen)}, {b: len(seen) + i for i, b in enumerate(starts)}

    def f(w):
        v = np.zeros(len(at) + len(st), dtype=np.int64)
        for i in range(len(w) - K + 1):
            v[at[w[i:i + K], i % MOD]] += 1
        v[st[w[:K]]] = 1
        return v

    def walk():                            # any word whose blocks have all been seen
        while True:
            w = rnd.choice(starts)
            while len(w) < 60:
                nxt = [a for a in '01' if (w[len(w) - K + 1:] + a, (len(w) - K + 1) % MOD) in at]
                if not nxt:
                    break
                w += rnd.choice(nxt)
                if w.endswith(Z):
                    return w
    dim, count, use = len(at) + len(st), {}, []
    for w in words:                        # every block at every position class at least 30 times where possible
        q = {(w[i:i + K], i % MOD) for i in range(1, len(w) - K + 1)}
        if len(use) < 6 * dim or any(count.get(b, 0) < 30 for b in q):
            use.append(w)
            for b in q:
                count[b] = count.get(b, 0) + 1
    a = np.array([f(w) for w in use])
    b = np.array([f(walk()) for _ in range(3 * dim + 300)])
    both = np.vstack([a, b]) - a[0]
    print('fresh', name, K, MOD, 'words', len(words), 'left out', inside, 'blocks', len(at), 'starts', len(starts),
          {p: rank(both, p) - rank(a - a[0], p) for p in PRIMES}, flush=True)


if __name__ == '__main__':
    what, args = sys.argv[1], sys.argv[2:]
    {'kept': kept, 'oneway': oneway, 'fresh': fresh}[what](int(args[0]), int(args[1]), int(args[2]) if what != 'fresh' else args[2])
