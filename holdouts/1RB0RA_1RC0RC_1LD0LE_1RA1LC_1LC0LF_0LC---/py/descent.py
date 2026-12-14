"""When can a word of the T20 round map die?  (busycoq #156's reversal, 14 December 2026)

A word u "dies" when the round map has no next round on it (qweight.nxt(u) is None).  Halting of the four
machines with this table needs a round word that dies.  This script asks how many rounds after an arbitrary word
a death can still happen.

    python3 descent.py exhaustive L D      every Dyck-prefix word over V, K, Q of at most L tokens, D+1 rounds
    python3 descent.py random N LMAX R S   N random Dyck-prefix words of at most LMAX tokens, R rounds, seed S
    python3 descent.py hill D RESTARTS S   hill-climb on the start word to maximize delta_end after D rounds

For each start word w it reports the first d with next^d(w) dying ("first death at round d").
Result so far: d is 0, 1 or 2, never 3 or more (exhaustive to 17 tokens, 6 rounds).
"""
import sys
import random
from collections import Counter
from multiprocessing import Pool

from qweight import nxt, lead, round_data, is_dyck_prefix

L = D = 0


def gen(pfx, h, out):
    if pfx:
        out.append(pfx)
    if len(pfx) == L:
        return
    gen(pfx + 'V', h + 1, out)
    if h > 0:
        gen(pfx + 'K', h - 1, out)
        gen(pfx + 'Q', h - 1, out)


def first_death(u, rounds=None):
    """(d, word) with next^d(u) the first word that dies, or (None, None)."""
    for d in range((D if rounds is None else rounds) + 1):
        v = nxt(u)
        if v is None:
            return d, u
        u = v
        if len(u) > 4000:
            break
    return None, None


def delta_end(w):
    try:
        return float(round_data(w)[2])
    except AssertionError:
        return 9.0


def report(c, ex):
    print("first death at round:", sorted(c.items(), key=str))
    for k in sorted(ex):
        print("  round", k[0], "a", k[1], ex[k])


def exhaustive(l, d):
    global L, D
    L, D = l, d
    ws = []
    gen('', 0, ws)
    print(len(ws), "Dyck-prefix words of 1 to", L, "tokens,", D + 1, "rounds each", flush=True)
    c, ex = Counter(), {}
    with Pool() as p:
        for k, w in p.imap_unordered(first_death, ws, chunksize=2000):
            c[k] += 1
            if k is not None and k >= 2:
                ex.setdefault((k, lead(w)), w)
    report(c, ex)


def rand(n, lmax, r, seed):
    random.seed(seed)
    c, ex = Counter(), {}
    for _ in range(n):
        p = random.choice([0.5, 0.55, 0.6, 0.7])
        s, h = [], 0
        for _ in range(random.randint(2, lmax)):
            t = 'V' if h == 0 or random.random() < p else random.choice('KQ')
            h += 1 if t == 'V' else -1
            s.append(t)
        k, w = first_death(''.join(s), r)
        c[k] += 1
        if k is not None and k >= 2:
            ex.setdefault((k, lead(w)), w)
    report(c, ex)


def hill(d, restarts, seed):
    random.seed(seed)

    def score(u):
        if not u or not is_dyck_prefix(u):
            return -1
        for _ in range(d):
            u = nxt(u)
            if u is None or len(u) > 400:
                return -1
        return delta_end(u)

    best = 0
    for _ in range(restarts):
        u = 'V' * random.randint(1, 8) + ''.join(random.choice(random.choice(['VVKQ', 'VKQ', 'VK', 'VQ']))
                                                 for _ in range(random.randint(2, 24)))
        s = score(u)
        for _ in range(300):
            w = list(u)
            op, i = random.random(), random.randrange(len(w) + 1)
            if op < 0.4 and i < len(w):
                w[i] = random.choice('VKQ')
            elif op < 0.7:
                w.insert(i, random.choice('VKQ'))
            elif i < len(w):
                del w[i]
            w = ''.join(w)
            s2 = score(w)
            if s2 >= s:
                u, s = w, s2
        best = max(best, s)
        if s >= 1:
            print("dies", d, "rounds after", u, flush=True)
    print("largest delta_end after", d, "rounds: %.5f" % best, "(>= 1 means the word dies)")


if __name__ == "__main__":
    cmd, a = sys.argv[1], [int(x) for x in sys.argv[2:]]
    if cmd == "exhaustive":
        exhaustive(*a)
    elif cmd == "random":
        rand(*a)
    elif cmd == "hill":
        hill(*a)
