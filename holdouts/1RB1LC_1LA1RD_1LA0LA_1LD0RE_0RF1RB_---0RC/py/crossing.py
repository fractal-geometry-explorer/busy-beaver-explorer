"""Can a dangerous stream cross the old part of the word? (streams: blocks.py; the classes B.., BE.., X: raw_material.py)

A stream outside the three classes is called odd here. Streams B(D) and (E) made and used up inside a clean `1 3 3`
are not counted.

`real [K]`        The machine's own word after epoch K (28): runs an odd stream reaches, by age in rebuilds; then the
                  old part (age 5 or more) with every odd stream of the list entering at every place: how many runs
                  the longest-lived one lasts.
`attack [SEED]`   Worst case: the last 120 runs of the word after epoch 25, and at every rebuild the stream of the
                  list that brings the damage closest to the right end (beam of 6, about a minute).
`strings [SEED]`  The same aim, but only the string of the left counter is chosen (up to 7 digits), from V8.
"""
import collections
import random
import sys
import clean_closure as CC
import new_cut as N
import raw_material as RM
import rebuild as R

S, thr, B = CC.S, CC.thr, ('', 'B')
F = CC.closed(3, show=False)


def safe(s):
    return s in (B, ('B', 'E')) or RM.is_x(s)


def odd_streams():
    """Odd streams of up to 60 letters met behind random words of up to 13 odd runs that start from B.. ."""
    rnd, found = random.Random(1), set()
    for _ in range(6000):
        s = B
        for _ in range(rnd.randrange(1, 14)):
            o = thr(s, rnd.choice([1, 1, 1, 1, 3, 5, 5, 5, 7, 9, 9, 11, 13]))
            if o[0] in ('silent', 'violation') or len(o[0]) + len(o[1]) > 60:
                break
            s = o
            if not safe(s):
                found.add(s)
    return sorted(found)


def words(k):
    w, out = [8], {}
    for i in range(1, k + 1):
        w = R.epoch(w)[1]
        out[i] = w
    return out


def cells(w):
    return sum(w) + len(w)


def harmless(w, i, s):
    return (s == ('B', 'D') and i >= 1 and w[i - 1:i + 1] == [1, 3]) or \
           (s == ('', 'E') and i >= 2 and w[i - 2:i + 1] == [1, 3, 3])


def cmd_real(k=28, old=5):
    W = words(k)
    w = W[k]
    start = [cells(w) - cells(W[k - a]) for a in range(1, 9)]
    s, pos, hit, n, cut = ('', 'D'), 0, collections.Counter(), collections.Counter(), None
    for i, r in enumerate(w[:-1]):
        age = sum(pos >= x for x in start)
        if age >= old and cut is None:
            cut = i
        n[age] += 1
        hit[age] += not safe(s) and not harmless(w, i, s)
        s = thr(s, r)
        pos += r + 1
    print('word after epoch %d: %d runs; reached by an odd stream, by age: %s'
          % (k, len(w), ', '.join('%d: %d/%d' % (a, hit[a], n[a]) for a in sorted(n))))
    v, att, alive, best = w[cut:-1], odd_streams(), {}, 0
    for j, r in enumerate(v):
        for s in att:
            alive.setdefault(s, j)
        new = {}
        for s, e in alive.items():
            o = thr(s, r)
            assert o[0] not in ('silent', 'violation')
            if not safe(o):
                new[o] = min(e, new.get(o, j))
        alive = new
        best = max([best] + [j + 1 - e for e in alive.values()])
    print('old part: %d runs; %d odd streams entered at every place; the longest-lived lasts %d runs'
          % (len(v) + 1, len(att), best))


def damage(w, s):
    """Runs right of the last damaged place when s enters w on the left."""
    last, first = 0, True
    for i, r in enumerate(w[:-1]):
        if 0 < i < len(w) - 2 and tuple(w[i - 1:i + 2]) not in F:
            last = i + 2
        s = thr(s, r)
        if safe(s):
            first = False
        elif first or not (r == 1 or (r == 3 and i and w[i - 1] == 1)):
            last = i + 1
    return len(w) - last


def hit(w, s):
    """The word after a rebuild under s; the unfinished first run is made odd. None for a halt."""
    _, c, top, _ = R.situation(w, s)
    if c is None:
        return None
    t, p, q = list(c) + list(top) + [0] * 8, len(c) - 1, S.A
    while p >= 0:
        t[p], d, q = S.TR[q, t[p]]
        p += d
    x = N.runs(t)
    x[0] += x[0] % 2 == 0
    return x


def search(start, moves, score, epochs, beam):
    pool, log = [start], []
    for g in range(epochs):
        seen = {}
        for w in pool:
            for x in moves(w):
                if x is None:
                    print('halt after %d epochs' % g)
                    return log
                if tuple(x) not in seen:
                    seen[tuple(x)] = score(x)
        pool = [list(x) for x in sorted(seen, key=seen.get)[:beam]]
        log.append('%d/%d' % (seen[tuple(pool[0])], len(pool[0])))
    return log


def cmd_attack(seed=2, epochs=60):
    att = odd_streams()
    random.Random(seed).shuffle(att)
    log = search(words(25)[25][-120:], lambda w: (hit(w, s) for s in att + [B, ('B', 'E'), ('', 'D')]),
                 lambda x: min(damage(x, a) for a in att), epochs, 6)
    print('undamaged runs / runs, rebuild by rebuild:', *log)


def cmd_strings(seed=1, epochs=30):
    ds = [d for n in range(1, 8) for d in RM.strings(n)]
    random.Random(seed).shuffle(ds)

    def moves(v):
        right = RM.right_side(v)
        return [None] if right is None else (RM.next_v(right, d) for d in ds)
    log = search(N.v_from_w(words(7)[7]), moves, lambda x: damage(x, B), epochs, 20)
    print('undamaged runs / runs, rebuild by rebuild:', *log)


if __name__ == '__main__':
    {'real': cmd_real, 'attack': cmd_attack, 'strings': cmd_strings}[sys.argv[1]](*map(int, sys.argv[2:]))
