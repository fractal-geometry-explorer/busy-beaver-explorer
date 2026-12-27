"""New material does not shield the old part for every choice of counter strings.

`family [K]`  The tapes `0 V` with V = 1 1 5 11 5^k 7 6 and 1 1 5 11 5^k 3 3 5 6 halt for every k: the first four runs
              turn B.. into DFDB(D), a run of 5 passes DFDB(D) on unchanged, and the end halts under it. The three
              facts are computed exactly; the tapes with k <= K (10) are also run by plain simulation.
`v6`          Eight strings that lead from the machine's own V6 to a halt, one per rebuild. The last tape halts at step
              50,912,981,177 in a plain simulation (`c/plain.cpp`, four minutes; not run here).
`search E N0 N1 G SECONDS [SEED]`  How they were found: simulated annealing on G strings at once, from V_E, the first
              of about N0 digits, the others N1; it lowers the number of undamaged runs at the right end.
"""
import math
import random
import sys
import time
import crossing as X
import new_cut as N
import raw_material as RM
import rebuild as R

S, B, CARRIER = X.S, ('', 'B'), ('DFDB', 'D')
V6_STRINGS = ['1111', '101', '11', '11101', '111', '11', '111111', '1010101110110101']


def v(k):
    return N.v_from_w(X.words(k - 1)[k - 1] if k > 1 else [8])


def cmd_family(kmax=10):
    s = B
    for r in (1, 1, 5, 11):
        s = X.thr(s, r)
    assert s == CARRIER and X.thr(CARRIER, 5) == CARRIER
    print('1 1 5 11 turns B.. into DFDB(D); a run of 5 keeps it')
    for end in ([7, 6], [3, 3, 5, 6]):
        s = CARRIER
        for r in end[:-1]:
            s = X.thr(s, r)
        assert X.CC.topsim(s, end[-1]) is None
        row = [5, 5, 5] + end + ['$', '$']
        assert all(tuple(row[i:i + 3]) in X.F for i in range(len(end) + 3))
        print('5 5 5 ..', *end, 'is clean word and halts; plain simulation, k = 0..%d:' % kmax,
              [RM.plain([1, 1, 5, 11] + [5] * k + end, 10 ** 8) for k in range(kmax + 1)])


def cmd_v6():
    w = v(6)
    print('V6', *w)
    for d in V6_STRINGS:
        w = RM.next_v(RM.right_side(w), [int(c) for c in d])
        print(d.ljust(17), *w)
    assert RM.right_side(w) is None
    print('halts before its next rebuild')


def fix(d):
    """No two 0s in a row, first and last digit 1."""
    for i in range(1, len(d)):
        if d[i] == 0 == d[i - 1]:
            d[i] = 1
    d[0] = d[-1] = 1
    return d


def cmd_search(e, n0, n1, epochs, seconds, seed=1):
    rnd, v0 = random.Random(seed), v(e)

    def score(g):
        w, out = v0, []
        for d in g:
            right = RM.right_side(w)
            if right is None:
                return None, out
            w = RM.next_v(right, d)
            out.append(X.damage(w, B))
        return None if RM.right_side(w) is None else sum(o * (1 + .15 * i) for i, o in enumerate(out)), out

    def change(g):
        g = [list(d) for d in g]
        for _ in range(rnd.choice([1, 1, 1, 2, 4])):
            k = 0 if rnd.random() < .4 else rnd.randrange(len(g))
            d, q = g[k], rnd.random()
            i = rnd.randrange(len(d))
            if q < .5:
                d[i] ^= 1
            elif q < .7:
                d.insert(i, rnd.choice([0, 1]))
            elif q < .9 and len(d) > 2:
                d.pop(i)
            else:
                for j in range(i, min(len(d), i + rnd.randrange(1, 9))):
                    d[j] = rnd.choice([0, 1])
            g[k] = fix(d)
        return g
    t0 = time.time()
    g = [fix([int(rnd.random() < .6) for _ in range(n)]) for n in [n0] + [n1] * (epochs - 1)]
    s, out = score(g)
    while s is not None and time.time() - t0 < seconds:
        heat = 6 * (1 - (time.time() - t0) / seconds) + .05
        g2 = change(g)
        s2, o2 = score(g2)
        if s2 is None or s2 < s or rnd.random() < math.exp((s - s2) / heat):
            g, s, out = g2, s2, o2
        if len(X.CC._thr) > 150000:
            X.CC._thr.clear(), R._THRU.clear(), R._PROF.clear()
    print('HALT' if s is None else 'no halt', 'undamaged runs by rebuild:', *out)
    print(*(''.join(map(str, d)) for d in g[:len(out)]))


if __name__ == '__main__':
    {'family': cmd_family, 'v6': cmd_v6, 'search': cmd_search}[sys.argv[1]](*map(int, sys.argv[2:]))
