"""Do the six machines of 1RB?RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_?--- share one macro map? (brainstorm 14 Dec, item 22)

Two checks with the accelerated simulator hyb.py (transients run cell by cell by c/trans.c):

  1. orbits: the Q configurations (W, k, q, g, rest) right after each of the first N transients from blank tape, for
     each machine; prints how many configurations each pair of orbits shares.
  2. maps: the configurations just before each of those transients (pooled over all six orbits) are given to every
     machine; prints, per kind (anomaly, collision) and per pair, on how many inputs the two machines reach the same
     next Q configuration (step counts ignored).

    python3 siblings.py 25

Result on 14 December 2026 (N = 25 for the maps, 60 for the orbits): only the F03 pair (0RB and 1RB0RF_..._1RC---,
already one question by halts_iff_pair) agrees; it differs on 2 of 102 collision inputs, both taken from the other
machines' orbits (outside its invariant). Every other pair agrees on 36 of 48 anomalies and 34 of 102 collisions,
and no two other orbits share a configuration.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hyb

F = hyb.FAMILY
nm = lambda m: m[3:6] + '/' + m[35:38]


def orbit(m, n):
    st = hyb.from_blank(m); pre = []; post = []
    for e in range(n):
        W, k, q, g, rest, _ = st
        Ja = hyb.Nphi(W) // 2; Jc = hyb.jcoll(k, q, g)
        J = Ja if Jc is None else min(Ja, Jc)
        st = hyb.jump(st, J); pre.append(('anomaly' if J == Ja else 'collision', st))
        r = hyb.transient(m, st, 10**10)
        if r[0] != 'OK':
            print(m, 'transient', e, r[0]); break
        st = r[1]; post.append((tuple(st[0]), st[1], st[2], st[3], tuple(st[4])))
    return pre, post


def key(r):
    return r[1][:5] if r[0] == 'OK' else r[0]


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 25
    runs = {m: orbit(m, n) for m in F}
    print('shared configurations between orbits (after %d transients each):' % n)
    for i, a in enumerate(F):
        for b in F[i + 1:]:
            print(' ', nm(a), nm(b), len(set(runs[a][1]) & set(runs[b][1])))
    pool = [x for m in F for x in runs[m][0]]
    for kind in ('anomaly', 'collision'):
        S = [st for k, st in pool if k == kind]
        print('%s: same next configuration on' % kind)
        for i, a in enumerate(F):
            for b in F[i + 1:]:
                ag = sum(key(hyb.transient(a, st, 10**9)) == key(hyb.transient(b, st, 10**9)) for st in S)
                print(' ', nm(a), nm(b), '%d/%d' % (ag, len(S)))
