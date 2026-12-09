"""Halting needs a particle collision (README.md, "Halting needs a collision", 9 December 2026).

A touching 1 (`1_0`) is the halting ingredient of the right-end layer.  In the tails reached from `2$` with every
parity input it is born in the windows W below and lives at most 4 round trips.  This script puts left sides in front
of the windows and follows every parity sequence for D round trips with the exact round trip (endlaws.FastModel);
a left side is *doomed* if some sequence halts while a `1_0` is present.

  python3 .../py/collisions.py seas [D] [I]          # one particle, then ANY sea of odd groups (0-4 groups of 1,3,5,7)
  python3 .../py/collisions.py skeleton NP [D] [I]   # NP particles (2,4,6,8,3_0,3_2), any seas between them
  python3 .../py/collisions.py census [N] [I]        # the law instances used by G on the first N tails of the BFS
  python3 .../py/collisions.py routes NP [N] [I]     # on each halting path of `skeleton NP`: the first law instance
                                                     #   that the census of N tails never uses

A *law instance* is the front pattern a law of endlaws.py is applied to, as (slot, class of the group, class of the
next token), with sizes 1..4 exact and B0..B3 (mod 4) above; G(t) uses the instances met while the laws compute it,
the nested G's of doubles included.  `census` checks on the way that the laws give exactly G.

Results (9 Dec 2026, machine 0 = 1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---, D = 8):
  seas:        no left side made of one particle and any sea is doomed (27 fronts x 3 windows x 341 seas).
  skeleton 2:  205 doomed of 95,256 (seas of up to 2 groups): exactly the left sides where an even group, or a 3_0 at
               the front (which turns the next group into an even group), sees a 3_0 through a fuse (groups of size
               3 mod 4, possibly none), with at most a 3 between that 3_0 and the window.
  skeleton 3:  3,943 doomed of 162,000 (seas of up to 1 group); every doomed one has a 3_0 that is not directly followed
               by an even group; of the 99,750 left sides where every 3_0 is directly followed by an even group, none.
  census 1e6:  213 law instances; laws = G on all 1,000,001 tails.
  routes 2, 3: each of the 4,148 halting paths uses a law instance outside the census.  The first one is a collision:
               an even group meets a 3_0 (even touching, 2_0), an even group meets 3_2, 3_0 meets 3_0, 3_0 1 3_0
               (1_5 then 3_0), or a 3_2 meets a fresh 1_0 in a second slot.
"""
import collections
import itertools
import os
import pickle
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from endlayer import END, MACHINES, fmt, parse, regular, split  # noqa: E402
from endlaws import FastModel, bfs, law, ones  # noqa: E402

WINDOWS = ['3 5 1 1_0 1$', '7 1 1 1_0 1$', '3 1 1 1_0 1$']   # the windows of the 1M-tail BFS, cut 4 tokens before 1_0
PARTICLES = ['2', '4', '6', '8', '3_0', '3_2']
EVENS = ('2', '4', '6', '8')


def doomed(M, t, D):
    """some parity sequence halts within D round trips while a 1_0 is present"""
    front = {t}
    for _ in range(D):
        nxt = set()
        for u in front:
            U = M.G(u)
            if isinstance(U, str):
                return True
            for y in (0, 1):
                v = split(U, y)
                if (1, 0) in v:
                    nxt.add(v)
        front = nxt
        if not front:
            return False
    return False


def halting_path(M, t, D):
    if D == 0:
        return None
    U = M.G(t)
    if isinstance(U, str):
        return [t]
    for y in (0, 1):
        v = split(U, y)
        if (1, 0) in v:
            p = halting_path(M, v, D - 1)
            if p:
                return [t] + p
    return None


def build(lead, ps, seas, W):
    words = [lead]
    for p, s in zip(ps, seas):
        words.append(p)
        words += [str(x) for x in s]
    return parse(' '.join(words) + ' ' + W)


def left_sides(NP):
    """(lead, particles, seas, window, tail); seas of up to 2 groups for NP <= 2, up to 1 group above"""
    odd = (1, 3, 5, 7)
    seas = [()] + [(a,) for a in odd] + (list(itertools.product(odd, repeat=2)) if NP <= 2 else [])
    for lead in ('', '1'):
        for ps in itertools.product(PARTICLES, repeat=NP):
            for ss in itertools.product(seas, repeat=NP):
                for W in WINDOWS:
                    t = build(lead, ps, ss, W)
                    if len(t) > 1 and regular(t[0]) and regular(t[1]):
                        continue
                    yield lead, ps, ss, W, t


def bad_3_0(ps, ss):
    """indices of 3_0 particles not directly followed by an even group"""
    return [i for i, p in enumerate(ps) if p == '3_0' and not (ss[i] == () and i + 1 < len(ps) and ps[i + 1] in EVENS)]


def criterion2(lead, ps, ss, W):
    """the exact doom criterion for two particles (see the docstring)"""
    if lead or ps[1] != '3_0':
        return False
    short = [()] if W.startswith('7 ') else [(), (3,)]
    if ss[1] not in short:
        return False
    if ps[0] in EVENS:
        return all(x % 4 == 3 for x in ss[0])
    if ps[0] == '3_0':                      # 3_0 c turns c into the even group c - 1, which then needs a fuse
        return len(ss[0]) <= 1 or ss[0][-1] % 4 == 3
    return False


def cmd_seas(M, D):
    n = bad = 0
    for front in ['2', '4', '6', '8', '3_0 2', '3_0 4', '3_2', '3_0'] + ['1 ' + f for f in ('2', '4', '3_0 2', '3_2')]:
        for W in WINDOWS:
            for k in range(5):
                for sea in itertools.product((1, 3, 5, 7), repeat=k):
                    t = parse(front + ' ' + ' '.join(map(str, sea)) + ' ' + W)
                    n += 1
                    if doomed(M, t, D):
                        bad += 1
                        print('doomed', fmt(t))
    print(f'{n} left sides of one particle and any sea, {bad} doomed in {D} round trips')


def cmd_skeleton(M, NP, D):
    stats = collections.Counter()
    for lead, ps, ss, W, t in left_sides(NP):
        d = doomed(M, t, D)
        b = bool(bad_3_0(ps, ss))
        stats[('doomed' if d else 'safe', '3_0 not before an even' if b else 'every 3_0 before an even')] += 1
        if NP == 2:
            stats['criterion ' + ('agrees' if criterion2(lead, ps, ss, W) == d else 'DISAGREES')] += 1
        if d and not b:
            print('doomed although every 3_0 is followed by an even group:', fmt(t))
    for k, v in sorted(stats.items(), key=str):
        print(k, v)


# ---------------------------------------------------------------- law instances
def cls(x):
    m, s = x
    return (m if m <= 4 else 'B%d' % (m % 4), s)


class Halted(Exception):
    pass


class Instances:
    """G by the laws (endlaws.law), recording the law instances used; a front the laws do not cover is recorded as
    UNCOVERED and its G taken from the machine"""

    def __init__(self, M):
        self.M, self.memo = M, {}

    def ev(self, t):
        r = self.memo.get(t)
        if r is not None:
            return r
        inst = set()
        if len(t) == 1:
            m = t[0][0]
            g = ones((m - 1) // 2) + ((2, 3), (2, END)) if m % 2 else ones(m // 2) + ((2, END),)
            inst.add(('last', cls(t[0])))
        elif len(t) == 2 and regular(t[0]) and t[1][1] == END:
            (a, _), (m, _) = t
            g = ones((a - 1) // 2) + ((m + 2, 3), (2, END))
            inst.add(('pair$', cls(t[1])))
        else:
            k = 2 if regular(t[0]) else 1
            p, y = t[:k], t[k:]
            key = ('second' if k == 2 else 'first', cls(p[-1]), cls(y[0]) if y else None)
            inst.add(key)
            outer = self

            class Rec:
                def G(self, w):
                    gw, iw = outer.ev(w)
                    inst.update(iw)
                    if isinstance(gw, str):
                        raise Halted(gw)
                    return gw
            try:
                r = law(Rec(), p, y)
                if r is None:
                    inst.add(('UNCOVERED',) + key[1:])
                    g = self.M.G(t)
                else:
                    g = r[1]
            except Halted as e:
                g = e.args[0]
        if len(self.memo) > 3_000_000:
            self.memo.clear()
        r = self.memo[t] = (g, frozenset(inst))
        return r


def census(M, N):
    path = os.path.join('/tmp', f'collisions_census_{N}_{M.machine[:6]}.pkl')
    if os.path.exists(path):
        with open(path, 'rb') as f:
            return pickle.load(f)
    E = Instances(M)
    U = collections.Counter()
    wrong = 0
    for t in bfs(M, N):
        g, ins = E.ev(t)
        wrong += g != M.G(t)
        U.update(ins)
    with open(path, 'wb') as f:
        pickle.dump((U, wrong), f)
    return U, wrong


def cmd_census(M, N):
    U, wrong = census(M, N)
    print(f'{len(U)} law instances on the first {N} tails; laws differ from G on {wrong}')
    for k, v in sorted(U.items(), key=lambda kv: kv[1])[:20]:
        print('  rare:', v, k)


def cmd_routes(M, NP, N, D=8):
    U, _ = census(M, N)
    E = Instances(M)
    first = collections.Counter()
    ex = {}
    n = 0
    for lead, ps, ss, W, t in left_sides(NP):
        if not doomed(M, t, D):
            continue
        n += 1
        hit = None
        for u in halting_path(M, t, D):
            new = tuple(sorted(str(x) for x in E.ev(u)[1] if x not in U))
            if new:
                hit = (new, u)
                break
        if hit is None:
            first['ONLY CENSUS INSTANCES'] += 1
            print('halting path inside the census:', fmt(t))
            continue
        first[hit[0]] += 1
        ex.setdefault(hit[0], (fmt(t), fmt(hit[1])))
    print(f'{n} doomed left sides')
    for k, v in first.most_common(12):
        print(v, k, ex.get(k, ''))


def main(argv):
    if len(argv) < 2:
        raise SystemExit(__doc__)
    cmd, a = argv[1], [int(float(x)) for x in argv[2:]]
    if cmd == 'seas':
        D, i = (a + [8, 0][len(a):])[:2]
        cmd_seas(FastModel(MACHINES[i]), D)
    elif cmd == 'skeleton':
        NP, D, i = (a + [2, 8, 0][len(a):])[:3]
        cmd_skeleton(FastModel(MACHINES[i]), NP, D)
    elif cmd == 'census':
        N, i = (a + [100000, 0][len(a):])[:2]
        cmd_census(FastModel(MACHINES[i]), N)
    elif cmd == 'routes':
        NP, N, i = (a + [2, 100000, 0][len(a):])[:3]
        cmd_routes(FastModel(MACHINES[i]), NP, N)
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main(sys.argv)
