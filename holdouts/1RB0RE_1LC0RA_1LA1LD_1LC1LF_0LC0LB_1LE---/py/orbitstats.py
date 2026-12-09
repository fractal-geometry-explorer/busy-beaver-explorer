"""The orbit of the phase map of 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- against the random-residue model
(9 December 2026).

usage: python3 orbitstats.py check            every tail of up to 5 blocks of 0..5 at M = 60..62: the block-level
                                              phiG here equals py/phig.py (cell-level local run)      (~10 min)
       python3 orbitstats.py odds B           random-residue model on all tails of at most B cells reachable from [];
                                              hazard of a halt per phase, survival of excursions (B=36: 10 s, 40: 1 min)
       python3 orbitstats.py orbit ORB N [B]  N phases of an orbit (ORB = 9, 11_6, 15, 5: the four holdouts with this
                                              table), compared with the model at bound B (default 36)  (3e8: ~20 min)
       python3 orbitstats.py steer            the explicit A0 of lean/Adic.lean: PS(A0, []) halts after 108 phases

`step(M, T)` is phiG of lean/MapG.lean on blocks: the rules of `dEndG`/`end2` and, where those have none, the
event model `ev` of lean/ModelRun.lean (the same recursion, without fuel).  It needs M >= 5.
Facts used (lean/Adic.lean): the next tail depends only on (tail, M mod 3) and M' = (8M + c)/3 (`phiG_shift`), so
for a 3-adically random M the residues are independent and uniform; that is the random-residue model, exactly.
"""
import collections
import json
import pickle
import sys
import time

sys.setrecursionlimit(100000)


def lead1(T):
    j = 0
    while j < len(T) and T[j] == 1:
        j += 1
    return j, list(T[j:])


def trim(T):
    T = list(T)
    while T and T[-1] == 0:
        T.pop()
    return T


def ev(q, t, l, Y):
    """The event (q, t, l, Y) of lean/ModelRun.lean: 'H' or (state, l', Y')."""
    if q == 'F' or (q == 'D' and t == 2):
        return 'H'
    if q == 'C':
        return ('C', l + 2, Y) if t == 1 else ('E', l + 3, Y)
    if q == 'D':
        return ('E', l + 2, Y)
    if q == 'E' and t == 1:
        return ('C', 2, [l - 1] + Y)
    if q == 'E' and t == 2 and l >= 7:
        return ('D', 3, [1, 1, 1, l - 7] + Y)
    if q == 'A' and t == 1 and l >= 2:
        return ('A', 3, [l - 2] + Y)
    if q == 'A' and t == 2:
        return ('A', 3, [0] + Y) if l == 1 else ('C', 4, [l - 2] + Y)
    if q == 'B' and t == 1 and l >= 6:
        return ('D', 3, [1, 1, l - 6] + Y)
    if q == 'B' and t == 2 and l >= 3:
        return ('A', 3, [1, l - 3] + Y)
    if q == 'B' and t == 2 and l == 0:
        return ('C', 4 + (Y[0] if Y else 0), Y[1:])
    if q == 'B' and t == 2 and l in (1, 2):
        r = ev('B', 2, Y[0] if Y else 0, Y[1:])
        return r if r == 'H' else ev(r[0], l, r[1], r[2])
    if q == 'E' and t == 2 and l == 5:
        r = ev('B', 2, 1, Y)
        if r != 'H':
            r = ev(r[0], 1, r[1], r[2])
        for _ in range(2):
            if r != 'H':
                r = glue(*r)
        return r
    raise ValueError(('no rule', q, t, l))


def glue(q, l, Y):
    if q == 'C':
        return ('D', l + 1, Y)
    if q == 'D':
        return ('F', l + 1, Y)
    if q == 'E':
        return ('B', 1, [l - 1] + Y)
    if q == 'A':
        return ('C', 2, [l - 2] + Y) if l >= 2 else ('A', 2, Y)
    return 'H'


def local_end(k, T):
    r = ev('B', 2, 2, list(T))
    for _ in range(3):
        if r == 'H':
            return 'H'
        r = ev(r[0], 1, r[1], r[2])
    if r == 'H':
        return 'H'
    q, l, Y = r
    assert q == 'C' and l >= 1
    return (2 * (k - 3) + 4 + l - 1, trim(Y))


def end2(k, T):
    j, r = lead1(T)
    if r in ([], [0]):
        return (2 * k + 3, [2 * j + 6])
    if r[0] == 0:
        return (2 * k + 3, [2 * j + 6 + r[1]] + r[2:])
    if r[0] == 2 and len(r) > 1 and r[1] >= 3:
        return (2 * k + 3, [2 * j + 6, 1, 1, r[1] - 3] + r[2:])
    if r == [2]:
        return (2 * k + 1, [4, 1, 1, 1]) if j == 0 else (2 * k + 3, [2 * j + 2, 6])
    if r[0] >= 3:
        return (2 * k + 7, [1] * (j + 2) + [r[0] - 3] + r[1:])
    return local_end(k, T)


def step(M, T):
    """phiG(M, T) for M >= 5: 'H' or (M', T')."""
    k, m, T = 5 + 4 * ((M - 5) // 3), (M - 5) % 3, list(T)
    while m == 1 and T:
        u = T.pop(0)
        k, m = k + 1 + 4 * (u // 3), u % 3
    if m == 0:
        r = (2 * k + 7, []) if not T else (2 * k + 7 + T[0], T[1:])
    elif m == 1:
        r = (2 * k + 9, [])
    else:
        r = end2(k, T)
    return r if r == 'H' else (r[0], tuple(trim(r[1])))


BIG = 3 * 10 ** 6


def nxt(T, m):
    s = step(BIG + 5 + m, T)
    return 'H' if s == 'H' else s[1]


def explore(B):
    succ, dist, q = {}, {(): 0}, collections.deque([()])
    while q:
        T = q.popleft()
        out = [nxt(T, m) for m in range(3)]
        for n in out:
            if n != 'H' and sum(n) + len(n) <= B and n not in dist:
                dist[n] = dist[T] + 1
                q.append(n)
        succ[T] = out
    return succ, dist


def model(B):
    import numpy as np
    import scipy.sparse as sp
    import scipy.sparse.linalg as spl
    succ, dist = explore(B)
    idx = {t: i for i, t in enumerate(succ)}
    N = len(idx)
    rows, cols, bh, bout = [], [], np.zeros(N), np.zeros(N)
    for T, out in succ.items():
        for n in out:
            if n == 'H':
                bh[idx[T]] += 1 / 3
            elif n == ():
                pass
            elif n in idx:
                rows.append(idx[T])
                cols.append(idx[n])
            else:
                bout[idx[T]] += 1 / 3
    P = sp.csr_matrix((np.full(len(rows), 1 / 3), (rows, cols)), shape=(N, N))
    lu = spl.splu((sp.identity(N, format='csr') - P).tocsc())
    i0 = idx[()]
    e = np.zeros(N)
    e[i0] = 1
    vis = lu.solve(e, trans='T')
    surv, v, PT = [], e.copy(), P.T.tocsr()
    for _ in range(300):
        v = PT @ v
        surv.append(float(v.sum()))
    return dict(N=N, meanexc=float(lu.solve(np.ones(N))[i0]), ph=float(lu.solve(bh)[i0]),
                pout=float(lu.solve(bout)[i0]), pi={t: vis[i] / vis.sum() for t, i in idx.items()},
                surv=surv, succ=succ, dist=dist)


def odds(B):
    t0 = time.time()
    R = model(B)
    print(f"bound {B}: {R['N']} tails; mean excursion from [] {R['meanexc']:.6f} phases; halt {R['ph']:.4e} per "
          f"excursion = hazard {R['ph'] / R['meanexc']:.4e} per phase; leaves the bound {R['pout']:.2e} per excursion "
          f"({time.time() - t0:.0f} s)")
    print("P(excursion lasts more than L phases):",
          ", ".join(f"{L}: {R['surv'][L - 1]:.2e}" for L in (1, 5, 10, 20, 40, 60, 108, 200)))
    return R


ORB = {"9": (9, ()), "11_6": (11, (6,)), "15": (15, ()), "5": (5, ())}


def orbit(o, N, B=36):
    import gmpy2
    from gmpy2 import mpz
    tab, vis, exc, st = {}, collections.Counter(), collections.Counter(), {"cur": 0, "max": 0, "cells": 0}

    def entry(r, T):
        e = tab.get((r, T))
        if e is None:
            base = 3 * (40 + 3 * sum(T) + 3 * len(T)) + r
            s = step(base, T)
            e = tab[(r, T)] = ('H',) if s == 'H' else (3 * s[0] - 8 * base, s[1])
        return e

    def compose(Ml, T, n, idx):
        """n phases from any M = Ml mod 3^n: M_n = (8^n M + C)/3^n; returns (C, T_n)."""
        if n <= 48:
            C, p3, M = mpz(0), mpz(1), Ml
            for i in range(n):
                r = int(M % 3)
                e = entry(r, T)
                if e[0] == 'H':
                    raise SystemExit(f"HALT at phase {idx + i}: M = {r} mod 3, tail {T}")
                vis[(r, T)] += 1
                c, T2 = e
                C, p3, M = 8 * C + c * p3, p3 * 3, (8 * M + c) // 3
                if T2 == ():
                    exc[st["cur"] + 1] += 1
                    st["max"] = max(st["max"], st["cur"] + 1)
                    st["cur"] = 0
                else:
                    st["cur"] += 1
                st["cells"] = max(st["cells"], sum(T2) + len(T2))
                T = T2
            return C, T
        h = n // 2
        C1, T1 = compose(Ml % mpz(3) ** h, T, h, idx)
        Mh = (mpz(8) ** h * Ml + C1) // mpz(3) ** h
        C2, T2 = compose(Mh % mpz(3) ** (n - h), T1, n - h, idx + h)
        return mpz(8) ** (n - h) * C1 + mpz(3) ** h * C2, T2

    M, T = ORB[o]
    M, ph, t0 = mpz(M), 0, time.time()
    while ph < N:
        n = min(1 << 20, N - ph)
        C, T = compose(M % mpz(3) ** n, T, n, ph)
        M = (mpz(8) ** n * M + C) // mpz(3) ** n
        ph += n
    res = {"orbit": o, "phases": ph, "bits": int(M.bit_length()), "T": list(T), "secs": time.time() - t0,
           "vis": [[r, list(t), v] for (r, t), v in vis.items()], "exc": sorted(exc.items()), "st": st}
    R = model(B)
    report(res, R)
    return res


def report(d, R):
    N, pi = d['phases'], R['pi']
    V, Rr, RT = collections.Counter(), collections.Counter(), collections.defaultdict(collections.Counter)
    for r, t, v in d['vis']:
        V[tuple(t)] += v
        Rr[r] += v
        RT[tuple(t)][r] += v
    exc = dict(d['exc'])
    ne = sum(exc.values())
    print(f"orbit {d['orbit']}: {N} phases, no halt; M has {d['bits']} bits; final tail {d['T']}; {len(V)} distinct "
          f"tails, largest {d['st']['cells']} cells")
    print("  M mod 3:", ", ".join(f"{r}: {Rr[r] / N:.6f}" for r in sorted(Rr)))
    print(f"  {ne} excursions from [], mean {N / ne:.5f} phases (model {R['meanexc']:.5f}), longest {d['st']['max']}")
    top = sorted(pi, key=lambda t: -pi[t])[:25]
    chi = sum((V.get(t, 0) - pi[t] * N) ** 2 / (pi[t] * N) for t in top)
    re_, ro = N * (1 - sum(pi[t] for t in top)), N - sum(V.get(t, 0) for t in top)
    chi += (ro - re_) ** 2 / re_
    print(f"  visits to the 25 commonest tails and the rest against the model: chi-square {chi:.1f} on 25 dof")
    for t in top[:8]:
        print(f"    {str(list(t)):18s} orbit {V.get(t, 0) / N:.6f}  model {pi[t]:.6f}")
    w = max((sum((RT[t][r] - sum(RT[t].values()) / 3) ** 2 / (sum(RT[t].values()) / 3) for r in range(3)), t)
            for t in top)
    print(f"  M mod 3 given the tail, 25 commonest tails: largest chi-square {w[0]:.2f} (2 dof) at {list(w[1])}")
    print("  P(excursion > L), orbit / model:", ", ".join(
        f"{L}: {sum(v for k, v in exc.items() if k > L) / ne:.2e} / {R['surv'][L - 1]:.2e}" for L in (1, 5, 10, 20, 30)))


def steer():
    """Choose M mod 3^n one digit at a time along the shortest halting path of tails (breadth first from [])."""
    succ, dist = explore(28)
    par, q, goal = {(): None}, collections.deque([()]), None
    while q and not goal:
        T = q.popleft()
        for m, n in enumerate(succ[T]):
            if n == 'H':
                goal = (T, m)
                break
            if n in succ and n not in par:
                par[n] = (T, m)
                q.append(n)
    T, m = goal
    word = [m]
    while par[T]:
        T, m = par[T]
        word.append(m)
    word.reverse()

    def follow(A):
        M, T = A, ()
        for i, m in enumerate(word):
            if (M - 5) % 3 != m:
                return i
            s = step(M, T)
            if s == 'H':
                return -1
            M, T = s
        return len(word)

    A, f = 5, 0
    while f != -1:
        f = follow(A)
        if f == -1:
            break
        A = next(A + d * 3 ** f for d in (1, 2) if follow(A + d * 3 ** f) in (-1,) or follow(A + d * 3 ** f) > f)
    print(f"shortest halting word from []: {len(word)} phases; A0 = {A} ({A.bit_length()} bits)")
    return A


if __name__ == "__main__":
    sys.set_int_max_str_digits(0)
    cmd = sys.argv[1] if len(sys.argv) > 1 else "odds"
    if cmd == "check":
        import itertools
        sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
        from phig import phiG
        from phimap import norm
        n = bad = 0
        for L in range(6):
            for T in itertools.product(range(6), repeat=L):
                if T and T[-1] == 0:
                    continue
                for M in (60, 61, 62):
                    g, s = phiG(M, T), step(M, T)
                    n += 1
                    ok = (g[0] == 'halt' and s == 'H') or (g[0] == 'ps' and s != 'H' and norm(g[1], g[2]) == norm(*s))
                    bad += not ok
        print(f"block-level step equals py/phig.py on {n - bad} of {n} (M, tail) pairs")
    elif cmd == "odds":
        odds(int(sys.argv[2]) if len(sys.argv) > 2 else 36)
    elif cmd == "orbit":
        res = orbit(sys.argv[2], int(float(sys.argv[3])), int(sys.argv[4]) if len(sys.argv) > 4 else 36)
        json.dump({k: v for k, v in res.items() if k != "vis"}, open(f"orbitstats_{sys.argv[2]}.json", "w"))
    elif cmd == "steer":
        steer()
