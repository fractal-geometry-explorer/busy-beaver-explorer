#!/usr/bin/env python3
"""Inequalities on K neighbouring groups for the large-run model of 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---.

The model is the one of group_model.py: groups (g, d) with separators Z or |, group 0 the root.  One EVENT here is a
whole unwinding: the last group of the region dies, then the group before it, and so on, until a dying group joins the
next one or the root is reached.  All stages in between are composed exactly, so nothing is lost inside an event.

A WINDOW is K neighbouring groups and Y, the total length behind them (2K+1 numbers).  For each pattern of separators,
and with or without the root on top, the reachable windows are enclosed in a convex cone.  An event on a window of K+1
groups is a linear map with a few linear side conditions, so the largest escape from the cones is a linear program.
The program starts from windows of sampled states and adds the points at which windows leave the cones ("growth").
If the growth stopped, the cones would be an invariant, and with  d_i > d_(i+1)/2 + (length behind i+1)/4  on them the
model could never halt.  The margin printed is the smallest value of
(d_i - d_(i+1)/2 - (length behind i+1)/4) / (length behind i's g).

Side conditions used: the part of an unwinding below the window lasts at most half the length there.

usage: neighbour_region.py K [STEPS=6] [SAMPLES=60] [FACETS=150]      needs numpy, scipy; K = 2 or 3; about a minute
"""
import itertools
import os
import random
import sys
import time
from collections import defaultdict
from multiprocessing import Pool

import numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from group_model import successors  # noqa: E402

K = int(sys.argv[1]) if len(sys.argv) > 1 else 3
STEPS, SAMPLES, FACETS = [int(a) for a in sys.argv[2:5]] + [6, 60, 150][len(sys.argv[2:5]):]
DIM = 2 * K + 1
RAY = np.eye(DIM)[:1]            # a larger first g never hurts: every cone contains this ray
NORM = np.array([0.] + [1.] * (DIM - 1))
TOL = 5e-4


def events():
    """(name, class after, number of variables, [(class, map)] before, map after, side conditions >= 0)"""
    out = {}
    size = 2 * K + 4
    var = lambda i: np.eye(size)[i]  # noqa: E731

    def add(name, posts, n, pres, post, ge):
        for p in posts:
            e = (name, p, n, [(c, np.array(m)[:, :n]) for c, m in pres], np.array(post)[:, :n],
                 np.array(ge)[:, :n] if ge else np.zeros((0, n)))
            out.setdefault((p, n, tuple((c, m.tobytes()) for c, m in e[3]), e[4].tobytes(), e[5].tobytes()), e)

    flat = lambda groups, rest: [x for g in groups for x in g] + [rest]  # noqa: E731
    words = lambda opts: [''.join(w) for w in itertools.product(*opts)]  # noqa: E731
    lower = lambda c: 'ZB' if c == 'Z' else 'B'  # noqa: E731
    for root in (0, 1):
        r = '0' if root else ''
        for w in ([K + 1, K] if root else [K + 1]):
            groups, rest = [(var(2 * i), var(2 * i + 1)) for i in range(w)], var(2 * w)
            gain = lambda i: 3 if root and i == 0 else 1  # noqa: E731,B023
            for seps in words(['ZB'] * (w - 1)):
                e = seps.find('B') if 'B' in seps else w - 1
                if w == K + 1:
                    pres = [(seps[:-1] + r, flat(groups[:K], groups[K][0] + groups[K][1] + rest)),
                            (seps[1:], flat(groups[1:], rest))]
                else:
                    pres = [(seps + r, flat(groups, rest))]
                for below in ([0, 1] if 'B' not in seps else [0]):
                    n, t = 2 * w + 1 + below, var(2 * w + 1) if below else np.zeros(size)
                    ge = [rest / 2 - t, groups[-1][1] - t] if below else []
                    if below and w == K + 1:           # the first K groups all survive the event
                        add('survive', [seps[:-1] + r], n, pres,
                            flat([(g + gain(i) * t, d - t) for i, (g, d) in enumerate(groups[:K])],
                                 groups[K][0] + groups[K][1] + rest + t / 2), [groups[K][1] / 2 + rest / 4 - t])
                    gr, y = [list(g) for g in groups], rest + t / 2
                    for i in range(e + 1):
                        gr[i] = [gr[i][0] + gain(i) * t, gr[i][1] - t]
                    for j in range(e, -1, -1):         # group j dies
                        q = gr[j][1] / 2
                        for i in range(j):
                            gr[i] = [gr[i][0] + gain(i) * q, gr[i][1] - q]
                        c = gr[j][0] + gain(j) * q
                        gr[j] = [np.zeros(size), c]
                        if j + 1 < w:
                            gr[j + 1][0] = gr[j + 1][0] + 1.5 * q
                        else:
                            y = y + 1.5 * q
                        free = ['ZB' if i <= e else lower(seps[i]) for i in range(w - 1)]
                        if j + 1 < w == K + 1:         # and joins the next one
                            add('join', [seps[:j] + s + r for s in words(free[j + 1:])], n, pres,
                                flat(gr[:j] + [[c + gr[j + 1][0], gr[j + 1][1]]] + gr[j + 2:], y), ge)
                    if root and w == K:
                        add('root', [s + r for s in words(free)], n, pres, flat(gr, y), ge)
                    if w == K + 1:                     # all return; the first group has fed the second
                        add('return', words(free[1:]), n, pres, flat(gr[1:], y), ge)
    for s in words(['ZB'] * (K - 1)):                  # a join may turn a Z further on into |
        v = [var(i) for i in range(DIM)]
        add('lower', [q for q in words(map(lower, s)) if q != s], DIM, [(s, v)], v, [])
    return list(out.values())


EVENTS = events()
CLASSES = [''.join(s) + r for s in itertools.product('ZB', repeat=K - 1) for r in ('', '0')]


def windows(G, S):
    G, S = list(G) + [(0., 0.)] * K, [c.replace('|', 'B') for c in S] + ['B'] * K
    behind = [0.] * (len(G) + 1)
    for i in range(len(G) - 1, -1, -1):
        behind[i] = behind[i + 1] + sum(G[i])
    return [(''.join(S[i:i + K - 1]) + ('' if i else '0'), [z for g in G[i:i + K] for z in g] + [behind[i + K]])
            for i in range(len(G) - K)]


def sample(seed):
    """windows at the ends of events, on a beam that keeps states extreme in one random direction"""
    rng, nr = random.Random(seed), np.random.default_rng(seed)
    cl, u = CLASSES[seed % len(CLASSES)], nr.normal(size=DIM)
    u[0] = abs(u[0])
    states, seen = [([(0., 1.)], [])], defaultdict(list)
    for _ in range(35):
        new = {}
        for G, S in states:
            e = S.index('|') if '|' in S else len(S)
            for n, s in enumerate(successors(G, S)):
                assert s is not None, 'the model halts'
                m = sum(g + d for g, d in s[0])
                H, T = [(g / m, d / m) for g, d in s[0]], s[1]
                while len(H) > 2 and sum(H[-1]) < 1e-10:
                    H, T = H[:-1], T[:-1]
                done = e == 0 or (n > 0 and (n - 1) % 2 == 0)      # root or join: the event is over
                if len(H) <= 8:
                    new[''.join(T), tuple(round(x, 8) for p in H for x in p)] = (H, T, done)
        scored = []
        for H, T, done in new.values():
            ws = windows(H, T)
            if done:
                for c, p in ws:
                    seen[c].append(p)
            v = [float(np.dot(u, p)) for c, p in ws if c == cl]
            scored.append(((min(v) if v else 9) + rng.random() * .15 * (seed % 5), ''.join(T), H, T))
        scored.sort(key=lambda a: a[0])
        states, count = [], defaultdict(int)
        for _, shape, H, T in scored:
            if count[shape] < 15 and len(states) < 80:
                count[shape] += 1
                states.append((H, T))
    W = np.c_[np.random.default_rng(0).normal(size=(DIM, 800)), u]
    W[0] = abs(W[0])
    res = {}
    for c, a in seen.items():
        a = np.array(a)
        a = a[a @ NORM > 1e-6]
        if len(a):
            a /= (a @ NORM)[:, None]
            res[c] = a[np.unique((a @ W).argmin(0))]
    return res


def complete(X):
    """separators before empty groups are free, and a Z may be lowered"""
    Y = {c: [a] for c, a in X.items()}
    for c, a in X.items():
        for v in range(1, K):
            z = a[a[:, 2 * v:].sum(1) < 1e-6]
            for q in itertools.product('ZB', repeat=K - v):
                Y[c[:v - 1] + ''.join(q) + c[K - 1:]].append(z)
    Y = {c: np.vstack(a) for c, a in Y.items()}
    Z = {c: [a] for c, a in Y.items()}
    for c, a in Y.items():
        if c[-1] != '0':
            for q in itertools.product(*['ZB' if x == 'Z' else 'B' for x in c]):
                Z[''.join(q)].append(a)
    return {c: np.unique((lambda b: b / (b @ NORM)[:, None])(np.vstack(a)).round(7), axis=0) for c, a in Z.items()}


def faces(a):
    b = np.vstack([a, RAY])
    b = b / b.sum(1, keepdims=True)
    for o in ('Qt', 'Qt Q12', 'QJ'):
        try:
            H = ConvexHull(b[:, :-1], qhull_options=o)
            break
        except Exception:
            pass
    q = H.equations
    h = np.hstack([-q[:, :-1] - q[:, -1:], -q[:, -1:]])
    v = H.vertices
    return np.unique((h / np.abs(h).max(1, keepdims=True)).round(7), axis=0), a[v[v < len(a)]]


def escapes(job):
    """for each face: the window after the event that lies farthest outside of it"""
    k, T, X = job
    _, post, n, pres, P, side = EVENTS[k]
    gens = [np.vstack([X[c], RAY]) for c, _ in pres]
    tot, o, eq = n + sum(map(len, gens)), n, []
    for (_, m), x in zip(pres, gens):
        R = np.zeros((DIM, tot))
        R[:, :n], R[:, o:o + len(x)] = m, -x.T
        eq.append(R)
        o += len(x)
    eq = np.vstack(eq + [np.r_[NORM @ P, np.zeros(tot - n)]])
    ub = np.hstack([-side, np.zeros((len(side), tot - n))]) if len(side) else None
    res = []
    for t in T:
        r = linprog(np.r_[t @ P, np.zeros(tot - n)], A_ub=ub, b_ub=np.zeros(len(side)) if len(side) else None, A_eq=eq,
                    b_eq=np.r_[np.zeros(len(eq) - 1), 1.], method='highs')
        if r.status == 0 and (X[post] @ t).min() - r.fun > TOL:
            res.append(((X[post] @ t).min() - r.fun, post, np.maximum(P @ r.x[:n], 0)))
    return res


def margin(X):
    return min((a[:, 1] - a[:, 3] / 2 - a[:, 4:].sum(1) / 4).min() for a in X.values())


if __name__ == '__main__':
    t0, rng = time.time(), np.random.default_rng(0)
    W = np.random.default_rng(5).normal(size=(DIM, 1500))
    W /= np.linalg.norm(W, axis=0)
    W[0] = abs(W[0])
    with Pool() as pool:
        got = pool.map(sample, range(SAMPLES), chunksize=1)
        X = complete({c: np.vstack([g[c] for g in got if c in g]) for c in CLASSES})
        print('K = %d: %d kinds of event, %d classes; start: margin %.4f (%.0f s)' % (K, len(EVENTS), len(CLASSES),
                                                                                 margin(X), time.time() - t0))
        for step in range(1, STEPS + 1):
            F = {}
            for c, (h, v) in zip(X, pool.map(faces, list(X.values()), chunksize=1)):
                F[c], X[c] = h, v
            old = {c: (a @ W).min(0) for c, a in X.items()}
            jobs = []
            for k, e in enumerate(EVENTS):
                T = F[e[1]]
                T = T[rng.choice(len(T), FACETS, replace=False)] if len(T) > FACETS else T
                jobs += [(k, T[z::4], X) for z in range(4) if len(T[z::4])]
            found = defaultdict(list)
            for res in pool.imap_unordered(escapes, jobs):
                for d, c, q in res:
                    found[c].append((d, q))
            worst = max([d for a in found.values() for d, _ in a], default=0.)
            for c, a in found.items():
                pts = []
                for d, q in sorted(a, key=lambda x: -x[0]):
                    if all(np.abs(q - p).max() > .003 for p in pts):
                        pts.append(q)
                    if len(pts) == 30:
                        break
                X[c] = np.vstack([X[c], pts])
            X = complete(X)
            grow = np.concatenate([old[c] - (X[c] @ W).min(0) for c in X])
            print('step %d: largest escape %.4f, growth over %d directions: sum %.3f, largest %.4f; margin %.4f (%.0f s)'
                  % (step, worst, len(grow), grow.sum(), grow.max(), margin(X), time.time() - t0), flush=True)
            if not found:
                print('no escape found among the faces tried')
                break
            if margin(X) <= 0:
                print('the cones now contain a window from which a halt is possible: K = %d is not enough' % K)
                break
