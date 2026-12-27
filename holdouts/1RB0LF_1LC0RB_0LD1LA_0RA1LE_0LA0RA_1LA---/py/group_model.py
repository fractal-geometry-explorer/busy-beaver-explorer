#!/usr/bin/env python3
"""The large-run model of 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---, and an opponent that looks for a halt in it.

Lengths are real numbers and every parity is a free choice, so the model allows more than the machine does.
State: groups (g_i, d_i), separated by Z or |; group 0 is the root. The region is groups 0..e, up to the first |.
One stage, with t = d_e/2: g_i += t (root 3t) and d_i -= t for i < e; the next group gets g += 1.5 t; group e is
used up and leaves c = g_e + t (root 3t); its outcome (zero, join, split, root) and the pairing of the next segment
are chosen by the opponent. A halt needs d_i < t for some i < e.
V is the longest life of the groups behind: V_i = d_i/2 + V_(i+1) behind |, d_i/2 + Y_(i+1)/2 + 3/4 V_(i+1) behind Z,
with Y the total length. So d_i >= V_(i+1) for every i < e rules out a halt in the next stage.

Seen, not proved: d_i / V_(i+1) stays at 2 or more. With 12 seeds this script reaches 2.05; a search steered by a set of
270 nearly preserved inequalities reached 2.000, and not less.

usage: group_model.py [SEEDS=4] [BEAM=1500] [STAGES=60]
"""
import random
import sys


def successors(G, S):
    """every outcome of one stage; None in place of the state if the machine could halt in it"""
    e = S.index('|') if '|' in S else len(S)
    t = G[e][1] / 2
    if any(d < t - 1e-12 for _, d in G[:e]):
        return [None]
    G = [(g + (3 * t if i == 0 else t), d - t) if i < e else (g, d) for i, (g, d) in enumerate(G)]
    c = G[e][0] + (3 * t if e == 0 else t)
    if len(G) == e + 1:
        G, S = G + [(0., 0.)], S + ['|']
    g, d = G[e + 1]
    G[e + 1] = (g + 1.5 * t, d)
    out = []
    if e:
        out.append((G[:e] + [(0., c)] + G[e + 1:], S[:e - 1] + ['|', 'Z'] + S[e + 1:]))          # zero
    f = e + 1
    while f < len(S) and S[f] == 'Z':
        f += 1
    for m in range(1 << (f - e - 1)):
        R = ['|' if m >> i & 1 else 'Z' for i in range(f - e - 1)] + S[f:]
        out.append((G[:e] + [(c + G[e + 1][0], G[e + 1][1])] + G[e + 2:], S[:e] + R))            # join
        for lead in ([S[:e - 1] + ['|', '|']] if e else [['Z'], ['|']]):                          # split, root
            out.append((G[:e] + [(0., c)] + G[e + 1:], lead + R))
    return out


def ratio(G, S):
    """smallest d_i / V_(i+1) over the groups i < e that must outlive the stage"""
    e = S.index('|') if '|' in S else len(S)
    Y = V = 0.
    best = 99.
    for i in range(len(G) - 1, -1, -1):
        g, d = G[i]
        if i < e and V > 1e-6:
            best = min(best, d / V)
        z = i < len(S) and S[i] == 'Z'
        Y, V = Y + g + d, d / 2 + (Y / 2 + 3 * V / 4 if z else V)
    return best


def hunt(seed, beam, stages):
    """keep the states closest to a halt, with some noise and a cap per shape. returns (halts, smallest ratio)"""
    rng = random.Random(seed)
    states, low, halts = [([(0., 1.)], [])], 99., 0
    for _ in range(stages):
        new = {}
        for G, S in states:
            for s in successors(G, S):
                if s is None:
                    halts += 1
                    continue
                H, T = s
                m = sum(g + d for g, d in H)
                H = [(g / m, d / m) for g, d in H]
                while len(H) > 2 and sum(H[-1]) < 1e-10:
                    H, T = H[:-1], T[:-1]
                if len(H) <= 10:
                    new[''.join(T), tuple(round(x, 10) for p in H for x in p)] = (H, T)
        L = []
        for (shape, _), (H, T) in new.items():
            r = ratio(H, T)
            low = min(low, r)
            L.append((r + rng.random() * (1 + seed % 4), shape, H, T))
        L.sort(key=lambda a: a[0])
        states, count = [], {}
        for _, shape, H, T in L:
            if count.get(shape, 0) < beam // 12 and len(states) < beam:
                count[shape] = count.get(shape, 0) + 1
                states.append((H, T))
    return halts, low


if __name__ == '__main__':
    seeds, beam, stages = [int(a) for a in sys.argv[1:4]] + [4, 1500, 60][len(sys.argv[1:4]):]
    res = [hunt(s, beam, stages) for s in range(seeds)]
    for s, (h, r) in enumerate(res):
        print('seed %d: %d halts, smallest d/V %.4f' % (s, h, r), flush=True)
    assert not sum(h for h, _ in res), 'the opponent found a halt in the model'
    print('no halt; smallest d/V over all seeds %.4f (a halt needs less than 1)' % min(r for _, r in res))
