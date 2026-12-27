#!/usr/bin/env python3
"""Boundary game for 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB (run-level model of c/rsim.cpp).

The tape is  [unknown] W 1^n : W = the known last runs before the tail (at most K of them), the tail = the
maximal suffix of runs equal to 1.  Everything left of W belongs to an adversary: a pass that starts left of
W reaches W in an arbitrary head state, and a run popped from the unknown part has an arbitrary length.
Each pass has a weight, the change of n.  No negative cycle would mean n can never drop by more than a
constant, whatever the rest of the tape does.

    python3 game.py K
"""
import sys
from collections import deque

K = int(sys.argv[1]) if len(sys.argv) > 1 else 3
BIGT = 3 * K + 9
T = 12                      # explicit tail used to run a pass


def norm(v):
    if isinstance(v, tuple):
        return v
    return ('big', v % 3) if v >= BIGT else v


def add(v, c):
    if isinstance(v, tuple):
        return ('big', (v[1] + c) % 3)
    return norm(v + c)


def isbig(v):
    return isinstance(v, tuple)


def pos(v):
    return isbig(v) or v >= 1


P_ALL = list(dict.fromkeys(norm(p) for p in range(0, BIGT + 3)))
P_GE2 = [p for p in P_ALL if isbig(p) or p >= 2]
ENTRIES = [('B', p, 0) for p in P_ALL] + [('B', p, 1) for p in P_GE2] + [('F', 2, 1)]


class NeedPick(Exception):
    pass


def run_pass(prefix, st, p, e, rest, picks):
    """One pass. Returns (out, remaining, halted). out = prefix after the pass with the emitted runs."""
    out = list(prefix)
    picks = list(picks)
    i = 0
    n = len(rest)

    def nxt():
        nonlocal i
        i += 1
        return rest[i - 1] if i <= n else 0

    def peek(j):
        return rest[i + j] if i + j < n else 0

    while True:
        k = nxt()
        if e:
            k = add(k, -1)
            e = 0
        while True:
            if st == 'B':
                if isbig(k):
                    out.append(add(p, 2)); p = 0
                    out.extend([2] * (K + 1))
                    k = k[1]
                while k >= 3:
                    out.append(add(p, 2)); p = 0; k -= 3
                if k == 0:
                    if p == 0:
                        if out:
                            l = out.pop()
                        else:
                            if not picks:
                                raise NeedPick()
                            l = picks.pop(0)
                        p = add(l, 2)
                        break
                    out.append(p)
                    return out, list(rest[i:]), False
                if k == 1:
                    out.append(p); p = 1
                    break
                r1 = peek(0)
                if pos(r1):
                    p = add(p, 4); e = 1
                    break
                if not pos(peek(1)):
                    return out, [], True
                out.append(add(p, 2)); p = 2; nxt(); st = 'F'; e = 1
                break
            else:
                if pos(k):
                    out.append(p); p = 0; k = add(k, -1); st = 'B'
                    continue
                r1 = peek(0)
                if pos(r1):
                    p = add(p, 2); e = 1; st = 'B'
                    break
                if not pos(peek(1)):
                    return out, [], True
                out.append(p); p = 2; nxt(); e = 1; st = 'F'
                break


def successors(node):
    W, mode = node
    W = list(W)
    res = []
    if mode >= 0:
        j = mode
        if j >= 1:
            starts = [(W[:j - 1], ('B', add(W[j - 1], 2), 0), W[j + 1:], 'dot')]
        else:
            starts = [([], ('B', add(a, 2), 0), W[j + 1:], 'dot?') for a in P_ALL]
    else:
        starts = [([], ent, W, 'adv') for ent in ENTRIES if not (ent[2] == 1 and W and W[0] == 0)]
    for prefix, (st, p, e), rest, lab in starts:
        stack = [[]]
        while stack:
            picks = stack.pop()
            try:
                out, remaining, halted = run_pass(prefix, st, p, e, rest + [1] * T, picks)
            except NeedPick:
                if len(picks) >= 3:
                    raise RuntimeError('too many pops')
                for a in P_ALL:
                    stack.append(picks + [a])
                continue
            label = f'{lab}:{st},{p},{e}' + (f' pop{picks}' if picks else '')
            if halted:
                res.append((None, 0, label + ' HALT'))
                continue
            dots = [x for x, v in enumerate(out) if v == 0]
            full = out + remaining
            m = len(full)
            while m > 0 and full[m - 1] == 1:
                m -= 1
            dn = (len(full) - m) - T
            cut = max(0, m - K)
            W2 = tuple(full[cut:m])
            j2 = dots[-1] - cut if dots and dots[-1] < m else -1
            if j2 < 0:
                j2 = -1
            res.append(((W2, j2), dn, label))
    return res


def main():
    starts = [((v,), -1) for v in P_ALL if v != 1]
    nodes = {s: 0 for s in starts}
    edges = {}
    dq = deque(starts)
    halts = []
    while dq:
        nd = dq.popleft()
        succ = successors(nd)
        keep = []
        for nd2, w, lab in succ:
            if nd2 is None:
                halts.append((nd, lab))
                continue
            keep.append((nd2, w, lab))
            if nd2 not in nodes:
                nodes[nd2] = len(nodes)
                dq.append(nd2)
        edges[nd] = keep
    N = len(nodes)
    print('K', K, 'nodes', N, 'edges', sum(len(v) for v in edges.values()), 'halting passes', len(halts))
    for h in halts[:5]:
        print('   halt from', h)
    dist = {nd: 0 for nd in nodes}
    pred = {}
    for it in range(N + 2):
        changed = False
        for nd, succ in edges.items():
            d = dist[nd]
            for nd2, w, lab in succ:
                if d + w < dist[nd2]:
                    dist[nd2] = d + w; pred[nd2] = (nd, w, lab); changed = True
        if not changed:
            print('NO NEGATIVE CYCLE; lowest potential', min(dist.values()))
            return
        if min(dist.values()) < -40:
            break
    cur = min(dist, key=dist.get)
    seen = {}
    path = []
    while cur not in seen and cur in pred:
        seen[cur] = len(path)
        nd, w, lab = pred[cur]
        path.append((nd, w, lab, cur))
        cur = nd
    cyc = path[seen.get(cur, 0):]
    print('NEGATIVE CYCLE of weight', sum(x[1] for x in cyc), 'in', len(cyc), 'passes')
    for nd, w, lab, nd2 in reversed(cyc):
        print('  ', nd, '--', lab, ' dn', w, '-->', nd2)


main()
