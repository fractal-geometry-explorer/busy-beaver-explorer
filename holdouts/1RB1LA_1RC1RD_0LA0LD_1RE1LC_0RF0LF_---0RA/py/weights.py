#!/usr/bin/env python3
"""Can window weights bound what the left part of 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA destroys?  (Needs scipy.)

Give every group of K + 1 neighbouring cells between the two far ends a weight >= 0 (separate weights left and right of the
head, 0 on blank tape) and every local situation of the closure in wall.py a number, and ask that
    D - (sum of the weights) - (number of the situation)
falls by at most e each time the head enters the wall.  A linear program finds the least e.  If it were 0 or less, D could
only fall by the weight of the left part, so by a fixed amount per cell.  With all weights 0 the least e is the largest mean
loss of D over a cycle of local situations.

  python3 weights.py K         the least e, with and without weights, on the whole closure
  python3 weights.py K inner   the same, leaving out the situations with K - 1 blank cells in a row left of the head
"""
import sys

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

import wall


def edges(k, inner):
    """(situation, next one, change of D, does the head enter the wall, {group: change of its number})"""
    seen, far_l, far_r = wall.closure(k)
    pad = "_" * (k + 1)
    blank = "0" * (k - 1)
    for c in seen:
        st, l, x, r = c
        if inner and blank in l:
            continue
        w, d, n = wall.TR[st, int(x)]
        w = str(w)
        out = []
        if d == -1:
            for f in far_l[l]:
                out.append(((n, f + l[:-1], l[-1], (w + r)[:-1]), 0, [("r", w + r)], [("l", f + l)]))
        elif r[0] not in wall.MODES:
            for f in far_r[r]:
                out.append(((n, l[1:] + w, r[0], r[1:] + f), 0, [("l", l + w)], [("r", r + f)]))
        else:
            g = l + w
            kept, front, mode, dd, q = wall.enter(r[0], n, g)
            plus = [("l", g)] + [("l", kept[i - k:i + 1]) for i in range(len(g), len(kept))]
            right = front + mode
            plus += [("r", (right[i:] + pad)[:k + 1]) for i in range(len(front))]
            words = [kept if len(kept) > len(g) else g]
            beyond = len(words[0]) - len(kept)
            while len(words[0]) - beyond < k + 1:
                words = [f + v for v in words for f in far_l[v[:k]]]
            for v in words:
                e = len(v) - beyond
                out.append(((q, v[e - 1 - k:e - 1], v[e - 1], (right + pad)[:k]), dd, plus,
                            [("l", v[i - k:i + 1]) for i in range(e - 1, len(v))]))
        for c2, dd, plus, minus in out:
            assert c2 in seen
            if inner and blank in c2[1]:
                continue
            count = {}
            for group, sign in [(g, 1) for g in plus] + [(g, -1) for g in minus]:
                if group != ("l", "0" * (k + 1)):
                    count[group] = count.get(group, 0) + sign
            yield c, c2, dd, d == 1 and r[0] in wall.MODES, count


def least(rows, weights):
    var, i, j, v, b = {"e": 0}, [], [], [], []
    for n, (c, c2, dd, enters, count) in enumerate(rows):
        a = {} if c == c2 else {c2: 1, c: -1}
        if weights:
            a.update((g, x) for g, x in count.items() if x)
        if enters:
            a["e"] = -1
        for name, x in a.items():
            i.append(n)
            j.append(var.setdefault(name, len(var)))
            v.append(x)
        b.append(dd)
    cost = np.zeros(len(var))
    cost[0] = 1
    bounds = [(0, None) if name[0] in ("l", "r") else (None, None) for name in var]
    res = linprog(cost, sp.csr_matrix((v, (i, j)), shape=(len(b), len(var))), b, bounds=bounds, method="highs-ipm")
    return res.fun if res.status == 0 else res.message


if __name__ == "__main__":
    rows = list(edges(int(sys.argv[1]), sys.argv[2:] == ["inner"]))
    print(len(rows), "steps; least e with all weights 0:", least(rows, False), "; with the best weights:", least(rows, True))
