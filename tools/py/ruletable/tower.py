"""Towers of local rules (see ruletable.py), for counters.

To fill k + 1 digits a counter fills k digits, carries, and fills k digits again.  So a pair of rules that is used one after the
other often is joined to one rule (`Local.chain`), which can be part of a pair again: about one rule for each digit and
each way to stand next to it, instead of 2^k uses.  Of the rules that fit, the one that saved most steps is tried first.
"""

import time

from local import Local
from whole import NeedConst, NeedDiv


def subst(f, X):
    """The form f with the forms X put for its variables."""
    r = [f[0]] + [0] * (len(X[0]) - 1 if X else 0)
    for c, x in zip(f[1:], X):
        if c:
            for i, v in enumerate(x):
                r[i] += c * v
    return tuple(r)


class Tower(Local):
    """`need`: how often a pair must come up before it is joined; `cells`: the longest stretch of tape for a rule;
    `again`: how often the run is done again to join more pairs, until it takes less than `enough` uses."""

    def __init__(s, m, need=2, cells=2000, again=12, enough=2000):
        super().__init__(m, turns=False)
        s.need = need
        s.cells = cells
        s.again = again
        s.enough = enough
        s.inlist = {}  # rule -> the rules it was used after

    def rank(s, i):
        return s.all[i]["est"], i

    def new(s, l, d, est=0):
        super().new(l, d)
        l["est"] = est
        s.place(s.byq[l["q"]], s.byq[l["q"]].pop(0), lambda x: (x["est"], x["id"]))

    def place(s, L, x, rank):
        k = 0
        while k < len(L) and rank(L[k]) > rank(x):
            k += 1
        L.insert(k, x)

    def after(s, p, i):
        """Rule i was used, or can be, after rule p."""
        L = s.succ.setdefault(p, [])
        if i not in L:
            s.place(L, i, s.rank)
            s.inlist.setdefault(i, set()).add(p)

    def pair(s, a, b, S):
        """Join the last two uses, a and b, which led to S."""
        S = [S[0][:], S[1][:]]
        for u in (b, a):
            for d in (0, 1):
                S[d][u["cut"][d] :] = u["old"][d]
        l = s.chain((a["use"], b["use"]), a["q"], S)
        if l is None or sum(len(w) for p in l["P"] for k, w in p) > s.cells:
            return
        key = l["q"], l["P"], tuple(l["F"]), tuple(l["end"])
        if key in s.made:
            return
        s.made.add(key)
        s.new(l, s.iterable(l), a["st"] + b["st"])
        for p in list(s.inlist.get(a["use"][0], ())):
            s.after(p, l["id"])

    def run(s, target, tmax):
        """Run as far as `tmax` seconds allow, then run the same steps again, joining more pairs, while that saves uses."""
        t0 = time.time()
        s.why = "ok"
        s.made = set()
        s.count = {}
        s.walk(target, t0 + tmax)
        n = s.n
        s.pin = True  # the same counts come again now
        for _ in range(s.again):
            old = s.trace
            if len(old) < s.enough:
                break
            s.walk(n, t0 + 6 * tmax)
            if s.n < n:  # no time for the whole run
                s.trace = old
            if len(s.trace) > 0.9 * len(old):
                break
        s.n = n
        s.t = time.time() - t0

    def walk(s, target, end):
        """Run from the blank tape for `target` steps, or up to the time `end`, and join pairs on the way."""
        q = 0
        S = [[], []]
        s.n = 0
        s.trace = []
        prev = None
        a = None
        while s.n < target:
            if len(s.trace) % 64 == 0 and time.time() > end:
                s.why = "time"
                break
            l, m, known = s.find(prev, q, S) or s.learnhere(q, S)
            if not known:
                s.after(prev, l["id"])
            cut = m[1]
            b = dict(q=q, cut=cut, old=[S[d][cut[d] :] for d in (0, 1)])
            j, b["st"] = s.use(l, m, S)
            b["use"], b["j"] = (l["id"], j is not None), j
            q = l["q2"]
            s.n += b["st"]
            prev = l["id"]
            s.trace.append((prev, j or 1))
            if a and not (a["use"][1] and a["use"][0] == prev):
                key = (a["use"], a["j"], b["use"], b["j"]) if s.pin else (a["use"], b["use"])
                c = s.count[key] = s.count.get(key, 0) + 1
                if c == s.need or c > s.need and c % 16 == 0 and c < 200:
                    s.pair(a, b, S)
            a = b

    def replay(s, target, uses):
        q = 0
        S = [[], []]
        n = 0
        prev = None
        seen = {}
        steps = []
        while n < target and len(steps) < uses:
            l, m, known = s.find(prev, q, S) or s.learnhere(q, S)
            if not known:
                s.after(prev, l["id"])
            seen.setdefault(prev, set()).add(l["id"])
            j, st = s.use(l, m, S)
            q = l["q2"]
            n += st
            prev = l["id"]
            steps.append(n)
        return {p: [i for i in s.succ[p] if i in v] for p, v in seen.items()}, steps

    def holds(s, l, seq):
        """Does the chain seq give rule l?  (A count that is a fixed small number inside l turns into cells, but in a link of l,
        where it is open, it does not.)"""
        S = [[], []]
        ab = {}
        F = iter(l["F"])
        for d in (0, 1):
            toks = []
            for k, w in l["P"][d]:
                if k:
                    a, P = ab[(d, len(toks))] = next(F)
                    toks.append((w, a + 1000 * P))
                else:
                    toks += w
            S[d] = toks[::-1]
        count = lambda k: S[k[0]][len(S[k[0]]) - 1 - k[1]][1]
        val = lambda f: f[-1] + sum(c * ((count(k) - ab[k][0]) // ab[k][1]) for k, c in f.items() if k != -1)
        try:
            r = s.chain1([(i, J is not None) for i, J in seq], l["q"], S, ab, val)
        except (NeedConst, NeedDiv):
            return False
        return r is not None and all(r[x] == l[x] for x in ("P", "D", "G", "st")) and r["seq"] == seq

    def flatten(s, use):
        """The rules needed for those in `use`, with every rule that only one chain needs, once, written out in that chain."""
        need = set(use)
        ref = {}
        for l in reversed(s.all):
            if l["id"] in need:
                for i, J in l.get("seq", []):
                    need.add(i)
                    ref[i] = ref.get(i, 0) + (2 if J else 1)
        gone = {i for i in need if i not in use and ref[i] == 1 and "seq" in s.all[i]}
        res = {}

        def flat(l):
            out = []
            for (c, J), X in zip(l["seq"], l["X"]):
                if c in gone:
                    for c2, J2, X2 in flat(s.all[c]):
                        out.append((c2, J2 and subst(J2, X), X2 and [subst(f, X) for f in X2]))
                else:
                    out.append((c, J, X))
            return out

        todo = sorted(need - gone)
        while todo:
            l = s.all[todo.pop()]
            if "seq" not in l:
                res[l["id"]] = None
                continue
            seq = [(c, J) for c, J, X in flat(l)]
            if not s.holds(l, seq):
                seq = l["seq"]
                for i, J in seq:
                    if i in gone:
                        gone.remove(i)
                        todo.append(i)
            res[l["id"]] = seq
        return {i: res[i] for i in sorted(res)}
