"""Search for local rules (see ruletable.py): a rule only names the part of the tape near the head that it reads.

A state is the letter and two lists of tokens, nearest last: a cell '0' or '1', or a run (w, count).  `learnlocal` takes tokens
one after the other into the rule while the machine asks for them (`NeedMore`); what lies behind may be anything, except
if the machine ran past the last token (`end`), when it must be blank.  The rest is as in whole.py, whose symbolic steps are used
here: `chain` joins a sequence of rules that repeats.
"""

import time
from math import gcd

from whole import BIG, NeedConst, NeedDiv, Search, Stuck


class NeedMore(Exception):
    pass


def pattern(toks):
    """The shape of tokens (nearest first)."""
    P = []
    for t in toks:
        if not isinstance(t, str):
            P.append((1, t[0]))
        elif P and P[-1][0] == 0:
            P[-1] = (0, P[-1][1] + t)
        else:
            P.append((0, t))
    return tuple(P)


def small(c):
    """The count if it is a number below BIG (then the run is written as cells), else None."""
    if not isinstance(c, dict):
        return c if c < BIG else None
    return c[-1] if len(c) == 1 and c[-1] < BIG else None


def addf(f, g, m=1):
    """f + m*g, for forms {variable: coefficient}, the constant at -1."""
    r = dict(f)
    for k, c in g.items():
        r[k] = r.get(k, 0) + c * m
        if r[k] == 0 and k != -1:
            del r[k]
    return r


class Local(Search):
    """`turns`: rules go to the next turn at the right (as in whole.py); otherwise to the next sweep, or `cap` steps."""

    pin = False  # may a rule fix a large count?

    def __init__(s, m, turns=True, cap=100):
        super().__init__(m)
        s.turns = turns
        s.cap = cap
        s.all = []
        s.byq = {}  # letter -> rules, newest first
        s.succ = {}  # rule -> rules used after it

    # ---- learning a rule
    def fetch(s, side):
        if not (s.R if side else s.L):
            if s.tail[side]:
                raise NeedMore(side)
            s.end[side] = True
        super().fetch(side)

    def peek(s, buf, rope, k):
        out = buf[::-1][:k]
        for w, n in reversed(rope):
            if len(out) >= k:
                break
            c = n[0] + sum(b * x for b, x in zip(n[1:], s.x))
            out += [int(z) for z in w] * min(c, (k - len(out)) // len(w) + 1)
        for t in reversed(s.tail[1 if rope is s.R else 0]):
            if len(out) >= k:
                break
            if isinstance(t, str):
                out.append(int(t))
            else:
                out += [int(z) for z in t[0]] * min(t[1], (k - len(out)) // len(t[0]) + 1)
        return (out + [0] * k)[:k]

    def flush(s, sd, rope, buf):
        it = [("".join(map(str, reversed(buf[:-64]))), s.one)]
        m = 0
        while rope and m < 12:
            w, n = rope.pop()
            it.append((w, n))
            m += 1
            if any(n[1:]) or n[0] >= BIG:
                break
        new = [(w, n if k else s.one) for k, w, n in s.cside(it, s.end[sd] and not rope)]
        rope += new[::-1]
        buf[:] = buf[-64:]
        s.ops.append(("W", sd, m, new))
        s.fuel -= 200

    def tocross(s):
        while 1:
            side = 1 if s.plain() == "R" else 0
            if s.st[0] >= s.cap:
                return
            s.edge(side)
            if any(o[0] == "X" for o in s.ops):
                return

    def result(s):
        shape = []
        forms = []
        for d, rope, buf in ((0, s.L, s.ll), (1, s.R, s.rr)):
            it = [("".join(map(str, reversed(buf))), s.one)] if buf else []
            a = s.cside(it + rope[::-1], s.end[d])
            shape.append(tuple((k, w) for k, w, n in a))
            forms += [n for k, w, n in a if k]
        return tuple(shape), forms

    def learnlocal(s, q, S):
        take = [0, 0]
        ab = {}  # (side, position) -> (a, P)
        for tries in range(4000):
            toks = [S[d][::-1][: take[d]] for d in (0, 1)]
            runs = [(d, i, t[1]) for d in (0, 1) for i, t in enumerate(toks[d]) if not isinstance(t, str)]
            nv = len(runs)
            s.zero = (0,) * (nv + 1)
            s.one = (1,) + (0,) * nv
            F = []
            s.x = []
            for v, (d, i, c) in enumerate(runs):
                a, P = ab.setdefault((d, i), (c, 0) if c < BIG else (0, 1))
                F.append(tuple([a] + [P if j == v else 0 for j in range(nv)]))
                s.x.append((c - a) // P if P else 0)
            pat = tuple(pattern(t) for t in toks)
            s.tail = [S[d][: len(S[d]) - take[d]] for d in (0, 1)]
            s.end = [False, False]
            s.fresh((q,) + pat, F)
            s.lastR = True
            s.blank = s.tsym = False
            s.tl = 0

            def bump(v, fix):
                d, i, c = runs[v]
                a, P = ab[(d, i)]
                if fix or a + P > c:
                    if c > 400:
                        raise Stuck("fixbig")
                    ab[(d, i)] = (c, 0)
                elif a + P > 300 * max(1, P):
                    raise Stuck("const")
                else:
                    ab[(d, i)] = (a + P, P)

            try:
                if s.turns:
                    s.tosample()
                else:
                    s.tocross()
                D, G = s.result()
                F = [ab[(d, i)] for d, i, c in runs]
                return dict(q=q, P=pat, end=s.end[:], F=F, q2=s.q, D=D, G=G, st=s.st, ops=s.ops)
            except NeedMore as e:
                d = e.args[0]
                T = S[d]
                for n in range(4):  # a run, or up to 4 cells
                    if take[d] == len(T):
                        break
                    run = not isinstance(T[len(T) - 1 - take[d]], str)
                    if run and n:
                        break
                    take[d] += 1
                    if run:
                        break
            except NeedConst as e:
                bump(e.args[0][0], False)
            except NeedDiv as e:
                p, l = e.args
                for v, b in l:
                    d, i, c = runs[v]
                    a, P = ab[(d, i)]
                    P2 = P * (p // gcd(b, p))
                    if P2 > 5000:
                        raise Stuck("div")
                    while a % P2 != c % P2:
                        a += P
                    ab[(d, i)] = (a, P2)
                    if a > c:
                        bump(v, True)
        raise Stuck("tries")

    # ---- using a rule
    def match(s, l, q, S):
        """The counts, and where the tape that is left ends; None if the rule does not fit."""
        if l["q"] != q:
            return None
        cs = []
        cut = []
        for d in (0, 1):
            T = S[d]
            i = len(T)
            for k, w in l["P"][d]:
                if k:
                    i -= 1
                    if i < 0 or isinstance(T[i], str) or T[i][0] != w:
                        return None
                    a, P = l["F"][len(cs)]
                    c = T[i][1]
                    if c < a or ((c - a) % P if P else c != a):
                        return None
                    cs.append(c)
                else:
                    for z in w:
                        i -= 1
                        if i < 0 or T[i] != z:
                            return None
            if l["end"][d] and i:
                return None
            cut.append(i)
        return cs, cut

    def put(s, l, S, cut, cs):
        v = 0
        for d in (0, 1):
            new = []
            for k, w in l["D"][d]:
                if k:
                    c = cs[v]
                    v += 1
                    if small(c) is None:
                        new.append((w, c))
                    else:
                        new += list(w * small(c))
                else:
                    new += list(w)
            S[d][cut[d] :] = new[::-1]

    def iterable(s, l):
        if l["q"] != l["q2"] or l["P"] != l["D"]:
            return None
        d = []
        nv = len(l["F"])
        for i, ((a, P), g) in enumerate(zip(l["F"], l["G"])):
            if g[1:] != tuple(P if j == i else 0 for j in range(nv)):
                return None
            e = g[0] - a
            if e % P if P else e:
                return ("mult", P // gcd(e, P)) if P else None
            d.append(e)
        return d if any(e < 0 for e in d) else None

    def chain(s, seq, q, S):
        """seq of (rule, repeated?) from the state (q, S), as one rule"""
        ab = {}  # (side, position) -> (a, P)
        count = lambda k: S[k[0]][len(S[k[0]]) - 1 - k[1]][1]
        val = lambda f: f[-1] + sum(c * ((count(k) - ab[k][0]) // ab[k][1]) for k, c in f.items() if k != -1)
        for tries in range(300):
            try:
                return s.chain1(seq, q, S, ab, val)
            except NeedConst as e:
                k = e.args[0][0]
                a, P = ab[k]
                more = P << tries // 16 if s.pin else P
                ab[k] = (count(k), 0) if e.args[1] or a + more > count(k) else (a + more, P)
                if ab[k][0] > 2000 and not s.pin:
                    return None
            except NeedDiv as e:
                p, l = e.args
                for k, b in l:
                    c = count(k)
                    a, P = ab[k]
                    P2 = P * (p // gcd(b, p))
                    if P2 > 10**5:
                        if not s.pin:
                            return None
                        ab[k] = (c, 0)
                        continue
                    while a % P2 != c % P2:
                        a += P
                    ab[k] = (a, P2) if a <= c else (c, 0)
        return None

    def chain1(s, seq, q, S, ab, val):
        take = [0, 0]
        end = [False, False]
        st = [[], []]  # the tokens at hand, nearest last, with forms as counts
        qq = q
        total = {-1: 0}
        steps = []

        def more(d):
            k = take[d]
            if k == len(S[d]):
                return False
            t = S[d][len(S[d]) - 1 - k]
            take[d] += 1
            if not isinstance(t, str):
                a, P = ab.setdefault((d, k), (0, 1))
                t = (t[0], {-1: a, (d, k): P} if P else {-1: a})
            st[d].insert(0, t)
            return True

        for id, it in seq:
            l = s.all[id]
            if l["q"] != qq:
                return None
            X = []
            ys = []
            for d in (0, 1):
                for k, w in l["P"][d]:
                    for z in [w] if k else w:
                        if not st[d] and not more(d):
                            return None
                        t = st[d].pop()
                        if not k:
                            if t != z:
                                return None
                            continue
                        if isinstance(t, str) or t[0] != w:
                            return None
                        y = t[1]
                        a, P = l["F"][len(ys)]
                        co = {i: c for i, c in y.items() if i != -1}
                        ys.append(y)
                        if P == 0:
                            if co:
                                raise NeedConst(list(co), 1)
                            if y[-1] != a:
                                return None
                            X.append({-1: 0})
                            continue
                        bad = [(i, c) for i, c in co.items() if c % P]
                        if bad:
                            raise NeedDiv(P, bad)
                        if y[-1] < a:
                            if not co:
                                return None
                            raise NeedConst(list(co), 0)
                        if (y[-1] - a) % P:
                            return None
                        r = {i: c // P for i, c in co.items()}
                        r[-1] = (y[-1] - a) // P
                        X.append(r)
                if l["end"][d]:
                    if st[d] or take[d] < len(S[d]):
                        return None
                    end[d] = True
            if it:
                C = []
                for y, (a, P), e in zip(ys, l["F"], l["d"]):
                    if e < 0:
                        bad = [(i, c) for i, c in y.items() if i != -1 and c % -e]
                        if bad:
                            raise NeedDiv(-e, bad)
                        j = {i: c // -e for i, c in y.items() if i != -1}
                        j[-1] = (y[-1] - a) // -e + 1
                        C.append(j)
                J = min(C, key=lambda f: (val(f), f[-1]))
                for f in C:
                    if any(c > f.get(i, 0) for i, c in J.items() if i != -1):
                        if not s.pin:
                            return None
                        raise NeedConst([i for i in J if i != -1], 1)
                    if J[-1] > f[-1]:
                        z = [i for i, c in f.items() if i != -1 and c > J.get(i, 0)]
                        if not z:
                            return None
                        raise NeedConst(z, 0)
                G = [addf(y, J, e) for y, e in zip(ys, l["d"])]
                total = addf(total, J, l["st"][0])
                steps.append((id, J, None))
            else:

                def sub(f):
                    r = {-1: f[0]}
                    for c, x in zip(f[1:], X):
                        if c:
                            r = addf(r, x, c)
                    return r

                G = [sub(g) for g in l["G"]]
                total = addf(total, sub(l["st"]))
                steps.append((id, None, X))
            for f in G:
                if len(f) > 1 and val(f) < BIG:  # it will be written as cells
                    raise NeedConst([i for i in f if i != -1], 1)
            s.put(l, st, [len(st[0]), len(st[1])], G)
            qq = l["q2"]
        order = [(d, k) for d in (0, 1) for k in range(take[d]) if (d, k) in ab]
        tup = lambda f: tuple([f[-1]] + [f.get(k, 0) for k in order])
        G = [tup(t[1]) for d in (0, 1) for t in reversed(st[d]) if not isinstance(t, str)]
        return dict(
            q=q,
            P=tuple(pattern(S[d][::-1][: take[d]]) for d in (0, 1)),
            end=end,
            F=[ab[k] for k in order],
            q2=qq,
            D=tuple(pattern(st[d][::-1]) for d in (0, 1)),
            G=G,
            st=tup(total),
            seq=[(i, None if J is None else tup(J)) for i, J, _ in steps],
            X=[None if X is None else [tup(f) for f in X] for i, J, X in steps],
        )

    # ---- the run
    def find(s, prev, q, S):
        """A rule that fits, with its counts: first those used after `prev` before."""
        for i in s.succ.get(prev, []):
            m = s.match(s.all[i], q, S)
            if m:
                return s.all[i], m, True
        for l in s.byq.get(q, []):
            m = s.match(l, q, S)
            if m:
                return l, m, False
        return None

    def new(s, l, d):
        l["id"] = len(s.all)
        l["d"] = d if isinstance(d, list) else None
        s.all.append(l)
        s.byq.setdefault(l["q"], []).insert(0, l)

    def learnhere(s, q, S):
        s.fuel = 3000000
        l = s.learnlocal(q, S)
        s.new(l, s.iterable(l))
        return l, s.match(l, q, S), False

    def use(s, l, m, S):
        """Use a rule as often as it can be: the times (None: it cannot be repeated) and the steps."""
        cs, cut = m
        j = s.J(l, cs) if l["d"] else None
        cs, st = s.apply(l, cs, j)
        s.put(l, S, cut, cs)
        return j, st

    def run(s, target, tmax):
        q = 0
        S = [[], []]
        s.n = 0
        s.trace = []
        s.why = "ok"
        t0 = time.time()
        hist = []
        tried = {}
        prev = None
        while s.n < target:
            if len(s.trace) % 64 == 0 and time.time() - t0 > tmax:
                s.why = "time"
                break
            f = s.find(prev, q, S)
            if f is None:
                f = s.learnhere(q, S)
            l, m, known = f
            if not known:
                s.succ.setdefault(prev, []).insert(0, l["id"])
            j, st = s.use(l, m, S)
            q = l["q2"]
            s.n += st
            prev = l["id"]
            s.trace.append((prev, j or 1))
            hist.append((prev, j is not None))
            h = len(hist)
            for p in range(1, min(120, h // 2) + 1):
                if hist[h - p - 1] != hist[-1] or hist[h - p :] != hist[h - 2 * p : h - p]:
                    continue
                if p == 1 and hist[-1][1]:
                    break
                seq = tuple(hist[h - p :])
                if tried.setdefault(seq, 0) == 2:
                    continue
                tried[seq] += 1
                mult = 1
                l = None
                for _ in range(4):
                    l = s.chain(seq * mult, q, S)
                    d = l and s.iterable(l)
                    if isinstance(d, list) or not d or mult * d[1] > 64:
                        break
                    mult *= d[1]
                if l and isinstance(d, list):
                    s.new(l, d)
                    s.succ.setdefault(prev, []).insert(0, l["id"])
                    hist = hist[: h - 2 * p]
                    break
            if len(hist) > 4000:
                hist = hist[-500:]
        s.t = time.time() - t0

    def replay(s, target, uses):
        """Run again with the rules found.  Returns the rules used after each rule, in the order to try them (None: at the
        start), and the steps after each use."""
        q = 0
        S = [[], []]
        n = 0
        prev = None
        seen = {}
        steps = []
        while n < target and len(steps) < uses:
            f = s.find(prev, q, S)
            if f is None:
                f = s.learnhere(q, S)
            l, m, known = f
            if not known:
                s.succ.setdefault(prev, []).append(l["id"])
            seen.setdefault(prev, set()).add(l["id"])
            j, st = s.use(l, m, S)
            q = l["q2"]
            n += st
            prev = l["id"]
            steps.append(n)
        return {p: [i for i in s.succ[p] if i in v] for p, v in seen.items()}, steps
