"""Search for rules about whole tapes (see ruletable.py).

`Search` runs the machine from the blank tape.  Between two turns at the right end the tape is written in a canonical form: a
shape (words, and runs with open counts) and the list of counts.  At a shape and counts that no rule covers, `learn`
runs the machine to the next turn with linear forms a + P*x for the counts, making a and P larger when a move needs
it, and so finds a rule for all x.  When a sequence of rules repeats with constant changes of the counts, `compose` joins it to
one rule, which can then be used many times at once (rules used many times can be part of a sequence too).
"""

import time
from math import gcd

BIG = 8


class NeedDiv(Exception):
    pass


class NeedConst(Exception):
    pass


class Halt(Exception):
    pass


class Stuck(Exception):
    pass


def parse(m):
    d = {}
    for i, s in enumerate(m.split("_")):
        for j in (0, 1):
            t = s[3 * j : 3 * j + 3]
            d[(i, j)] = None if t[2] in "-Z" or t[0] == "-" else (int(t[0]), t[1] == "R", "ABCDEF".index(t[2]))
    return d


def root(w):
    n = len(w)
    for p in range(1, n // 2 + 1):
        if n % p == 0 and w[:p] * (n // p) == w:
            return w[:p]
    return w


def minrot(w):
    return min(range(len(w)), key=lambda i: w[i:] + w[:i])


def ladd(x, y):
    return tuple(p + q for p, q in zip(x, y))


class Search:
    def __init__(s, m):
        s.m = m
        s.d = parse(m)
        s.rules = {0: {}, 1: {}}
        s.rl = []
        s.fails = set()
        s.shapes = {}
        s.shl = []
        s.lem = {}
        s.nl = 0
        s.fuel = 3000000
        s.all = []

    # ---- symbolic executor
    def fresh(s, shape, forms):
        q, LS, RS = shape
        i = 0
        out = []
        for S in (LS, RS):
            t = []
            for kind, w in S:
                if kind:
                    t.append((w, forms[i]))
                    i += 1
                else:
                    t.append((w, s.one))
            t.reverse()
            out.append(t)
        s.L, s.R = out
        s.ll = []
        s.rr = []
        s.q = q
        s.st = s.zero
        s.ops = []

    def plain(s):
        d = s.d
        ll = s.ll
        rr = s.rr
        q = s.q
        n = 0
        while rr:
            a = rr.pop()
            t = d[(q, a)]
            if t is None:
                raise Halt()
            w, r, p = t
            if r:
                ll.append(w)
            else:
                if not ll:
                    rr.append(a)
                    s.q = q
                    s.add(n)
                    s.ops.append(("P", n)) if n else 0
                    return "L"
                b = ll.pop()
                rr.append(w)
                rr.append(b)
            q = p
            n += 1
            if n > 200000:
                raise Stuck("plain")
        s.q = q
        s.add(n)
        s.ops.append(("P", n)) if n else 0
        return "R"

    def add(s, n):
        s.st = (s.st[0] + n,) + s.st[1:]
        s.fuel -= n + 5
        if s.fuel < 0:
            raise Stuck("fuel")

    def peek(s, buf, rope, k):
        out = buf[::-1][:k]
        i = len(rope) - 1
        while len(out) < k:
            if i < 0:
                out += [0] * (k - len(out))
                break
            w, n = rope[i]
            i -= 1
            c = n[0] + sum(b * x for b, x in zip(n[1:], s.x))
            c = min(c, (k - len(out)) // len(w) + 1)
            out += [int(z) for z in w] * c
        return out[:k]

    def fetch(s, side):
        rope, buf = (s.R, s.rr) if side else (s.L, s.ll)
        s.ops.append(("F", side))
        s.fuel -= 5
        if not rope:
            buf[:0] = [0] * 8
            return
        w, n = rope.pop()
        if not any(n):
            return
        if n[0] < 1:
            rope.append((w, n))
            raise NeedConst([i for i, b in enumerate(n[1:]) if b], 0)
        buf[:0] = [int(z) for z in reversed(w)]
        n = (n[0] - 1,) + n[1:]
        if any(n):
            rope.append((w, n))

    def learnrule(s, side, trail, w):
        """run of w ahead (10 copies), trail behind (nearest first; for side 0 trail starts at the head)"""
        KR = 10
        lw = len(w)
        tot = KR * lw
        W = [int(z) for z in w] * KR
        ahead = W[::-1]
        behind = trail[::-1]
        if side:
            ll, rr = behind, ahead
        else:
            ll, rr = ahead, behind
        q = s.q
        q0 = q
        n = 0
        mn = len(behind)
        d = s.d
        # mn = least length of behind
        for _ in range(60000):
            if not rr:
                return None
            a = rr.pop()
            t = d[(q, a)]
            if t is None:
                return None
            wr, r, p = t
            if r:
                ll.append(wr)
            else:
                if not ll:
                    return None
                b = ll.pop()
                rr.append(wr)
                rr.append(b)
            q = p
            n += 1
            if side:
                al = len(rr)
                bl = len(ll)
                moved = r == 1
            else:
                al = len(ll)
                bl = len(rr)
                moved = r == 0
            # cells of behind touched
            touched = bl if side else bl
            if side:
                if not r:
                    mn = min(mn, bl)  # head now at cell bl of original (that cell is in rr)
            else:
                if r:
                    mn = min(mn, bl)
            if al < tot and al % lw == 0 and q == q0 and moved:
                P = (tot - al) // lw
                D = len(trail) - mn
                if side == 0:
                    D = max(D + 0, 1)
                beh = (ll if side else rr)[::-1]
                if D <= len(trail) and beh[:D] == trail[:D] and len(beh) == len(trail) + P * lw:
                    v = beh[D : D + P * lw]
                    # check: run exact
                    if s.checkrule(side, q0, trail[:D], w, P, v, n):
                        return (tuple(trail[:D]), P, "".join(map(str, v)), n)
        return None

    def checkrule(s, side, q0, u, w, P, v, n):
        A = ([int(z) for z in w] * P)[::-1]
        B = list(u)[::-1]
        ll, rr = (B, A) if side else (A, B)
        q = q0
        d = s.d
        for _ in range(n):
            if not rr:
                return False
            a = rr.pop()
            t = d[(q, a)]
            if t is None:
                return False
            wr, r, p = t
            if r:
                ll.append(wr)
            else:
                if not ll:
                    return False
                b = ll.pop()
                rr.append(wr)
                rr.append(b)
            q = p
        beh = (ll if side else rr)[::-1]
        al = rr if side else ll
        return q == q0 and not al and beh == list(u) + list(v)

    def cross(s, side, rule):
        u, P, v, st, idx = rule
        rope, buf = (s.L, s.ll) if side else (s.R, s.rr)  # behind
        ah = s.R if side else s.L
        w, n = ah[-1]
        bad = [i for i, b in enumerate(n[1:]) if b % P]
        if bad:
            raise NeedDiv(P, [(i, n[1 + i]) for i in bad])
        ah.pop()
        k = tuple(b // P for b in n)
        if n[0] % P:
            ah.append((w, (n[0] % P,) + s.zero[1:]))
        rest = buf[: len(buf) - len(u)]
        if rest:
            rope.append(("".join(map(str, reversed(rest))), s.one))
        vr = root(v)
        mm = len(v) // len(vr)
        rope.append((vr, tuple(mm * b for b in k)))
        buf[:] = list(reversed(u))
        s.st = tuple(a + b * st for a, b in zip(s.st, k))
        s.ops.append(("X", side, idx))
        s.fuel -= 20

    def flush(s, sd, rope, buf):
        it = [("".join(map(str, reversed(buf[:-64]))), s.one)]
        m = 0
        while rope and m < 12:
            w, n = rope.pop()
            it.append((w, n))
            m += 1
            if any(n[1:]) or n[0] >= BIG:
                break
        t = s.cside(it, not rope)
        new = [(w, n if k else s.one) for k, w, n in t]
        rope += new[::-1]
        buf[:] = buf[-64:]
        s.ops.append(("W", sd, m, new))
        s.fuel -= 200

    def edge(s, side):
        ah = s.R if side else s.L
        rope, buf = (s.L, s.ll) if side else (s.R, s.rr)
        if len(buf) > 160:
            s.flush(1 - side, rope, buf)
        if not ah:
            s.fetch(side)
            s.blank |= side == 0
            return
        w, n = ah[-1]
        var = any(n[1:])
        if not any(n):
            s.fetch(side)
            return
        if var or n[0] * len(w) >= 6 and n[0] >= 3:
            rs = s.rules[side].setdefault((s.q, w), [])
            for r in rs:
                if (var or n[0] >= r[1]) and tuple(s.peek(buf, rope, len(r[0]))) == r[0]:
                    break
            else:
                r = None
                tr = s.peek(buf, rope, 256)
                key = (side, s.q, w, tuple(tr[:128]))
                if key not in s.fails:
                    g = s.learnrule(side, tr, w)
                    if g:
                        r = g + (len(s.rl),)
                        s.rl.append((side, s.q, w) + g)
                        rs.append(r)
                        if not (var or n[0] >= r[1]):
                            r = None
                    else:
                        s.fails.add(key)
            if r:
                while len(buf) < len(r[0]):
                    s.fetch(1 - side)
                s.cross(side, r)
                if side == 0:
                    s.tl += len(w) * (n[0] + sum(b * x for b, x in zip(n[1:], s.x)))
                return
        if side == 0:
            s.tl += len(w)
        s.fetch(side)

    def tosample(s):
        first = True
        while 1:
            e = s.plain()
            if e == "R":
                if not s.lastR and (s.blank or s.tsym or s.tl >= 48):
                    s.lastR = True
                    s.blank = s.tsym = False
                    s.tl = 0
                    return
                s.lastR = True
                s.tl = 0
                s.tsym = False
                s.edge(1)
            else:
                s.lastR = False
                s.edge(0)

    # ---- canonical form
    def canon(s):
        out = []
        forms = []
        for rope, buf in ((s.L, s.ll), (s.R, s.rr)):
            it = [("".join(map(str, reversed(buf))), s.one)] if buf else []
            it += rope[::-1]
            a = s.cside(it)
            out.append(tuple((k, w) for k, w, n in a))
            forms += [n for k, w, n in a if k]
        return (s.q, out[0], out[1]), forms

    def cside(s, it, end=True):
        # tokens: [0,cells] or [1,w,n]
        T = []

        def cells(x):
            if not x:
                return
            if T and T[-1][0] == 0:
                T[-1][1] += x
            else:
                T.append([0, x])

        for w, n in it:
            if not any(n[1:]) and (n[0] < BIG or n[0] * len(w) < BIG):
                cells(w * n[0])
                continue
            r = root(w)
            if r != w:
                n = tuple(b * (len(w) // len(r)) for b in n)
                w = r
            o = minrot(w)
            if o:
                if n[0] < 1:
                    raise NeedConst([i for i, b in enumerate(n[1:]) if b], 0)
                cells(w[:o])
                T.append([1, w[o:] + w[:o], (n[0] - 1,) + n[1:]])
                cells(w[o:])
            else:
                T.append([1, w, n])
        # compress cells
        U = []
        for t in T:
            if t[0]:
                U.append(t)
                continue
            U += s.comp(t[1])
        T = U
        ch = True
        while ch:
            ch = False
            i = 0
            while i < len(T):
                if T[i][0] == 1:
                    w = T[i][1]
                    if i + 1 < len(T) and T[i + 1][0] == 0 and T[i + 1][1].startswith(w):
                        x = T[i + 1][1]
                        j = 0
                        while x.startswith(w):
                            x = x[len(w) :]
                            j += 1
                        T[i][2] = (T[i][2][0] + j,) + T[i][2][1:]
                        T[i + 1][1] = x
                        ch = True
                        if not x:
                            del T[i + 1]
                    if i > 0 and T[i - 1][0] == 0 and T[i - 1][1].endswith(w):
                        x = T[i - 1][1]
                        j = 0
                        while x.endswith(w):
                            x = x[: len(x) - len(w)]
                            j += 1
                        T[i][2] = (T[i][2][0] + j,) + T[i][2][1:]
                        T[i - 1][1] = x
                        ch = True
                        if not x:
                            del T[i - 1]
                            i -= 1
                    if i + 1 < len(T) and T[i + 1][0] == 1 and T[i + 1][1] == w:
                        T[i][2] = ladd(T[i][2], T[i + 1][2])
                        del T[i + 1]
                        ch = True
                elif i + 1 < len(T) and T[i + 1][0] == 0:
                    T[i][1] += T[i + 1][1]
                    del T[i + 1]
                    ch = True
                i += 1
        while T and end:
            if T[-1][0] == 0:
                x = T[-1][1].rstrip("0")
                if x:
                    T[-1][1] = x
                    break
                T.pop()
            elif T[-1][1] == "0":
                T.pop()
            else:
                break
        return [(t[0], t[1], t[2] if t[0] else None) for t in T]

    def comp(s, x):
        out = []
        i = 0
        lo = 0
        n = len(x)
        while i < n:
            best = 0
            if n - i >= BIG:
                for p in range(1, min(33, (n - i) // BIG + 1)):
                    if x[i : i + p] == x[i + p : i + 2 * p] == x[i + 2 * p : i + 3 * p]:
                        k = i + p
                        while k < n and x[k] == x[k - p]:
                            k += 1
                        r = (k - i) // p
                        if r >= BIG + 1 and r * p > best:
                            best = r * p
                            bp = p
            if best:
                w = x[i : i + bp]
                o = minrot(w)
                j = i + o
                w = x[j : j + bp]
                r = 0
                while x[j + r * bp : j + r * bp + bp] == w:
                    r += 1
                if r >= BIG:
                    if j > lo:
                        out.append([0, x[lo:j]])
                    out.append([1, w, (r,) + s.zero[1:]])
                    i = lo = j + r * bp
                    continue
            i += 1
        if lo < n:
            out.append([0, x[lo:]])
        return out

    # ---- learning a rule
    def learn(s, sh, cs, ns):
        nv = len(cs)
        shape = s.shl[sh]
        a = [0] * nv
        P = [1] * nv
        for i, c in enumerate(cs):
            if c < BIG:
                a[i] = c
                P[i] = 0
        s.zero = (0,) * (nv + 1)
        s.one = (1,) + (0,) * nv

        def fix(i):
            if cs[i] > 400:
                raise Stuck("fixbig")
            a[i] = cs[i]
            P[i] = 0

        for tries in range(3000):
            F = [tuple([a[i]] + [P[i] if j == i else 0 for j in range(nv)]) for i in range(nv)]
            s.x = [(cs[i] - a[i]) // P[i] if P[i] else 0 for i in range(nv)]
            s.fresh(shape, F)
            s.lastR = True
            s.blank = s.tsym = False
            s.tl = 0
            try:
                for _ in range(ns):
                    s.tosample()
                sh2, G = s.canon()
                return dict(src=sh, F=list(zip(a, P)), ops=s.ops, dst=s.sid(sh2), G=G, st=s.st)
            except NeedConst as e:
                i = e.args[0][0]
                a[i] += P[i]
                if a[i] > cs[i]:
                    fix(i)
                elif a[i] > 300 * max(1, P[i]):
                    raise Stuck("const")
            except NeedDiv as e:
                p, l = e.args
                for i, b in l:
                    m = p // gcd(b, p)
                    P2 = P[i] * m
                    if P2 > 5000:
                        raise Stuck("div")
                    while a[i] % P2 != cs[i] % P2:
                        a[i] += P[i]
                    P[i] = P2
                    if a[i] > cs[i]:
                        fix(i)
        raise Stuck("tries")

    def sid(s, sh):
        if sh not in s.shapes:
            s.shapes[sh] = len(s.shl)
            s.shl.append(sh)
        return s.shapes[sh]

    def iterable(s, l):
        if l["src"] != l["dst"]:
            return None
        d = []
        for i, ((a, P), g) in enumerate(zip(l["F"], l["G"])):
            if g[1:] != tuple(P if j == i else 0 for j in range(len(l["F"]))):
                return None
            e = g[0] - a
            if e % P if P else e:
                return ("mult", P // gcd(e, P)) if P else None
            d.append(e)
        return d if any(e < 0 for e in d) else None

    def applic(s, l, cs):
        for (a, P), c in zip(l["F"], cs):
            if c < a or (c != a if P == 0 else (c - a) % P):
                return False
        return True

    def J(s, l, cs):
        return min((c - a) // -e + 1 for (a, P), c, e in zip(l["F"], cs, l["d"]) if e < 0)

    def compose(s, seq, sh, cs):
        """seq of (lemma id, iterated?) from (sh,cs), as one lemma"""
        nv = len(cs)
        a = [0] * nv
        P = [1] * nv

        def fix(i):
            a[i] = cs[i]
            P[i] = 0

        for tries in range(400):
            F = [tuple([a[i]] + [P[i] if j == i else 0 for j in range(nv)]) for i in range(nv)]
            g = F
            st = (0,) * (nv + 1)
            steps = []
            try:
                for id, it in seq:
                    l = s.all[id]
                    for (b, Q), y in zip(l["F"], g):
                        if Q == 0:
                            if any(y[1:]):
                                raise NeedConst([i for i, c in enumerate(y[1:]) if c], 1)
                            if y[0] != b:
                                return None
                        else:
                            bad = [(i, c) for i, c in enumerate(y[1:]) if c % Q]
                            if bad:
                                raise NeedDiv(Q, bad)
                            if y[0] < b:
                                z = [i for i, c in enumerate(y[1:]) if c]
                                if not z:
                                    return None
                                raise NeedConst(z, 0)
                            if (y[0] - b) % Q:
                                return None
                    if it:
                        e = l["d"]
                        best = None
                        C = []
                        for (b, Q), y, ee in zip(l["F"], g, e):
                            if ee < 0:
                                bad = [(i, c) for i, c in enumerate(y[1:]) if c % -ee]
                                if bad:
                                    raise NeedDiv(-ee, bad)
                                C.append(((y[0] - b) // -ee + 1,) + tuple(c // -ee for c in y[1:]))
                        x = [(cs[i] - a[i]) // P[i] if P[i] else 0 for i in range(nv)]
                        val = lambda f: f[0] + sum(p * q for p, q in zip(f[1:], x))
                        J = min(C, key=lambda f: (val(f), f))
                        for f in C:
                            if any(p > q for p, q in zip(J[1:], f[1:])):
                                return None
                            if J[0] > f[0]:
                                z = [i for i in range(nv) if f[i + 1] > J[i + 1]]
                                if not z:
                                    return None
                                raise NeedConst(z, 0)
                        g = [tuple(p + q * ee for p, q in zip(y, J)) for y, ee in zip(g, e)]
                        st = tuple(p + q * l["st"][0] for p, q in zip(st, J))
                        steps.append((id, J))
                    else:
                        X = [
                            tuple((c - (b if i == 0 else 0)) // Q for i, c in enumerate(y)) if Q else (0,) * (nv + 1)
                            for (b, Q), y in zip(l["F"], g)
                        ]

                        def sub(f):
                            r = [f[0]] + [0] * nv
                            for c, xx in zip(f[1:], X):
                                if c:
                                    for i, v in enumerate(xx):
                                        r[i] += c * v
                            return tuple(r)

                        g = [sub(f) for f in l["G"]]
                        st = ladd(st, sub(l["st"]))
                        steps.append((id, None))
                return dict(src=sh, F=list(zip(a, P)), seq=steps, dst=s.all[seq[-1][0]]["dst"], G=g, st=st)
            except NeedConst as e:
                i = e.args[0][0]
                if e.args[1]:
                    fix(i)
                    continue
                a[i] += P[i]
                if a[i] > cs[i]:
                    fix(i)
            except NeedDiv as e:
                p, l = e.args
                for i, b in l:
                    P2 = P[i] * (p // gcd(b, p))
                    if P2 > 10**6:
                        return None
                    while a[i] % P2 != cs[i] % P2:
                        a[i] += P[i]
                    P[i] = P2
                    if a[i] > cs[i]:
                        fix(i)
        return None

    def apply(s, l, cs, j):
        x = [(c - a) // P if P else 0 for c, (a, P) in zip(cs, l["F"])]
        if j is None:
            return [g[0] + sum(b * y for b, y in zip(g[1:], x) if b) for g in l["G"]], l["st"][0] + sum(
                b * y for b, y in zip(l["st"][1:], x)
            )
        c2 = [c + j * e for c, e in zip(cs, l["d"])]
        x2 = [(c - a) // P if P else 0 for c, (a, P) in zip(c2, l["F"])]
        return c2, max(j, j * (l["st"][0] + sum(b * max(min(y, z), 0) for b, y, z in zip(l["st"][1:], x, x2))))

    def run(s, target, tmax):
        s.zero = (0,)
        s.one = (1,)
        sh = s.sid((0, (), ()))
        cs = []
        n = 0
        hist = []
        t0 = time.time()
        s.ntry = 0
        s.trace = []
        tried = set()
        s.why = "ok"
        while n < target:
            if time.time() - t0 > tmax:
                s.why = "time"
                break
            use = None
            for l in s.lem.setdefault(sh, []):
                s.ntry += 1
                if s.applic(l, cs):
                    use = l
                    break
            if use is None:
                s.fuel = 3000000
                use = s.learn(sh, cs, 1)
                use["id"] = len(s.all)
                s.all.append(use)
                d = s.iterable(use)
                use["d"] = d if isinstance(d, list) else None
                s.lem[sh].append(use)
            j = s.J(use, cs) if use["d"] else None
            hist.append((sh, cs, (use["id"], j is not None)))
            cs, m = s.apply(use, cs, j)
            n += m
            sh = use["dst"]
            s.trace.append((use["id"], j or 1))
            s.n = n
            s.sh = sh
            s.cs = cs
            s.t = time.time() - t0
            h = len(hist)
            for p in range(1, min(300, h // 2) + 1):
                if hist[h - p][0] != sh or hist[h - 2 * p][0] != sh:
                    continue
                c1 = hist[h - p][1]
                c2 = hist[h - 2 * p][1]
                e = [a - b for a, b in zip(cs, c1)]
                if e != [a - b for a, b in zip(c1, c2)] or not any(y < 0 for y in e):
                    continue
                if min(c // -y for c, y in zip(cs, e) if y < 0) < 4:
                    continue
                seq = [x[2] for x in hist[h - p :]]
                if [x[2] for x in hist[h - 2 * p : h - p]] != seq:
                    continue
                key = (sh, tuple(seq), tuple(e))
                m = 1
                ok = False
                for _ in range(4):
                    if (key, m) in tried:
                        break
                    l = s.compose(seq * m, sh, cs)
                    if l is None:
                        tried.add((key, m))
                        break
                    d = s.iterable(l)
                    if isinstance(d, list):
                        ok = True
                        break
                    tried.add((key, m))
                    if d and m * d[1] <= 64:
                        m *= d[1]
                    else:
                        break
                if ok:
                    l["d"] = d
                    l["id"] = len(s.all)
                    s.all.append(l)
                    s.lem[sh].insert(0, l)
                    hist = hist[: h - 2 * p]
                    break
            if len(hist) > 5000:
                hist = hist[-1000:]
        return n
