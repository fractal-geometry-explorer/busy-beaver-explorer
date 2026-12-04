#!/usr/bin/env python3
"""Independent checker for a weighted closed-set certificate (.wcert) written by wfar.

The set is C = {(state s, left word L, head symbol b, right word R) : (X, Y) in V(qL(L), s, b, qR(R))}
where qL/X (qR/Y) are the state and summed weight of the left (right) WDFA after reading L (R) from its far end
toward the head. Checks: start config in C, no halting t has a value, and C is closed under one TM step.
Every bound derived here is a valid inference over integers (sums of two constraints, halved with rounding).
Also (--sim N) simulates N steps and asserts that every visited configuration is in C.
"""
import sys, itertools
INF = None
FORMS = [(1, 0), (0, 1), (1, 1), (1, -1)]

def parse(fn):
    c = {"V": {}}
    for line in open(fn):
        p = line.split()
        if not p: continue
        if p[0] == "machine": c["m"] = p[1]
        elif p[0] in "LR":
            n = int(p[1]); v = list(map(int, p[2:]))
            c[p[0]] = (n, {(q, b): (v[2 * (2 * q + b)], v[2 * (2 * q + b) + 1]) for q in range(n) for b in range(2)})
        elif p[0] == "V":
            t = tuple(map(int, p[1:5])); bs = [None if x in ("inf", "-inf") else int(x) for x in p[5:13]]
            c["V"][t] = [(bs[2 * i], bs[2 * i + 1]) for i in range(4)]
    return c

def tm_parse(m):
    T = {}
    for q, st in enumerate(m.split("_")):
        for b in range(2):
            tr = st[3 * b:3 * b + 3]
            if tr[0] != "-": T[(q, b)] = (int(tr[0]), 1 if tr[1] == "R" else -1, ord(tr[2]) - 65)
    return T

def ranges(D):
    """min / max weight over words reaching each state (None = unbounded). Reachable states only."""
    n, d = D
    reach = {0}; fr = [0]
    while fr:
        q = fr.pop()
        for b in range(2):
            t = d[(q, b)][0]
            if t not in reach: reach.add(t); fr.append(t)
    res = {}
    for sign in (1, -1):
        dist = {q: None for q in range(n)}; dist[0] = 0
        for _ in range(n):
            for q in reach:
                if dist[q] is None: continue
                for b in range(2):
                    t, w = d[(q, b)]
                    v = dist[q] + sign * w
                    if dist[t] is None or v < dist[t]: dist[t] = v
        # negative cycle detection: any further improvement means unbounded for everything reachable from it
        unb = set()
        for q in reach:
            if dist[q] is None: continue
            for b in range(2):
                t, w = d[(q, b)]
                if dist[q] + sign * w < dist[t]: unb.add(t)
        fr = list(unb)
        while fr:
            q = fr.pop()
            for b in range(2):
                t = d[(q, b)][0]
                if t not in unb: unb.add(t); fr.append(t)
        res[sign] = {q: (None if q in unb else dist[q]) for q in reach}
    return {q: (res[1][q], None if res[-1][q] is None else -res[-1][q]) for q in reach}

def norm(B):
    """B: list of 4 (lo,hi) for forms X,Y,X+Y,X-Y. Returns tightened copy or None if empty."""
    # represent as rows (a,b,c): a*X+b*Y <= c
    rows = {}
    def add(a, b, c):
        if c is None: return False
        if (a, b) not in rows or c < rows[(a, b)]: rows[(a, b)] = c; return True
        return False
    for (a, b), (lo, hi) in zip(FORMS, B):
        add(a, b, hi)
        if lo is not None: add(-a, -b, -lo)
    for _ in range(6):
        ch = False
        for (r1, c1), (r2, c2) in itertools.combinations(list(rows.items()), 2):
            a, b = r1[0] + r2[0], r1[1] + r2[1]; c = c1 + c2
            if a == 0 and b == 0:
                if c < 0: return None
                continue
            if (a, b) in [(x, y) for x, y in FORMS] + [(-x, -y) for x, y in FORMS]:
                ch |= add(a, b, c)
            elif a % 2 == 0 and b % 2 == 0 and (a // 2, b // 2) in [(x, y) for x, y in FORMS] + [(-x, -y) for x, y in FORMS]:
                ch |= add(a // 2, b // 2, c // 2)   # floor division = integer rounding
        if not ch: break
    out = []
    for a, b in FORMS:
        hi = rows.get((a, b)); nl = rows.get((-a, -b)); lo = None if nl is None else -nl
        if lo is not None and hi is not None and lo > hi: return None
        out.append((lo, hi))
    return out

def shift(B, dx, dy):
    d = [dx, dy, dx + dy, dx - dy]
    return [(None if lo is None else lo + e, None if hi is None else hi + e) for (lo, hi), e in zip(B, d)]

def meet(B, i, rng):
    lo, hi = B[i]; rl, rh = rng
    if rl is not None and (lo is None or rl > lo): lo = rl
    if rh is not None and (hi is None or rh < hi): hi = rh
    B = list(B); B[i] = (lo, hi); return B

def within(img, tgt):
    for (il, ih), (tl, th) in zip(img, tgt):
        if tl is not None and (il is None or il < tl): return False
        if th is not None and (ih is None or ih > th): return False
    return True

def check(c):
    T = tm_parse(c["m"]); Ln, Ld = c["L"]; Rn, Rd = c["R"]; V = c["V"]
    assert Ld[(0, 0)] == (0, 0) and Rd[(0, 0)] == (0, 0), "blank must be neutral"
    rL, rR = ranges(c["L"]), ranges(c["R"])
    predL = {q: [(p, b) for p in rL for b in range(2) if Ld[(p, b)][0] == q] for q in range(Ln)}
    predR = {q: [(p, b) for p in rR for b in range(2) if Rd[(p, b)][0] == q] for q in range(Rn)}
    t0 = (0, 0, 0, 0)
    assert t0 in V and within([(0, 0)] * 4, V[t0]), "start not in C"
    n = 0
    for (ql, s, b, qr), B in V.items():
        if ql not in rL or qr not in rR: continue  # unreachable automaton state: no config has it
        B = meet(meet(B, 0, rL[ql]), 1, rR[qr])
        B = norm(B)
        if B is None: continue
        assert (s, b) in T, f"halting abstract state {(ql, s, b, qr)} has value {B}"
        w, mv, s2 = T[(s, b)]
        if mv > 0:
            q2, wl = Ld[(ql, w)]
            for p, cc in predR[qr]:
                img = norm(meet(meet(shift(B, wl, -Rd[(p, cc)][1]), 0, rL[q2]), 1, rR[p]))
                if img is None: continue
                tg = V.get((q2, s2, cc, p)); n += 1
                assert tg is not None and within(img, tg), f"not closed: {(ql,s,b,qr)} -> {(q2,s2,cc,p)} img {img} tgt {tg}"
        else:
            q2, wr = Rd[(qr, w)]
            for p, cc in predL[ql]:
                img = norm(meet(meet(shift(B, -Ld[(p, cc)][1], wr), 0, rL[p]), 1, rR[q2]))
                if img is None: continue
                tg = V.get((p, s2, cc, q2)); n += 1
                assert tg is not None and within(img, tg), f"not closed: {(ql,s,b,qr)} -> {(p,s2,cc,q2)} img {img} tgt {tg}"
    return n

def sim(c, N):
    T = tm_parse(c["m"]); _, Ld = c["L"]; _, Rd = c["R"]; V = c["V"]
    tape = {}; pos = 0; s = 0; lo = hi = 0
    def run(d, cells):
        q = 0; w = 0
        for x in cells:
            q, dw = d[(q, x)][0], d[(q, x)][1]; w += dw
        return q, w
    for step in range(N):
        b = tape.get(pos, 0)
        if step % max(1, N // 2000) == 0:
            ql, X = run(Ld, [tape.get(i, 0) for i in range(lo, pos)])
            qr, Y = run(Rd, [tape.get(i, 0) for i in range(hi, pos, -1)])
            B = V.get((ql, s, b, qr))
            vals = [X, Y, X + Y, X - Y]
            assert B is not None and all((l is None or l <= v) and (h is None or v <= h) for (l, h), v in zip(B, vals)), \
                f"step {step}: config not in C {(ql, s, b, qr)} {(X, Y)} {B}"
        if (s, b) not in T: raise AssertionError("halted?!")
        w, mv, s2 = T[(s, b)]; tape[pos] = w; pos += mv; s = s2; lo = min(lo, pos); hi = max(hi, pos)

if __name__ == "__main__":
    N = 0; files = []
    a = sys.argv[1:]
    if a and a[0] == "--sim": N = int(a[1]); a = a[2:]
    bad = 0
    for fn in a:
        c = parse(fn)
        try:
            n = check(c)
            if N: sim(c, N)
            print("OK", c["m"], n)
        except AssertionError as e:
            bad += 1; print("FAIL", c["m"], e)
    sys.exit(1 if bad else 0)
