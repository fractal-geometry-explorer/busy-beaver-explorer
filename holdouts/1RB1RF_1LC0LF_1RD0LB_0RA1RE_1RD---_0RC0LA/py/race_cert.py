#!/usr/bin/env python3
"""Certificate that an epoch uses up the old tape before it overflows, whatever the walls do (27 December 2026).

Potential of a whole group list, for every group and not only counter tokens. Each group is a map x -> 2^D x + B,
composed from the far end (1.q, worth `far(q)`) to the head:

- D(p, q) counts the digits hidden in a group (2.1, 2.5, 3.4, 4.3, 3.5 count 1, 2.2, 2.3, 3.3 count 0, 3.7 counts 2);
- the table B is the largest solution of the inequalities "a pass lowers x by at most 1" (one for each way a group
  passes a carry, turns it, or stands before a turn), with B(2.1) = 1 and B <= 0 for passing groups. B(3.1) = B(4.1) = 0 is lower than needed: then a potential of at
  least 1 in front of a turn at 3.1 or 4.1 gives at least 1 beyond it, which a turn there needs.

lean/GroupPot.lean proves that a pass lowers the potential by at most 1. `check` looks at every single pass.

At an overflow every group passes and the far group is 1.4, 1.7, ..., so x <= 0: while x >= 1 there is no overflow.

Requirement of an unread old tape: reading is followed as an automaton (the 01's in front of the unread cells, the
place in the old tape, whether the front group is p.1), taking the worst case wherever the front group is not known.
`need` is the least x with which every pass until the tape is used up has x >= 1. If x >= need holds once, the epoch
uses up its old tape. lean/ReadCert.lean proves this, for reads whose groups lie in the set `CL`.

    python3 race_cert.py run A|E N    # x and need after the first pass of each of N epochs, and the least margin later
    python3 race_cert.py late A|E T N # N epochs, words cut to T tokens: used up? certificate at some pass?
    python3 race_cert.py check        # potential and certificate on 1,200 random old tapes (6 s)
"""
import bisect, random, sys
from epoch_jump import (MRs, Old, RES, Rs, START, after_overflow, core, cvw, epoch, isPass, num, push, spass, step,
                        used_up, word)

N = 24


def D(p, q):
    if q == 1:
        return (p + 1) // 3
    k = q // 3
    return [k - 1 + (p - 1) // 3, k - 1 + p // 3, k + (p - 2) // 3][q % 3]


def compose(gs, B):
    """The map of a list of groups (p, q, n), nearest first, as (digits, constant)."""
    d = b = 0
    for p, q, n in reversed(gs):
        for _ in range(n):
            b = (b << D(p, q)) + B[p, q]; d += D(p, q)
    return d, b


def solve():
    B = {(p, q): 40 for p in range(2, N + 4) for q in range(1, N + 4)}
    B[2, 1] = 1; B[3, 1] = B[4, 1] = 0; todo = True
    while todo:
        todo = False

        def low(k, v):
            nonlocal todo
            if v < B[k]:
                B[k] = v; todo = True
        for p in range(2, N):
            for q in range(2, N):
                if isPass(p, q):
                    d, b = compose(Rs(p, q), B); assert d == D(p, q)
                    low((p, q), min(0, b + 1 - (1 << d)))
                    if p < N - 3:
                        d, b = compose(MRs(p, q, 3), B); assert d >= D(p, q) + 1
                        low((p, q), b + 1 - (1 << D(p, q)))
                elif q >= 4:
                    d, b = compose([(2, 1, (q - 4) // 3), (p + 1, 3, 1)], B); assert d == D(p, q)
                    low((p, q), b + 1)
        for P in range(4, N):
            for p in range(2, N - 3):
                for q in range(2, N):
                    if isPass(p, q):
                        d, b = compose(MRs(p, q, P), B); assert d >= D(p, q) + D(P - 1, 1)
                        if d == D(p, q) + D(P - 1, 1):
                            low((P - 1, 1), (b + 1 - B[p, q]) >> D(p, q))
    return B


B = solve()


def CL(p, q): return 2 <= p <= 7 and 1 <= q <= 12 or p == 8 and 2 <= q <= 12 or (p, q) == (9, 3)


def far(q):
    k = q // 3
    return [1 << max(k - 1, 0), 0, 1 << (k + 1)][q % 3]


def potential(gs):
    p, q, n = gs[-1]
    assert p == 1 and n == 1
    x = far(q)
    for p, q, n in reversed(gs[:-1]):
        d, b = D(p, q), B[p, q]
        if d or b:
            for _ in range(n):
                x = (x << d) + b
    return x


def front(gs): return gs[0][0] if gs[0][1] == 1 and gs[0][0] > 1 else -1


KEEP = 26      # a longer run of old W's is read as KEEP of them, and the rest is charged one pass each


def read(p, q, y):
    """Groups read from the cells y (after its first cell), nearest first; the 01's left in front; cells used."""
    acc = []; i = 1
    while True:
        t = y[i:i + 4]
        if t[:2] == [1, 0]:
            q += 1; i += 2
        elif t == [0, 1, 0, 0]:
            if q == 0:
                p += 2
            else:
                acc.insert(0, (p, q, 1)); p, q = 2, 0
            i += 4
        elif t == [0, 0, 1, 0]:
            if q == 0:
                p += 2
            elif q == 1:
                p += 3; q = 0
            else:
                acc.insert(0, (p, q - 1, 1)); p, q = 3, 0
            i += 4
        elif t == [0, 1, 0, 1]:
            return (acc, p, i + 4) if q == 0 else ([(p, q, 1)] + acc, 0, i + 4)
        else:
            return None                      # the blank end


def need(y, fr):
    """Least potential for the frame (groups with front `fr`, old tape y); y is left as it is."""
    cells = list(y.pre); at = []; extra = []
    for p, q, n in reversed(y.runs):
        if (p, q) == (2, 2) and n > KEEP:
            at.append(len(cells) + 4 * KEEP); extra.append(n - KEEP); n = KEEP
        cells += (list(q) if p == 'raw' else cvw(p, q)) * n
    end = len(cells) - 4; cells += [0] * 40
    while end > 0 and not any(cells[end:]):
        end -= 1
    memo = {}; start = (0, 1, fr); stack = [start]
    while stack:                             # depth first; a state only leads to states further along the tape
        s = stack[-1]; p0, pos, f = s
        if s in memo:
            stack.pop(); continue
        if pos >= end:
            memo[s] = 0; stack.pop(); continue
        y1 = [0, 1] * p0 + [0] + cells[pos:pos + 400]; res = []; wait = []
        for P in ([0, 3] if f == 0 else [0] if f == -1 else [f + 1]):     # 0: carry turned further out, else E-turn at p.1
            r = read(2, 0, y1) if P == 0 else read(P, 2, y1)
            if r is None:
                assert pos + 400 > end; res.append(1); continue
            acc, p1, i = r; assert all(CL(a, b) for a, b, _ in acc)
            pos1 = pos + i - 2 * p0 - 1; f1 = 0
            assert pos1 > pos
            if acc:
                f1 = front(acc)
                if f1 > 0:
                    acc = acc[1:]
            s1 = (p1, pos1, f1)
            if s1 not in memo:
                wait.append(s1); continue
            d, b = compose(acc, B); v = max(0, -((b - memo[s1]) >> d))
            v += sum(extra[bisect.bisect_right(at, pos):bisect.bisect_right(at, pos1)])
            res.append(max(v + 1, 1) if P == 0 else max(2 * v + 1, 1) if f == 0 else v)
        if wait:
            stack += wait
        else:
            memo[s] = max(res); stack.pop()
    return memo[start]


def certificate(gs, y):
    f = front(gs)
    if f > 0:
        p, q, n = gs[0]; gs = ([(p, q, n - 1)] if n > 1 else []) + gs[1:]
    return potential(gs), need(y, f)


def look(y): return Old(y.pre, list(y.runs))


def run(S, n):
    t, w = START[S]; gs, y = word(w), Old([], []); ok = True
    for _ in range(n):
        gs, y = after_overflow(gs, y); out = []

        def trace(k, g, u):
            if 1 <= k <= 60 and g and u.runs:
                u = look(u); u.cell(8); out.append((k,) + certificate(g, u))
        k, gs, y = epoch(gs, y, trace); t0 = t; t += 2 + k
        good = all(x >= m for _, x, m in out) and used_up(y); ok &= good
        k5 = min(out, key=lambda c: c[1] / max(c[2], 1) if c[0] >= 20 else 1e9)
        print('epoch after pass %s: first pass x = %d, need %d; at passes 20-60 x / need >= %.1f; %s' % (
            num(t0), out[0][1], out[0][2], k5[1] / max(k5[2], 1), 'holds at every pass looked at' if good else 'FAILS'), flush=True)
    return ok


def late(S, tokens, n):
    """Later epochs of a real start, each overflow word cut to its first tokens. An epoch passes if the certificate
    holds at one of its passes 1 to 60. The last run of a cut word grows without bound, since the tokens that would
    break it up are missing. So the certificate is also tried with that run shortened to one W: this asks whether the
    old tape is read safely up to the cut."""
    from read_graph import cut
    t, w = START[S]; w = word(w); fails = []; before = []
    for e in range(1, n + 1):
        gs, y = after_overflow(w, Old([], [])); held = []; short = []

        def trace(k, g, u):
            if 1 <= k <= 60 and g and u.runs:
                u = look(u); u.cell(8); x, m = certificate(g, u); held.append(x >= m)
                if u.runs and u.runs[0][:2] == (2, 2):
                    u.runs[0] = (2, 2, 1); x, m = certificate(g, u)
                short.append(x >= m)
        _, gs, y = epoch(gs, y, trace)
        if not used_up(y):
            print('epoch %d: overflow with the old tape NOT used up' % e); return False
        if not any(held):
            fails.append(e)
        if not any(short):
            before.append(e)
        w = cut(gs, tokens)
    print('start %s, words cut to %d tokens, epochs 1 to %d: old tape used up every time; no certificate in epochs %s, '
          'up to the cut in epochs %s' % (S, tokens, n, fails or 'none', before or 'none'))
    return True


def check():
    random.seed(27); ok = True; bad = low = n = 0

    def trace(k, gs, y):                     # every pass that is done one at a time, on the tapes below
        nonlocal n, bad, low
        if len(gs) < 2:
            return
        o = core(gs)
        if o is None:
            low += front(gs) < 0 and potential(gs) > 0
        else:
            n += 1; bad += potential(gs) >= 1 and potential(o) < potential(gs) - 1
    c = [0, 0, 0, 0]; toks = [(2, 3), (2, 5), (4, 3), (3, 5), (3, 3), (3, 6)]
    for _ in range(1200):
        far_first = [(1, 4, 1)] + [random.choice(toks[1:4]) + (1,)]; digits = 1
        while digits < random.randint(4, 9):
            push(far_first, (2, 2, random.choice([0, 0, 1, 2, random.randint(0, 2 << digits)])))
            g = random.choice(toks); digits += D(*g); push(far_first, g + (1,))
        push(far_first, (2, 2, random.randint(4, 4 << digits)))
        gs, y = after_overflow(far_first[::-1], Old([], [])); gs, y, _ = step(gs, y)
        u = look(y); u.cell(8); x, m = certificate(gs, u); _, gs, y = epoch(gs, y, trace)
        c[2 * (x >= m) + (not y.runs)] += 1
    print('random old tapes: certificate holds %d times, tape used up in %d of them; fails %d times, used up in %d' % (
        c[2] + c[3], c[3], c[0] + c[1], c[1]))
    print('potential on their passes: %d looked at, %d lower it by more than 1; %d overflows with x > 0' % (n, bad, low))
    ok &= c[2] == 0 and not bad and not low
    return ok


if __name__ == '__main__':
    a = sys.argv[1:]
    good = run(a[1], int(a[2])) if a[:1] == ['run'] else late(a[1], int(a[2]), int(a[3])) if a[:1] == ['late'] else check()
    print('OK' if good else 'FAILED'); sys.exit(0 if good else 1)
