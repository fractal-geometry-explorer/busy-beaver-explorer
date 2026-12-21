"""Sim6: Sim5 made cheaper per round, plus a block-crossing jump.

Per round, Sim5 spent its time on whole-tape scans (chain length, walking(), the chain's step cost, tail-jump
history copies).  Sim6 keeps the same tape and the same rounds but
  * remembers how long the leading chain  m | x1 | ... | xk  (all xi >= 2) is: rounds change only the chain's last
    elements (round_sep), so the next scan starts a few elements before the old end (a full rescan every FULLCHK
    rounds must agree, else AssertionError);
  * keeps the chain's per-round step cost as a running sum over the same trusted prefix;
  * runs walking() on the window  m | xk ...  (whole SEP+run pairs removed from the front, which walking() passes the
    same way);
  * runs the `| 1` tail jump only when the first cursor is near the end of the explicit tape.

New: the **block-crossing jump**.  When the first cursor crosses a periodic stretch  C V V V ... V S  and leaves a
periodic stretch behind it, the tape after one period is the tape before with one block W inserted in front of the
cursor and one block V removed after it, m smaller by d, and the step cost of a period grows by a constant (the
chain behind the cursor grows by W each period).  Three occurrences of the same local window at equal round
distances give W, V, d and the step costs; one more period is run explicitly and must equal the prediction (tape,
m, `| 1` count and step cost); then n periods are applied at once, n leaving at least two blocks V and a first run
of at least MARGIN + d.  Only blocks W made of separators and runs >= 2 are jumped (the chain rounds of
lean/CoreSeps.lean leave such stretches unchanged)."""
from collections import deque
from tok import SEP, show, walking, predict, PEng, Need
from skip import norm_ns
from sim3 import Sim4, cp, U
from skip import Sim5, chain_len, fast_round, canon

FULLCHK = 1000
MARGIN = 64
RING = 160
STASH_AT = 150_000      # main longer than this: keep only the cursor's region in main, the rest in far
STASH_KEEP = 40_000     # tokens kept after the cursor
STASH_LOW = 8_000       # cursor closer than this to the end of main: put far back
RINGTOK = 25_000_000   # tape references kept by the ring, in tokens (memory)
TAILCAP = 16
TAILCHK = 1000


def is_sep_part(t, i):
    return t[i:i + 4] == SEP or (i >= 2 and t[i - 2:i + 2] == SEP) or (i >= 3 and t[i - 3:i + 1] == SEP)


def first_cursor(t, c0):
    """index of the first cell token at or after c0 that is not part of a separator (len(t) if none)."""
    n = len(t); i = c0
    while i < n:
        x = t[i]
        if type(x) is list: i += 1; continue
        if t[i:i + 4] == SEP: i += 4; continue
        if is_sep_part(t, i): i += 1; continue
        return i
    return n


def insertion(A2, A1, maxlen=400):
    """A2 = A1 with one block inserted: (s, block) with s as small as possible; None if not."""
    lv = len(A2) - len(A1)
    if lv <= 0 or lv > maxlen: return None
    n1 = len(A1); l = 0
    while l < n1 and A2[l] == A1[l]: l += 1
    r = 0
    while r < n1 and A2[-1 - r] == A1[-1 - r]: r += 1
    s = n1 - r
    if s > l: return None
    return (s, A2[s:s + lv])


def chainlike(W):
    """W is a sequence of separators and runs >= 2 (no cursor cell)."""
    i = 0; n = len(W)
    while i < n:
        if type(W[i]) is list:
            if W[i][0] < 2: return False
            i += 1
        elif W[i:i + 4] == SEP: i += 4
        else: return False
    return True


def predict6(t, w, j):
    """tok.predict without normalising the whole tape: the jump keeps every run it changes positive, so only the
    three runs change."""
    kind, ia, ic, ib = w
    t = list(t)
    if kind == 'first':
        t[0] = [t[0][0] + 4 * j]
    else:
        t[0] = [t[0][0] - 2 * j]; t[ia] = [t[ia][0] + 6 * j]
    t[ib] = [t[ib][0] - 2 * j]
    assert t[0][0] > 0 and t[ia][0] > 0 and t[ib][0] > 0
    return t


class NeedFar(Exception):
    pass


class Sim6(Sim5):
    def __init__(s):
        Sim5.__init__(s); s.bjumps = 0; s.reset_cache()

    def reset_cache(s):
        if not hasattr(s, 'far'): s.far = []
        s._kh = 0; s._cpre = (0, 0); s._nfull = 0; s.ring = deque(maxlen=RING)

    # ---- chain length with a hint
    def chain_k(s):
        t = s.main
        if not t or type(t[0]) is not list: s._kh = 0; return 0
        k = max(0, s._kh - 8); i = 1 + 5 * k; n = len(t)
        while i + 4 < n and t[i] == 0 and t[i+1] == [1] and t[i+2] == 1 and t[i+3] == 0 and type(t[i+4]) is list \
                and t[i+4][0] >= 2:
            k += 1; i += 5
        s._nfull += 1
        if s._nfull >= FULLCHK:
            s._nfull = 0
            k2 = chain_len(t)
            if k2 != k: raise AssertionError(f'chain hint wrong at round {s.rounds}: {k} vs {k2}')
        s._kh = k
        return k

    def chain_cost(s, sk):
        """sum of ALPHA + BETA*x over the first sk chain elements."""
        t = s.main
        kp, c = s._cpre
        trusted = max(0, s._kh - 8)
        if kp > min(trusted, sk): kp, c = 0, 0
        for i in range(kp, sk):
            c += s.ALPHA + s.BETA * t[5 + 5 * i][0]
        # remember the cost of the prefix that later rounds cannot change
        keep = min(trusted, sk)
        if keep >= kp:
            cc = c - sum(s.ALPHA + s.BETA * t[5 + 5 * i][0] for i in range(keep, sk))
            s._cpre = (keep, cc)
        return c



    # ---- the far part of the tape: tokens well after the first cursor, untouched by the rounds
    def unstash(s):
        if s.far:
            s.main = s.main + s.far; s.far = []
            s.ring.clear()

    def stash(s):
        t = s.main
        if s.far or len(t) < STASH_AT: return
        ci = s.cursor_index()
        cut = ci + STASH_KEEP
        if cut + STASH_KEEP > len(t): return
        s.far = t[cut:]; s.main = t[:cut]; s.ring.clear()

    def compress(s, toks):
        if s.far:
            s._pendK = None; s.main = toks; return
        return Sim5.compress(s, toks)

    def round_prefix(s):
        t = s.main; p = 8; last = False
        while True:
            if p + 4 > len(t):
                if last: raise NeedFar()
                p = len(t) - 4; last = True
            e = PEng(); e.whole = False
            for x in reversed(t[:p]): e.R.append([x[0]] if type(x) is list else x)
            try: ok = e.run_event()
            except Need: p *= 2; continue
            if not ok: return None, e.steps
            new = [([x[0]] if type(x) is list else x) for x in reversed(e.R)]
            s._pendK = s.K
            return norm_ns(new + t[p:p + 3]) + t[p + 3:], e.steps

    # ---- rounds that run into the `| 1` tail
    def round_(s):
        """fast_round, except that a round with no cursor before the `| 1` tail (the head runs to the end of the
        tape) is run with the tail cut to CAP, CAP+1 and CAP+2 units: the three results must differ by one unit
        each and their step counts by a constant c; the real round is then the CAP one plus (K - CAP) units at c
        steps each.  The first such round of each process and every TAILCHK-th are also run in full and compared."""
        if s.far:
            try: return s.round_prefix()
            except NeedFar: raise
        K = s.K
        if K <= 4 * TAILCAP or first_cursor(s.main, 1 if s.main and type(s.main[0]) is list else 0) < len(s.main):
            return fast_round(s)
        res = []
        for cap in (TAILCAP, TAILCAP + 1, TAILCAP + 2):
            s.K = cap
            out, st = fast_round(s)
            res.append((out, st, s._pendK))
            s.K = K
            if out is None: return fast_round(s)
        (o0, s0, p0), (o1, s1, p1), (o2, s2, p2) = res
        c = s1 - s0
        if s2 - s1 != c or canon(o1, p1)[1] != canon(o0, p0)[1] + 1 or canon(o2, p2)[1] != canon(o0, p0)[1] + 2 \
                or canon(o1, p1)[0] != canon(o0, p0)[0] or canon(o2, p2)[0] != canon(o0, p0)[0]:
            return fast_round(s)
        steps = s0 + (K - TAILCAP) * c
        pend = p0 + (K - TAILCAP)
        s.tailskips = getattr(s, 'tailskips', 0) + 1
        if not getattr(s, '_tc', False) or s.tailskips % TAILCHK == 0:
            s._tc = True
            ref, st = fast_round(s)
            if st != steps or canon(ref, s._pendK) != canon(o0, pend):
                raise AssertionError(f'tail round disagrees at round {s.rounds}: {st} vs {steps}')
        s._pendK = pend
        return o0, steps

    # ---- Sim5.explicit with the cached chain
    def explicit(s):
        t = s.main
        k = s.chain_k() if t and type(t[0]) is list and t[0][0] >= 4 else 0
        if k >= 4:
            sk = k - 1
            cut = 1 + 5 * sk
            win = [t[0][:]] + t[cut:]
            m0 = t[0][0]
            saveM = s.main
            s.main = win
            new, st = s.round_()
            s.main = saveM
            if new is not None and type(new[0]) is list and new[0][0] == m0 - 1 and new[1:5] == SEP:
                cost = s.chain_cost(sk)
                newfull = [new[0]] + t[1:cut] + new[1:]
                s.skips += 1
                if s.skips % 500 == 0:
                    from skip import canon
                    pw = s._pendK
                    ref, st2 = s.round_()
                    pr = s._pendK; s._pendK = pw
                    s.checks += 1
                    if canon(ref, pr) != canon(newfull, pw) or st2 != st + cost:
                        raise AssertionError(f'chain skip disagrees at round {s.rounds}: steps {st2} vs {st + cost}')
                s.steps += int(cost) + st; s.rounds += 1
                s.compress(newfull)
                return True
        s._kh = 0; s._cpre = (0, 0)
        return Sim4.explicit(s)

    # ---- walking() on a window
    def walking6(s):
        t = s.main
        if not t or type(t[0]) is not list: return None
        k = s.chain_k()
        off = 5 * (k - 1) if k >= 2 else 0
        win = [t[0]] + t[1 + off:1 + off + 64]
        w = walking(win)
        if not w: return None
        kind, ia, ic, ib = w
        if ib >= len(win) - 2 and 1 + off + 64 < len(t): return walking(t)
        return (kind, ia + off, ic + off, ib + off)

    def jump_if(s, margin=6):
        t = s.main
        w = s.walking6()
        if not w: return False
        m = t[0][0]; b = t[w[3]][0]
        j = (b - margin) // 2
        if w[0] == 'sep': j = min(j, (m - margin) // 2)
        if j < 3: return False
        pred1 = predict6(t, w, 1); pred2 = predict6(t, w, 2); K0 = s.K
        s0 = s.steps
        for _ in range(2): s.explicit()
        c1 = s.steps - s0
        if s.main != pred1 or s.K != K0: raise AssertionError('dr1')
        for _ in range(2): s.explicit()
        c2 = s.steps - s0 - c1
        if s.main != pred2 or c2 - c1 != 32 or s.K != K0: raise AssertionError('dr2')
        k = j - 2
        s.main = predict6(s.main, s.walking6(), k)
        s.steps += k * (c2 + 32) + 32 * k * (k - 1) // 2; s.rounds += 2 * k; s.jumps += 1
        return True

    def cursor_index(s):
        t = s.main
        k = s.chain_k() if t and type(t[0]) is list else 0
        c0 = 1 + 5 * k if k else (1 if t and type(t[0]) is list else 0)
        return first_cursor(t, c0)

    def pure_jump(s):
        t = s.main
        if not t or type(t[0]) is not list or t[0][0] < 12: return False
        if s.cursor_index() < len(t): return False
        s._kh = 0; s._cpre = (0, 0)
        return Sim4.pure_jump(s)

    # ---- the block-crossing jump
    def record(s):
        t = s.main
        if not t or type(t[0]) is not list: s.ring.clear(); return
        ci = s.cursor_index()
        if ci >= len(t) - 8: s.ring.clear(); return
        sig = (repr(t[max(1, ci - 6):ci + 10]), s.K)
        s.ring.append((s.rounds, s.steps, t[0][0], ci, t, sig))
        keep = max(12, min(RING, RINGTOK // max(1, len(t))))
        while len(s.ring) > keep: s.ring.popleft()

    @staticmethod
    def relate(r_new, r_old):
        """(W, s, V, c, nV): r_new = r_old with W inserted at s in front of the cursor and one V removed at c after
        it; nV = number of V blocks at c in r_new."""
        t1 = r_old[4]; t0 = r_new[4]; ci1 = r_old[3]; ci0 = r_new[3]
        pre0 = t0[1:ci0]; pre1 = t1[1:ci1]
        x = insertion(pre0, pre1)
        if not x: return None
        sW, W = x
        post0 = t0[ci0:]; post1 = t1[ci1:]
        y = insertion(post1, post0)
        if not y: return None
        c, V = y
        q = len(V); nV = 0
        while post0[c + nV * q:c + (nV + 1) * q] == V: nV += 1
        return (W, sW, V, c, nV)

    def build(s, base, rel, n, m):
        """base record + n periods."""
        W, sW, V, c, nV = rel
        t = base[4]; ci = base[3]
        pre = t[1:ci]; post = t[ci:]
        return [[m]] + pre[:sW] + cp(W) * n + pre[sW:] + post[:c] + post[c + n * len(V):]

    def block_jump(s):
        if len(s.ring) < 5: return False
        r0 = s.ring[-1]
        same = [r for r in list(s.ring)[:-1] if r[5] == r0[5]]
        if len(same) < 2: return False
        r1, r2 = same[-1], same[-2]
        p = r0[0] - r1[0]
        if p <= 0 or r1[0] - r2[0] != p: return False
        d = r1[2] - r0[2]
        if d <= 0 or r2[2] - r1[2] != d: return False
        a = s.relate(r0, r1)
        if not a: return False
        b = s.relate(r1, r2)
        if not b or b[0] != a[0] or b[2] != a[2]: return False
        if b[1] != a[1] and b[1] + len(a[0]) != a[1]: return False
        if not chainlike(a[0]) or a[4] < 4: return False
        Sa = r1[1] - r2[1]; Sb = r0[1] - r1[1]; dd = Sb - Sa
        # one more period explicitly
        pred = s.build(r0, a, 1, r0[2] - d)
        K0 = s.K
        while s.rounds < r0[0] + p and not s.halted:
            s.step_once()
        if s.halted: return True
        if s.rounds != r0[0] + p or s.main != pred or s.K != K0 or s.steps - r0[1] != Sb + dd:
            s.ring.clear(); return True
        Sc = Sb + dd
        nVleft = a[4] - 1
        n = min(nVleft - 2, (s.main[0][0] - MARGIN - d) // d)
        if n < 1: s.ring.clear(); return True
        cur = (s.rounds, s.steps, s.main[0][0], s.cursor_index(), s.main, None)
        rel = s.relate(cur, r0)
        if not rel or rel[0] != a[0] or rel[2] != a[2]:
            s.ring.clear(); return True
        new = s.build(cur, rel, n, s.main[0][0] - n * d)
        s.main = new; s.K = K0
        s.steps += n * Sc + dd * n * (n + 1) // 2
        s.rounds += n * p; s.bjumps += 1
        s._kh = 0; s._cpre = (0, 0); s.ring.clear(); s.hist = []
        return True

    # ---- one operation
    def step_once(s):
        if s.far and s.cursor_index() > len(s.main) - STASH_LOW: s.unstash()
        try:
            s.step_once_()
        except NeedFar:
            raise AssertionError('round left the stashed region')
        s.stash()

    def step_once_(s):
        if s.pure_jump(): s.hist = []; s.ring.clear(); return
        if s.jump_if(): s.hist = []; return
        s.explicit()
        t = s.main
        if s.K + 8 >= 12 and s.cursor_index() >= len(t) - 5 * 8 - 80:
            s.tail_jump()
        else:
            s.hist = []

    def step_any(s):
        r = s.rounds
        s.step_once()
        if s.halted: return
        s.record()
        s.block_jump()
