"""Exact round map of 1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC--- on token words.

A round goes from `0 u A>0` (head on a new blank cell at the right end, a 0 on its left) to the next such moment.
u is read from the head outwards in tokens V = 1100, K = 00, Q = 10 (as in busycoq PR 48), followed by K^inf.

What happens in a round (all derived here from the transition table, nothing is fitted):

* The hub (the cells at the right end) makes two C-calls into the first token and appends `1 1 0` to the word.
* Every token receives, from its right neighbour, first x D-units and then n C-calls; it passes x' D-units and then
  n' C-calls to its left neighbour.  A D-unit is the compound call D>A (or D>C, E>C, D>A when the left token
  bounces the head off our leftmost 1, which acts as a reflector).  A C-call is C>A or C>B: the token on the left
  answers every C-call of the round with the same letter, its *mode*.
* D-units (`unit(w, 'D', .)`):  V: x -> 2x (V unchanged); K and Q are binary digits 0 and 1 and x is added to them
  (K: x -> floor(x/2), Q: x -> ceil(x/2), the digit becomes the low bit of digit + x).  The first C-call into a V
  sends one more D-unit ahead of its C-calls, so V: x -> 2x + 1 in all.
* Modes, from the far end: K^inf answers A; a token answers B exactly when it is a Q after the D-units and the
  token on its left answers A.
* C-calls (`unit(w, 'C', mode of the left token)`):
      V  left A: n -> 2n,                 V -> 0110
      V  left B: n -> 1 + 2 floor((n-1)/2), V -> 0001 (n odd) / 0101 (n even)
      K  left A: n -> floor(n/2),         K -> 00 (n even) / 01 (n odd)
      K  left B: n -> 2n - 2,             K -> 01
      Q  left A: n -> n,                  Q stays 10 (and answers B)
      Q  left B: n -> 2n - 1,             Q -> 01
  So the total number of calls a token receives, x + n, changes by about 3/2 at a K or Q: the D-units are halved
  while the C-calls are doubled.  There is no rule with a factor 3/2.
* The new word u' is `1 1 0` followed by the new contents of all tokens, decoded again from the head.

The engine below does not use these formulas: it runs the transition table on one token at a time (`unit`), with
the left neighbour replaced by its answer (A for a D-unit, the mode for a C-call), and does n equal calls at once by
finding the cycle of the token's contents.  Every assumption is an assertion: D-units are always answered A, modes
are uniform, D-units leave only in front of the C-calls, every token that sends the extra D-unit gets a C-call,
nothing reaches past the K^inf tail, and the new word decodes.  `formulas()` is the list above, checked against the
engine in `check`.  The step count of a round is the sum of the token steps plus 19 hub steps.

usage: python3 roundmap.py run ROUNDS [--words FILE]   iterate from round 0 (step 29, u = VKQ)
       (any command) --start S                         the same table started in state S: the sibling holdouts
                                                       (B, C, E: see SIBLINGS); rounds counted from its first round word
       python3 roundmap.py check REF                   compare with a list `steps length word` (one line per round,
                                                       e.g. the output of rounds.py with exact step counts)
       python3 roundmap.py direct ROUNDS               compare with a plain cell-by-cell run (small rounds)
"""
import sys

M = "1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---"
T = {}
for _i, _g in enumerate(M.split("_")):
    for _b in (0, 1):
        _e = _g[3 * _b:3 * _b + 3]
        T["ABCDEF"[_i], _b] = None if _e == "---" else (int(_e[0]), _e[1], _e[2])
TOK = {'V': (1, 1, 0, 0), 'K': (0, 0), 'Q': (1, 0)}
HUB = (1, 1, 0)
HUB_STEPS = 19


def _run(w, s, leftC, cost):
    """The head enters the token cells w (outward: w[0] is the rightmost cell) in state s.  A D-unit sent left is
    answered A, a C-call leftC.  Returns (exit state, the calls sent left, new w)."""
    w = list(w)
    j = 0
    subs = []
    n = 0
    while True:
        n += 1
        if n > 1000:
            raise RuntimeError("loop inside a token")
        cost[0] += 1
        tr = T[s, w[j]]
        if tr is None:
            raise RuntimeError("halt inside a token")
        wr, d, s = tr
        w[j] = wr
        j += 1 if d == 'L' else -1
        if j == len(w):
            if s == 'D':
                if w[-1] != 1:
                    raise RuntimeError("D-unit sent with a 0 as reflector")
                r = 'A'
            elif s == 'C':
                r = leftC
            else:
                raise RuntimeError("call to the left in state " + s)
            subs.append(s)
            s = r
            j = len(w) - 1
        elif j < 0:
            return s, "".join(subs), tuple(w)


_U = {}


def unit(w, kind, leftC):
    """One D-unit (kind 'D') or one C-call (kind 'C') into a token with cells w.
    Returns (answer, calls sent left, new w, steps on these cells)."""
    key = (w, kind, leftC)
    if key in _U:
        return _U[key]
    cost = [0]
    subs = ""
    if kind == 'D':
        s, cell = 'D', 1
        while True:
            r, sb, w = _run(w, s, leftC, cost)
            subs += sb
            if r == 'C':                 # the caller's leftmost cell turns the head back
                cost[0] += 1
                s, cell = ('E', 0) if cell == 1 else ('D', 1)
                continue
            if cell != 1:
                raise RuntimeError("reflector left at 0")
            break
    else:
        r, sb, w = _run(w, 'C', leftC, cost)
        subs += sb
    _U[key] = (r, subs, w, cost[0])
    return _U[key]


def many(w, kind, n, leftC):
    """n units of one kind.  Returns (set of answers, [(call kind, count), ...] sent left in order, new w, steps).
    Exact: the contents of a token are finite, so after a cycle of contents the units repeat."""
    seen = {}
    seq = []          # (calls sent, steps) per unit
    rets = set()
    out = []          # ('one', subs) or ('rep', subs of one cycle, reps)
    steps = 0
    i = 0
    while i < n:
        if seen is not None and w in seen:
            j = seen[w]
            per = i - j
            reps = (n - i) // per
            if reps:
                out.append(('rep', "".join(s for s, _ in seq[j:i]), reps))
                steps += reps * sum(c for _, c in seq[j:i])
                i += reps * per
            seen = None
            continue
        if seen is not None:
            seen[w] = i
        r, sb, w, c = unit(w, kind, leftC)
        rets.add(r)
        seq.append((sb, c))
        out.append(('one', sb))
        steps += c
        i += 1
    flat = []

    def add(ch, k):
        if k:
            if flat and flat[-1][0] == ch:
                flat[-1] = (ch, flat[-1][1] + k)
            else:
                flat.append((ch, k))
    for o in out:
        if o[0] == 'one':
            for ch in o[1]:
                add(ch, 1)
        else:
            s, reps = o[1], o[2]
            if len(set(s)) > 1:
                raise RuntimeError("D-units and C-calls mixed inside a cycle: " + s)
            if s:
                add(s[0], len(s) * reps)
    return rets, flat, w, steps


def decode(cells):
    """Tokens of a cell list read from the head outwards (trailing 0s ignored), or None if it does not decode."""
    out = []
    i = 0
    n = len(cells)
    while n and cells[n - 1] == 0:
        n -= 1
    while i < n:
        a = cells[i]
        b = cells[i + 1] if i + 1 < n else 0
        if a == 1 and b == 1:
            if (cells[i + 2] if i + 2 < n else 0) == 0 and (cells[i + 3] if i + 3 < n else 0) == 0:
                out.append("V")
                i += 4
            else:
                return None
        elif a == 1:
            out.append("Q")
            i += 2
        elif b == 0:
            out.append("K")
            i += 2
        else:
            return None
    return "".join(out)


class Round:
    """One round from the word u.  Fields: x (D-units in), mode (answer to C-calls), n (C-calls in), final
    (contents after the round), steps, and the new word `new`."""

    def __init__(self, u):
        self.u = u
        toks = [TOK[c] for c in u]
        tail = 8
        while True:
            try:
                self._go(toks + [(0, 0)] * tail)
                break
            except _TailShort:
                tail *= 2

    def _go(self, toks):
        N = len(toks)
        self.x, self.mid, self.extra = [], [], []
        x = 0
        steps = HUB_STEPS
        for w in toks:                                     # D-units, right to left
            self.x.append(x)
            a = many(w, 'D', x, 'A')
            assert a[:3] == many(w, 'D', x, 'B')[:3], "D-units depend on the mode"
            rets, flat, w2, c = a
            assert rets <= {'A'}, rets
            assert all(k == 'D' for k, _ in flat)
            steps += c
            x = sum(k for _, k in flat)
            f, g = unit(w2, 'C', 'A')[1], unit(w2, 'C', 'B')[1]
            e = len(f) - len(f.lstrip('D'))
            assert e == len(g) - len(g.lstrip('D')) and 'D' not in f.lstrip('D') + g.lstrip('D')
            self.extra.append(e)                        # D-units sent ahead of the C-calls by the first C-call
            x += e
            self.mid.append(w2)
        if x:
            raise _TailShort()
        self.mode = [None] * N                             # modes, from the far end
        m = 'A'
        for i in range(N - 1, -1, -1):
            r = many(self.mid[i], 'C', 6, m)[0]
            assert len(r) == 1, ("mode not uniform", i, r)
            m = self.mode[i] = r.pop()
        assert m == 'A'                                    # the hub expects A
        self.n, self.final = [], []
        n = 2
        for i in range(N):                                 # C-calls, right to left
            self.n.append(n)
            left = self.mode[i + 1] if i + 1 < N else 'A'
            rets, flat, w3, c = many(self.mid[i], 'C', n, left)
            steps += c
            ds = sum(k for ch, k in flat if ch == 'D')
            assert ds == (self.extra[i] if n else 0), "extra D-unit without a C-call"
            if self.extra[i]:
                assert n >= 1, ("a token that sent the extra D-unit got no C-call", i)
            self.final.append(w3)
            n = sum(k for ch, k in flat if ch == 'C')
        if n:
            raise _TailShort()
        self.steps = steps
        cells = list(HUB) + [c for w in self.final for c in w]
        while cells and cells[-1] == 0:
            cells.pop()
        self.new = decode(cells)
        assert self.new is not None, "the new word does not decode"


class _TailShort(Exception):
    pass


def formulas(u):
    """The count rules of the docstring, without running the table.  Returns (x, mode, n, new word)."""
    toks = list(u) + ['K'] * (8 + 2 * len(u))
    x, xs, mid = 0, [], []
    for t in toks:
        xs.append(x)
        if t == 'V':
            mid.append('V')
            x = 2 * x + 1
        elif t == 'K':
            mid.append('Q' if x % 2 else 'K')
            x //= 2
        else:
            mid.append('K' if x % 2 else 'Q')
            x = (x + 1) // 2
    assert x == 0
    N = len(toks)
    mode = [None] * N
    m = 'A'
    for i in range(N - 1, -1, -1):
        m = mode[i] = 'B' if (mid[i] == 'Q' and m == 'A') else 'A'
    n, ns, fin = 2, [], []
    for i, t in enumerate(mid):
        ns.append(n)
        left = mode[i + 1] if i + 1 < N else 'A'
        if t == 'V':
            assert n >= 1
            if left == 'A':
                fin.append((0, 1, 1, 0))
                n = 2 * n
            else:
                fin.append((0, 0, 0, 1) if n % 2 else (0, 1, 0, 1))
                n = 1 + 2 * ((n - 1) // 2)
        elif t == 'K':
            if left == 'A':
                fin.append((0, 1) if n % 2 else (0, 0))
                n //= 2
            else:
                fin.append((0, 1) if n else (0, 0))
                n = 2 * n - 2 if n else 0
        else:
            if left == 'A':
                fin.append((1, 0))
            else:
                fin.append((0, 1) if n else (1, 0))
                n = 2 * n - 1 if n else 0
    assert n == 0
    cells = list(HUB) + [c for w in fin for c in w]
    while cells and cells[-1] == 0:
        cells.pop()
    return xs, mode, ns, decode(cells)


def first_round(start):
    """(step, word) of the first round from which the round map runs, for the table started in state `start`."""
    for i, (t, u) in enumerate(direct(4, start)):
        if u is not None:
            try:
                Round(u)
                first_round.index = i
                return t, u
            except (AssertionError, RuntimeError):
                pass
    raise RuntimeError("no round word found")


def rounds(nrounds, u="VKQ", t=29):
    """Yield (round index, step at its start, word) for rounds 0, 1, ..."""
    for r in range(nrounds):
        yield r, t, u
        R = Round(u)
        t += R.steps
        u = R.new


def log10(t):
    import math
    b = t.bit_length()
    if b < 1000:
        return math.log10(t)
    return (b - 1) * math.log10(2) + math.log10(t >> (b - 53)) - 52 * math.log10(2)


# The same table started in another state is the run of a sibling holdout (README, "Related machines").
SIBLINGS = {
    "A": "1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---",
    "B": "1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---",
    "C": "1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---  (mirrored)",
    "E": "1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---  (mirrored)",
}


def direct(nrounds, start="A", limit=None):
    """Plain simulation of this table from blank tape in state `start`: (step, word) at the start of each round."""
    N = 1 << 16
    tp = bytearray(2 * N)
    pos, st, lo, last = N, "ABCDEF".index(start), N, N
    TT = {}
    for (s, b), tr in T.items():
        TT["ABCDEF".index(s), b] = None if tr is None else (tr[0], 1 if tr[1] == 'R' else -1, "ABCDEF".index(tr[2]))
    t = 0
    out = []
    while len(out) < nrounds and (limit is None or t < limit):
        w, d, s = TT[st, tp[pos]]
        tp[pos] = w
        pos += d
        st = s
        t += 1
        lo = min(lo, pos)
        if pos > last and st == 0 and tp[pos] == 0:
            last = pos
            if tp[pos - 1] == 0:
                cells = list(tp[lo:pos - 1])[::-1]
                out.append((t, decode(cells)))
    return out


def main():
    cmd = sys.argv[1]
    start = "A"
    if "--start" in sys.argv:
        i = sys.argv.index("--start")
        start = sys.argv[i + 1]
        del sys.argv[i:i + 2]
    t0, u0 = first_round(start) if start != "A" else (29, "VKQ")
    if start != "A":
        print("table started in state", start, "=", SIBLINGS.get(start, "?"), "; first round word at step", t0, u0)
    if cmd == "direct":
        k = int(sys.argv[2])
        ref = direct(k + (first_round.index if start != "A" else 0), start)[-k:]
        for (r, t, u), (t2, u2) in zip(rounds(k, u0, t0), ref):
            assert (t, u) == (t2, u2), (r, t, t2)
            print(r, t, len(u), "ok", flush=True)
    elif cmd == "check":
        ref = [line.split() for line in open(sys.argv[2]) if line[0].isdigit()]
        for (r, t, u), (t2, n2, u2) in zip(rounds(len(ref)), ref):
            assert t == int(t2) and u == u2, (r, t, t2)
            f = formulas(u)
            R = Round(u)
            k = len(u)
            assert f[1][:k] == R.mode[:k] and f[2][:k] == R.n[:k] and f[3] == R.new, ("formulas differ", r)
            print(r, "ok", len(u), "tokens, step", t, flush=True)
    elif cmd == "run":
        k = int(sys.argv[2])
        wf = open(sys.argv[4], "w") if len(sys.argv) > 4 and sys.argv[3] == "--words" else None
        for r, t, u in rounds(k, u0, t0):
            print(r, "log10(step) = %.3f" % log10(t), "tokens", len(u),
                  "V,K,Q =", u.count('V'), u.count('K'), u.count('Q'), flush=True)
            if wf:
                print(r, t if t < 10 ** 4000 else "~1e%.3f" % log10(t), u, file=wf, flush=True)


if __name__ == "__main__":
    main()
