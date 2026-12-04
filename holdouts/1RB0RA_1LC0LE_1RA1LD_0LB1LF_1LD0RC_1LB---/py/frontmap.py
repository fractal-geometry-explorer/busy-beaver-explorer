"""The front map of 1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB--- with the y = 1 (mod 3) regime decoded, and a hybrid run.

Phase starts.  Every time the head comes back to the left end of the tape in state D (two steps before the sweep
configuration `cfg` of lean/Macro.lean), the tape right of the head is one of two forms.  Words: W = 110, V = 100,
a level lv(a, b) = W^a 11100 V^b (as in the README).

    N(p, y):  W^p 1111 lv(0, y) L1 L2 ...                              the counter p >= 2 is even
    E(k, y):  1111 lv(0, y) 1011 W^10 11 V^(4k) 1011 W^10 11 V^(y + 12k + 22) L1 L2 ...    k >= 0
    E(-1, y): 1111 lv(0, y) 1011 W^24 11 V^(y + 4) L1 L2 ...                (written D in the notes)

The front map (one phase start to the next; `ticks` is how often the first level L1 = lv(a, b) ticks, each
tick being (a, b) -> (a + 2, b - 2)):

    N(p, y), y = 0 mod 3     -> N(p + 2, 4y/3)                        1 tick   (README: cleanA, proved)
    N(p, y), y = 2 mod 3     -> N(p + 2, (4y - 2)/3)                  1 tick   (README: cleanB, proved)
    N(p, y), y = 1 mod 3     -> E(p/2 - 1, (4y - 18p - 52)/3)         2 ticks  (the y = 1 regime)
    E(k, y), y - k = 0 mod 3 -> N(2, (8y + 64k + 156)/3)              1 tick
    E(k, y), y - k = 1 mod 3 -> N(2, (8y + 64k + 154)/3)              1 tick
    E(k, y), y - k = 2 mod 3 -> E(-1, (8y + 64k + 104)/3)             2 ticks

The first two rows are Lean theorems (lean/Macro.lean).  The other four were found here and are checked by
computation, not proved: `check_frontmap.py exact` compares them with every phase of the exact accelerated run to
10^1000 steps, `check_frontmap.py synth` with runs from 1,107 constructed phase starts (p = 2..40, k = -1..19, y =
300..326, all residues).

When L1 runs out (b would drop below 1) the level resets and the next level ticks; those transitions are not
decoded.  `hybrid` uses the front map while L1 has room and the exact accelerated machine (bbtools.cycles) for
every reset, so its only unproved ingredient is the four rows above.
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/py"))
sys.set_int_max_str_digits(0)

from bbtools.cycles import Accelerator, snapshot  # noqa: E402
from bbtools.macro import MacroRun  # noqa: E402

M = "1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---"


# ---------------------------------------------------------------- the front map
def step(mode, par, y):
    """(mode', par', y', ticks) after one phase; mode 'N' (par = p) or 'E' (par = k)."""
    if mode == 'N':
        p = par
        if y % 3 == 0:
            return ('N', p + 2, 4 * y // 3, 1)
        if y % 3 == 2:
            return ('N', p + 2, (4 * y - 2) // 3, 1)
        return ('E', p // 2 - 1, (4 * y - 18 * p - 52) // 3, 2)
    k = par
    r = (y - k) % 3
    if r == 0:
        return ('N', 2, (8 * y + 64 * k + 156) // 3, 1)
    if r == 1:
        return ('N', 2, (8 * y + 64 * k + 154) // 3, 1)
    return ('E', -1, (8 * y + 64 * k + 104) // 3, 2)


# ---------------------------------------------------------------- reading the tape as words
ROT = {'110': ('', '110', ''), '011': ('0', '110', '11'), '101': ('10', '110', '1'),
       '100': ('', '100', ''), '010': ('0', '100', '10'), '001': ('00', '100', '1')}


def words(runs):
    """Macro runs [(3-cell word, count)] -> canonical tokens: ['R', '110'|'100', n] or ['L', bits]; every 110 or 100
    that can join a neighbouring run does."""
    items = []
    for w, c in runs:
        if w in ROT and c >= 3:
            p, base, s = ROT[w]
            items += [['L', p], ['R', base, c if w == base else c - 1], ['L', s]]
        else:
            items.append(['L', w * c])
    merged = []
    for it in items:
        if it[0] == 'L' and merged and merged[-1][0] == 'L':
            merged[-1][1] += it[1]
        else:
            merged.append(it)
    items, toks = merged, []
    for it in items:                                    # split literals into runs where possible
        if it[0] == 'R':
            toks.append(it)
            continue
        s, i, lit = it[1], 0, ''
        while i < len(s):
            for w in ('110', '100'):
                k = 0
                while s.startswith(w, i + 3 * k):
                    k += 1
                if k >= 2:
                    if lit:
                        toks.append(['L', lit])
                        lit = ''
                    toks.append(['R', w, k])
                    i += 3 * k
                    break
            else:
                lit += s[i]
                i += 1
        if lit:
            toks.append(['L', lit])
    changed = True
    while changed:                                      # move edge words of literals into runs, merge
        changed = False
        for i, t in enumerate(toks):
            if t[0] != 'L':
                continue
            if i + 1 < len(toks) and toks[i + 1][0] == 'R' and t[1].endswith(toks[i + 1][1]):
                t[1] = t[1][:-3]
                toks[i + 1][2] += 1
                changed = True
            if i > 0 and toks[i - 1][0] == 'R' and t[1].startswith(toks[i - 1][1]):
                t[1] = t[1][3:]
                toks[i - 1][2] += 1
                changed = True
        out = []
        for t in toks:
            if t[0] == 'L' and t[1] == '':
                changed = True
                continue
            if out and t[0] == 'R' and out[-1][0] == 'R' and out[-1][1] == t[1]:
                out[-1][2] += t[2]
                changed = True
                continue
            if out and t[0] == 'L' and out[-1][0] == 'L':
                out[-1][1] += t[1]
                changed = True
                continue
            out.append(t)
        toks = out
    return toks


def text(toks):
    return ' '.join(t[1] if t[0] == 'L' else ('W' if t[1] == '110' else 'V') + str(t[2]) for t in toks)


def untext(s):
    out = []
    for t in s.split():
        m = re.fullmatch(r'([WV])(\d+)', t)
        out.append(['R', '110' if m.group(1) == 'W' else '100', int(m.group(2))] if m else ['L', t])
    return out


def phase_start(run):
    """If the head is at the left end in state D facing left and the tape is a phase start, return (p, y, rest)."""
    if not (run.dir == -1 and len(run.left) == 1 and run.state == 3):
        return None
    t = words(run.runs()[1])
    i, p = 0, 0
    if t and t[0][0] == 'R' and t[0][1] == '110':
        p, i = t[0][2], 1
    if i < len(t) - 1 and t[i] == ['L', '111111'] and t[i + 1][0] == 'R' and t[i + 1][1] == '100':
        return p, t[i + 1][2] - 1, text(t[i + 2:])
    return None


def classify(p, y, rest):
    """[mode, par, y, L1 = [a, b] or None, rest after L1]; mode '?' for the transient forms of a reset."""
    if p > 0:
        m = re.match(r'W(\d+) 11 V(\d+) ?(.*)$', rest)
        if m:
            return ['N', p, y, [int(m.group(1)), int(m.group(2)) - 1], m.group(3)]
        return ['?', p, y, None, rest]
    m = re.match(r'1011 W24 11 V(\d+) W(\d+) 11 V(\d+) ?(.*)$', rest)
    if m and int(m.group(1)) == y + 4:
        return ['E', -1, y, [int(m.group(2)), int(m.group(3)) - 1], m.group(4)]
    m = re.match(r'1011 W10 11 ?V?(\d*) ?1011 W10 11 V(\d+) W(\d+) 11 V(\d+) ?(.*)$', rest)
    if m:
        s = int(m.group(1) or 0)
        if s % 4 == 0 and int(m.group(2)) == y + 3 * s + 22:
            return ['E', s // 4, y, [int(m.group(3)), int(m.group(4)) - 1], m.group(5)]
    return ['?', p, y, None, rest]


# ---------------------------------------------------------------- building a machine from a state
class Builder:
    """Cells as runs of 3-cell blocks for bbtools.macro, with counts of any size."""
    def __init__(self):
        self.part, self.blocks = '', []

    def _push(self, b, c):
        if c > 0:
            t = tuple(int(x) for x in b)
            if self.blocks and self.blocks[-1][0] == t:
                self.blocks[-1][1] += c
            else:
                self.blocks.append([t, c])

    def lit(self, s):
        for ch in s:
            self.part += ch
            if len(self.part) == 3:
                self._push(self.part, 1)
                self.part = ''

    def run(self, w, n):
        if n < 4:
            self.lit(w * n)
            return
        need = (3 - len(self.part)) % 3
        self.lit(w[:need])
        r = w[need:] + w[:need]
        rem = 3 * n - need
        self._push(r, rem // 3)
        self.lit(r[:rem % 3])

    def macro(self):
        if self.part:
            self.lit('0' * (3 - len(self.part)))
        r = MacroRun(M, 3)
        r.right = [[(0, 0, 0), 1]] + [list(x) for x in reversed(self.blocks)]
        r.state, r.dir = 2, 1
        return r


def build(st):
    """The sweep configuration two steps after the phase start `st`: state C on the blank cell, then 0 1 0."""
    mode, par, y, L1, rest = st
    b = Builder()
    b.lit('010')
    if mode in 'N?' and par:
        b.run('110', par)
    b.lit('111111')
    b.run('100', y + 1)
    if mode == 'E':
        if par == -1:
            b.lit('1011'); b.run('110', 24); b.lit('11'); b.run('100', y + 4)
        else:
            b.lit('1011'); b.run('110', 10); b.lit('11'); b.run('100', 4 * par)
            b.lit('1011'); b.run('110', 10); b.lit('11'); b.run('100', y + 12 * par + 22)
    if L1 is not None:
        b.run('110', L1[0]); b.lit('11'); b.run('100', L1[1] + 1)
    for t in untext(rest):
        if t[0] == 'L':
            b.lit(t[1])
        else:
            b.run(t[1], t[2])
    return b.macro()


def tm_next(st, acc=None, maxmacro=None):
    """Run the exact accelerated machine from phase start `st` to the next phase start.
    Returns (state, steps) or ('HALT', steps) or ('LIMIT', steps)."""
    r = build(st)
    a = acc or Accelerator(r)
    a.run_, a.hist = r, {}
    n = 0
    while True:
        n += 1
        if maxmacro and n > maxmacro:
            return ('LIMIT', r.steps)
        if not r.step():
            return ('HALT', r.steps)
        ps = phase_start(r)
        if ps is not None:
            return classify(*ps), r.steps + 2
        if a.sample(r):
            s = snapshot(r)
            h = a.hist.pop(s.key(), [])
            a.hist[s.key()] = h
            h.append(s)
            del h[:-3]
            a.jump()


def hybrid(st, nphases, ymin=400, out=None, every=1):
    """Front map while L1 has room (and y >= ymin), exact machine otherwise.  Yields (n, source, state)."""
    acc = None
    for n in range(1, nphases + 1):
        mode, par, y, L1, rest = st
        nxt = None
        if mode in 'NE' and y >= ymin:
            pred = step(mode, par, y)
            if L1[1] - 2 * pred[3] >= 1:
                nxt = [pred[0], pred[1], pred[2], [L1[0] + 2 * pred[3], L1[1] - 2 * pred[3]], rest]
                src = 'map'
        if nxt is None:
            if acc is None:
                acc = Accelerator(build(st))
            res = tm_next(st, acc)
            if res[0] == 'HALT':
                yield n, 'HALT', st
                return
            nxt, src = res[0], 'tm'
        st = nxt
        yield n, src, st


# ---------------------------------------------------------------- level resets
# The levels after the front, as pairs (a, b) for (110)^a 11 (100)^b (so b counts every 100, unlike lv(a, b) of the
# README, which is (a, b + 1) here).  L1 is the first pair.  A phase with L1's b >= 2 follows the front map and ticks
# L1 (b may end at 0 or 1 for an N result, or at -2 ... 1 for an E result: an E start whose L1 is "virtually" negative,
# where the tape shows one of the transient '?' forms).  A phase with L1's b <= 1 resets L1:
#
#   * the front map runs on a shifted count: N(p, y) uses 4y - s, E(k, y) uses 8y + 64k + 156 - s, with s = 2 when
#     b is 0 or 1 and s = 0 when b is -2 or -1 (an E start only), then
#         X = 4y - s:              X = 0 mod 3 -> N(p + 2, X/3),  X = 2 -> N(p + 2, (X - 2)/3),
#                                  X = 1 -> E(p/2 - 1, (X - 18p - 52)/3)
#         X = 8y + 64k + 156 - s: X = 0 -> N(2, X/3),  X = 2 -> N(2, (X - 2)/3),  X = 1 -> E(-1, (X - 52)/3);
#   * L1 = (A, b) becomes (c, A + b + 1 - c) with c = 6, 2, 8, 4 for b = 0, 1, -2, -1 when the result is N, and
#     c + 2 when it is E;
#   * L2 ticks, (a, b) -> (a + 2, b - 2), if its b >= 2.
# If L2 has b <= 1 too, the reset reaches L2 (a two-level cascade): everything above holds with L1's b read as b + 1
# (so L1 resets one phase later, at b <= 0) and L1's new sum one less, A + b - c; L2 = (a2, b2) becomes
# (c2, a2 + b2 + 1 - c2) with c2 = 6 for b2 = 0 and 2 for b2 = 1, and L3 ticks (it needs b >= 2).  Deeper cascades
# (L3 out of room as well) are not decoded: `lstep` returns None and the hybrid runs the exact machine.
#
# The N rows with b = 0 or 1 are Lean theorems (lean/Reset.lean: resetA0 ... resetD1, the phase up to the start of
# the y = 1 regime for X = 1); the rest is checked by computation (check_frontmap.py levels, lsynth).
LEVEL_C = {('N', 0): 6, ('N', 1): 2, ('N', -2): 8, ('N', -1): 4}


def front_shift(mode, par, y, s):
    """The front map on the count shifted by s: (mode', par', y')."""
    if mode == 'N':
        X = 4 * y - s
        r = X % 3
        if r == 1:
            return ('E', par // 2 - 1, (X - 18 * par - 52) // 3)
        return ('N', par + 2, (X - r) // 3)
    X = 8 * y + 64 * par + 156 - s
    r = X % 3
    if r == 1:
        return ('E', -1, (X - 52) // 3)
    return ('N', 2, (X - r) // 3)


def lstep(ls):
    """One phase on a level state (mode, par, y, levels, tail); None where the rules do not decide it."""
    mode, par, y, L, tail = ls
    A, b = L[0]
    if b >= 3:
        m1, p1, y1, t = step(mode, par, y)
        return (m1, p1, y1, [(A + 2 * t, b - 2 * t)] + L[1:], tail)
    k = 1                                        # the reset reaches L1 .. Lk; L(k+1) ticks
    while k < len(L) and L[k][1] <= 1:
        k += 1
    if k > 2 or k >= len(L):
        return None
    sh = k - 1                                   # with L2 out of room too, L1 resets one 100 later
    if b + sh >= 2:
        m1, p1, y1, t = step(mode, par, y)
        return (m1, p1, y1, [(A + 2 * t, b - 2 * t)] + L[1:], tail)
    be = b + sh
    if be < -2 or (mode == 'N' and be < -1):
        return None
    m1, p1, y1 = front_shift(mode, par, y, 2 if be >= 0 else 0)
    c = LEVEL_C[('N', be)] + (2 if m1 == 'E' else 0)
    out = [(c, A + b + 1 - sh - c)]
    if k == 2:
        a2, b2 = L[1]
        c2 = 6 if b2 == 0 else 2
        out.append((c2, a2 + b2 + 1 - c2))
    ak, bk = L[k]
    return (m1, p1, y1, out + [(ak + 2, bk - 2)] + L[k + 1:], tail)


def parse_levels(rest):
    """Levels (a, b) of a rest text, and the tail (trailing 110 count, bits) that is not a level."""
    bits = ''.join('110' * int(t[1:]) if t[0] == 'W' else '100' * int(t[1:]) if t[0] == 'V' else t
                   for t in rest.split())
    i, L = 0, []
    while True:
        a = 0
        while bits.startswith('110', i):
            a, i = a + 1, i + 3
        if not bits.startswith('11', i):
            return L, (a, bits[i:])
        i, b = i + 2, 0
        while bits.startswith('100', i):
            b, i = b + 1, i + 3
        L.append((a, b))


def level_state(st):
    """The level state of a classified phase start (None for the transient '?' forms)."""
    mode, par, y, L1, rest = st
    if mode == '?':
        return None
    L, tail = parse_levels(rest)
    return (mode, par, y, [(L1[0], L1[1] + 1)] + L, tail)


def regular(ls):
    return ls[3][0][1] >= 0


def state_of(ls):
    """Back to a classified phase start (only for regular level states)."""
    mode, par, y, L, (ta, tb) = ls
    rest = ' '.join(f'W{a} 11 V{b}' for a, b in L[1:]) + f' W{ta} {tb}'
    return [mode, par, y, [L[0][0], L[0][1] - 1], rest.strip()]


def lhybrid(st, nphases, ymin=400, check=False, rule=None):
    """Front map and level resets where they decide the phase, the exact machine otherwise (with check=True also
    on every reset, which must agree).  Yields (n, source, level state or None, machine state or None)."""
    ls, tm = level_state(st), st
    acc = None
    rule = rule or lstep
    for n in range(1, nphases + 1):
        pred = rule(ls) if ls is not None and ls[2] >= ymin else None
        near = ls is not None and (ls[3][0][1] <= 3)
        if pred is not None and regular(pred) and regular(ls) and not (check and near):
            ls, tm = pred, None
            yield n, 'map', ls, None
            continue
        if tm is None:
            tm = state_of(ls)
        if acc is None:
            acc = Accelerator(build(tm))
        res = tm_next(tm, acc)
        if res[0] == 'HALT':
            yield n, 'HALT', ls, tm
            return
        tm = res[0]
        got = level_state(tm)
        if pred is not None:
            same = (pred[:3] == tuple(tm[:3]) and (pred[3] == got[3][:len(pred[3])] or bits_eq(pred, got))) \
                if got is not None else \
                (pred[2] == tm[2] and (tm[1] == 0 or pred[:2] == ('N', tm[1])))
            if not same:
                raise AssertionError(f'level rule disagrees at phase {n}: {ls[:2]} {ls[3][:3]}')
        ls = got if got is not None else pred
        yield n, ('tm' if pred is None else 'checked'), ls, tm


def bits_eq(x, g):
    """The same tape behind the front, whatever the parse (trailing zeros dropped)."""
    def b(L, t):
        return (''.join('110' * a + '11' + '100' * c for a, c in L) + '110' * t[0] + t[1]).rstrip('0')
    return b(x[3], x[4]) == b(g[3], g[4])


START = ['N', 2, 72, [12, 26], 'W10 11 V4 W2 11 V2 W2 11100 W2 1110011']   # the phase start at step 58,427


def digits(y):
    return int(y.bit_length() * 0.30102999566) + 1


def summary(st):
    mode, par, y, L1, rest = st
    return {'mode': mode, 'par': par, 'ydigits': digits(y), 'y_mod_3': y % 3, 'L1': L1, 'rest': rest}


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
    for i, src, st in hybrid(START, n):
        if src == 'HALT':
            print(json.dumps({'n': i, 'HALT': True, 'from': summary(st)}))
            break
        if i % 1000 == 0 or i == n:
            print(json.dumps(dict(n=i, **summary(st))), flush=True)
