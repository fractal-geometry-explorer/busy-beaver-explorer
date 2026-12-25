#!/usr/bin/env python3
"""A fast exact run of the two paired machines on the digit rules proved in lean/Dsweep.lean (25 December 2026).

    python3 py/carries.py b1|b2 check                 the engine against single sweeps, one by one and in long pieces
    python3 py/carries.py b1|b2 goto                  from blank tape to the steps of data/b?_lean_last.txt and
                                                      data/margins_ckpt_b?.txt (states of the older engine lean.py,
                                                      10^136, 10^138 and 10^261 steps); the digits must be the same
    python3 py/carries.py b1|b2 run SECONDS [--ck FILE] [--digits N]
                                                      from blank tape, or from the checkpoint, up to 10^N steps

b1 = 1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---, b2 = 1RB0LC_1LA0RD_1RA0LA_1RE1RD_1RA1RF_1LC---.

Every move is a composition of the rules of dsweep_check.rules (the list that writes the Lean file), so nothing is
assumed about the shape of the tape.  Three layers:
  base_rule   one sweep, as a rule on the digits it reads: guards (a run, or a sum of runs, is >= c or == c), the new
              digits (each run is a constant plus some old runs) and the step count (linear in the runs).
  exc(P)      an excursion: all sweeps until one needs a digit beyond P.  It is built from excursions of P without its
              last digit and single sweeps that read that digit, and kept for the next time its guards hold.
  carries     digits 0..L are the low part, the digits beyond are a plain ternary counter (Z -> O -> T -> Z) fed by
              carries.  When the low part comes back to a state in which the composed rule of its last M carries
              applies again, that rule is applied K times at once: runs move by a constant each time, so steps are a
              sum of an arithmetic progression, and the carries go into the counter in closed form.
A state that no rule matches (a halt, or a case the table does not have) stops the run with its digits.
"""
import collections
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dsweep_check as K  # noqa: E402

sys.setrecursionlimit(100000)
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
WZ, WO, WT, WE = ('blk', 1, 5), ('O',), ('blk', 3, 3), ('blk', 1, 2)
VAL, WALL = {WZ: 0, WO: 1, WT: 2}, [WZ, WO, WT]

# ---- the ternary counter: stop digits Z, O take 1, 2 blocks from the digit before them, a digit T passes the carry on
PRE = {v: [0] + [sum((1, 2, 0)[(v + i) % 3] for i in range(k)) for k in (1, 2)] for v in range(3)}


def paid(v, c):
    """blocks taken from a digit by c carries into the next digit, which starts at value v"""
    q, r = divmod(c, 3)
    return 3 * q + PRE[v][r]


def paid_sum(v, n):
    """sum of paid(v, i) for i < n"""
    q, r = divmod(n, 3)
    return q * (PRE[v][1] + PRE[v][2]) + 9 * (q * (q - 1) // 2) + 3 * q * r + sum(PRE[v][:r])


def max_carries(v, run):
    """the largest c with paid(v, c) <= run"""
    c = 3 * (run // 3)
    while paid(v, c + 1) <= run:
        c += 1
    return c


# ---- composed rules
SENTINEL = (('S',), 0)
B11 = ('blk', 1, 1)


class Rule:
    """n digits read; eq, ge: guards (indices, c) on the sum of those runs; out: digits (wall, c, indices), the run
    being c plus the old runs at the indices; steps = sc + sum sv[i] * run i; sw sweeps"""
    __slots__ = ('n', 'ge', 'eq', 'out', 'sc', 'sv', 'sw')


def runs(P):
    return [x for _, x in P]


def identity(P):
    r = Rule()
    r.n, r.ge, r.eq, r.sc, r.sv, r.sw = len(P), {}, {}, 0, [0] * len(P), 0
    r.out = [(w, 0, (i,)) for i, (w, _) in enumerate(P)]
    return r


def holds(r, xs):
    return all(sum(xs[i] for i in v) == c for v, c in r.eq) and all(sum(xs[i] for i in v) >= c for v, c in r.ge)


def apply(r, xs):
    return ([(w, c + sum(xs[i] for i in v)) for w, c, v in r.out],
            r.sc + sum(a * x for a, x in zip(r.sv, xs) if a))


def compose(A, B):
    """A (guards still dicts) becomes: A, then B on the first B.n digits"""
    ao = A.out

    def sub(v):
        c, q = 0, ()
        for i in v:
            c += ao[i][1]
            q += ao[i][2]
        return c, tuple(sorted(q))
    for v, c in B.eq:
        k, q = sub(v)
        if q:
            assert A.eq.get(q, c - k) == c - k
            A.eq[q] = c - k
        else:
            assert k == c
    for v, c in B.ge:
        k, q = sub(v)
        if not q:
            assert k >= c
        elif c > k and q not in A.eq and A.ge.get(q, 0) < c - k:
            A.ge[q] = c - k
    s = A.sc + B.sc
    for a, (_, c, v) in zip(B.sv, ao):
        if a:
            s += a * c
            for i in v:
                A.sv[i] += a
    A.sc = s
    A.sw += B.sw
    out = []
    for w, c, v in B.out:
        k, q = sub(v)
        out.append((w, c + k, q))
    A.out = out + ao[B.n:]


def freeze(A):
    A.ge = [(v, c) for v, c in A.ge.items() if v not in A.eq]
    A.eq = list(A.eq.items())
    return A


class Machine:
    LOW = 13          # digits 0..LOW are the low part
    MEMO = 60000      # excursions kept before the table is emptied

    def __init__(self, which):
        self.which, self.table = which, K.rules(which)
        self.memo, self.base, self.known, self.stuck = {}, {}, {}, set()
        self.cnt = collections.Counter()
        self.misses = self.steps = self.sweeps = 0
        self.low, self.up = [], []
        self.used = set()
        self.limit = None
        self.low_carry = [self.low_carry_rule(i) for i in range(3)]

    # -- one sweep
    def raw(self, ds):
        for r in self.table:
            env = r.match(ds)
            if env is not None:
                return r, K.canon(r.apply(env)), r.steps(env)
        return None

    def base_rule(self, P):
        """the next sweep as a Rule on a prefix of P, or None if it needs more digits than P"""
        ws, xs = tuple(w for w, _ in P), runs(P)
        n, first = len(P), 1
        while first < n and ws[first] == WT:
            first += 1
        for m in range(first, n + 1):
            for r in self.base.get(ws[:m], ()):
                if holds(r, xs):
                    return r
        # the rules tell runs apart only below 5, so this answer depends on the runs cut at 9 (make_base tries 0..8)
        cut = (ws, tuple(min(x, 9) for x in xs))
        if cut in self.stuck:
            return None
        for m in range(first, n + 1):
            q = self.raw(P[:m] + [SENTINEL])
            if q and q[1][-2] != (B11, 0):   # an empty b1_1 merges with a next b1_1, so it has to be seen
                return self.make_base(ws[:m], xs[:m], q[0])
        self.stuck.add(cut)
        return None

    def make_base(self, ws, x0, rule):
        """turn one rule of the table, on digits with walls ws, into a Rule: guards and coefficients are read off by
        trying it on other runs"""
        m = len(ws)
        self.used.add(rule.name)

        def f(xs):
            q = self.raw([(w, x) for w, x in zip(ws, xs)] + [SENTINEL])
            if q is None or q[0] is not rule:
                return None
            return q[1][:-1], q[2]
        r = Rule()
        r.n, r.eq, r.ge, r.sw, r.sv = m, [], [], 1, [0] * m
        b = f(x0)
        walls, cs, vs, r.sc = [w for w, _ in b[0]], runs(b[0]), [() for _ in b[0]], b[1]
        for i in range(m):
            fits = [f(x0[:i] + [y] + x0[i + 1:]) is not None for y in range(9)]
            if x0[i] < 9 and sum(fits) == 1:
                r.eq.append(((i,), x0[i]))
                continue
            c = fits.index(True)
            assert all(fits[c:]) and x0[i] >= c
            if c:
                r.ge.append(((i,), c))
            g = f(x0[:i] + [x0[i] + 1] + x0[i + 1:])
            assert [w for w, _ in g[0]] == walls
            for j, (_, x) in enumerate(g[0]):
                assert x - b[0][j][1] in (0, 1)
                if x != b[0][j][1]:
                    vs[j] += (i,)
                    cs[j] -= x0[i]
            r.sv[i] = g[1] - b[1]
            r.sc -= r.sv[i] * x0[i]
        r.out = list(zip(walls, cs, vs))
        assert apply(r, x0) == b
        self.base.setdefault(ws, []).append(r)
        return r

    # -- excursions
    def exc(self, P):
        """all sweeps until one needs a digit beyond P"""
        key, xs = tuple(w for w, _ in P), runs(P)
        # kept rules: digits' walls -> the sums that are fixed -> their values -> rules
        kept = self.memo.setdefault(key, {})
        for fixed, table in kept.items():
            for r in table.get(tuple([sum([xs[i] for i in v]) for v in fixed]), ()):
                for v, c in r.ge:
                    if sum([xs[i] for i in v]) < c:
                        break
                else:
                    return r
        self.misses += 1
        A, cur = identity(P), P
        while True:
            if len(cur) > 1:
                e = self.exc(cur[:-1])
                if e.sw:
                    compose(A, e)
                    cur = apply(e, runs(cur[:-1]))[0] + cur[-1:]
            b = self.base_rule(cur)
            if b is None:
                break
            compose(A, b)
            cur = apply(b, runs(cur[:b.n]))[0] + cur[b.n:]
        freeze(A)
        assert holds(A, xs)
        A.eq.sort()
        kept.setdefault(tuple(v for v, _ in A.eq), {}).setdefault(tuple(c for _, c in A.eq), []).append(A)
        return A

    # -- the state
    def state(self):
        return self.low + self.up

    def set(self, P):
        self.low, self.up = P[:self.LOW + 1], P[self.LOW + 1:]

    def do(self, r):
        P = self.state()
        o, t = apply(r, runs(P[:r.n]))
        self.steps += t
        self.sweeps += r.sw
        self.set(o + P[r.n:])

    def single(self):
        q = self.raw(self.state())
        if q is None:
            print('NO RULE after %d sweeps, %d steps: %s' % (self.sweeps, self.steps, K.show(self.state(), 30)))
            sys.exit(3)
        self.used.add(q[0].name)
        self.set(q[1])
        self.steps += q[2]
        self.sweeps += 1

    # -- carries
    def low_carry_rule(self, loss):
        """low digits all T, a carry passes: the low part of the sweep; the top low digit pays `loss`"""
        L, r = self.LOW, Rule()
        r.n, r.eq, r.ge, r.sw, r.sc, r.sv = L + 1, [], [((L,), 2)], 1, 16 * L, [12] * (L + 1)
        r.out = [(WE, 2, (0,))] + [(WZ, 0, (i,)) for i in range(1, L)] + [(WZ, -loss, (L,))]
        return r

    def carry(self, A):
        """sweeps up to and with the next one that leaves the low part; composed on A.  False if it was not a plain
        carry into the counter (A is then of no use)"""
        if not self.up:
            e = self.exc(self.low)
            if e.sw and self.room(e.sw):
                self.do(e)
            elif e.sw:
                return self.shorter()
            if self.room(1):
                self.single()
            return False
        e = self.exc(self.low)
        if e.sw:
            if not self.room(e.sw + 1):
                return self.shorter()
            self.low, t = apply(e, runs(self.low))
            self.steps += t
            self.sweeps += e.sw
            compose(A, e)
            if len(self.low) != self.LOW + 1:
                self.set(self.state())
                return False
        low, up, j = self.low, self.up, 0
        while j < len(up) and up[j][0] == WT:
            j += 1
        if (low[0][0] != WE or low[-1][1] < 2 or any(w != WT for w, _ in low[1:]) or j == len(up)
                or up[j][0] not in VAL or (j and up[j - 1][1] < 2)):
            self.single()
            self.cnt['other sweeps'] += 1
            return False
        v = VAL[up[j][0]]
        c = self.low_carry[0 if j else 1 + v]
        compose(A, c)
        self.low, t = apply(c, runs(low))
        self.steps += t + (20, 18)[v] + sum(16 + 12 * r for _, r in up[:j])
        self.sweeps += 1
        for i in range(j):
            up[i] = (WZ, up[i][1] - (1 + v if i == j - 1 else 0))
        up[j] = (WALL[v + 1], up[j][1])
        self.cnt['carries'] += 1
        return True

    def room(self, sw):
        return self.limit is None or self.sweeps + sw <= self.limit

    def shorter(self):
        """near the wanted sweep: the longest excursion that does not pass it"""
        P = self.state()
        for k in range(min(len(P), self.LOW + 1), 0, -1):
            e = self.exc(P[:k])
            if e.sw and self.room(e.sw):
                self.do(e)
                return False
        self.single()
        return False

    def up_room(self):
        """the number of carries the plain digits above the low part can take with every run staying >= 0"""
        best, x, p = None, 0, 1
        for j, (w, _) in enumerate(self.up):
            if w not in VAL:
                break
            v = VAL[w]
            if j:
                n = (max_carries(v, self.up[j - 1][1]) + 1) * p - x - 1
                best = n if best is None else min(best, n)
            x += v * p
            p *= 3
        return p - 1 - x if best is None else min(best, p - 1 - x)

    def up_add(self, c):
        """c carries into the upper digits: the digits, and the steps beyond the low part"""
        i = 0
        while c > 0:
            w, r = self.up[i]
            v = VAL[w]
            q = (v + c) // 3
            self.steps += 38 * (c // 3) + sum((20, 18, 0)[(v + k) % 3] for k in range(c % 3))
            if q:
                v2 = VAL[self.up[i + 1][0]]
                self.steps += 16 * q + 12 * (r * q - paid_sum(v2, q))
                r -= paid(v2, q)
            self.up[i] = (WALL[(v + c) % 3], r)
            c, i = q, i + 1

    def power(self, C, M):
        """the rule C of M carries, as often as its guards, the upper digits and the wanted sweep allow"""
        xs = runs(self.low)
        n = self.up_room() // M
        if self.limit is not None:
            n = min(n, (self.limit - self.sweeps) // C.sw)
        move = [c + sum(xs[i] for i in v) - x for (_, c, v), x in zip(C.out, xs)]
        # the runs move by the same amounts every time iff the linear part of C keeps the move
        if any(sum(move[i] for i in v) != move[k] for k, (_, _, v) in enumerate(C.out)):
            return False
        if any(sum(move[i] for i in v) for v, _ in C.eq):
            return False
        for v, c in C.ge:
            d = sum(move[i] for i in v)
            if d < 0:
                n = min(n, (sum(xs[i] for i in v) - c) // -d + 1)
        if n < 1:
            return False
        self.steps += n * apply(C, xs)[1] + n * (n - 1) // 2 * sum(a * d for a, d in zip(C.sv, move))
        self.sweeps += n * C.sw
        self.low = [(w, x + n * d) for (w, x), d in zip(self.low, move)]
        self.up_add(n * M)
        self.cnt['jumps'] += 1
        return True

    def key(self):
        return tuple(w for w, _ in self.low) + ((self.up[0][0],) if self.up else ())

    def run(self, done, tick=None):
        A, n, span, ref = None, 0, 64, None
        while not done():
            if tick:
                tick()
            if self.misses > self.MEMO:
                self.memo.clear()
                self.stuck.clear()
                self.misses = 0
            k, xs = self.key(), runs(self.low)
            if any(holds(C, xs) and self.power(C, M) for C, M in self.known.get(k, ())):
                A = None
                continue
            if A is None:
                A, ref, n = identity(self.low), k, 0
            if not self.carry(A):
                A, span = None, 64
                continue
            n += 1
            if n % 3 == 0 and self.key() == ref:   # n % 3: the next digit is back, and so is what the top one pays
                xs = runs(self.low)
                if (all(sum(xs[i] for i in v) == c for v, c in A.eq.items())
                        and all(sum(xs[i] for i in v) >= c for v, c in A.ge.items())):
                    self.known.setdefault(ref, []).insert(0, (freeze(A), n))
                    self.cnt['cycles learned'] += 1
                    A, span = None, 64
                    continue
            if n >= span:
                A, span = None, 2 * span

    def info(self):
        return '10^%.2f steps, 10^%.2f sweeps, %d digits, %d carries, %d jumps, %d cycles learned: %s' % (
            log10(self.steps), log10(self.sweeps), len(self.state()),
            self.cnt['carries'], self.cnt['jumps'], self.cnt['cycles learned'], show_big(self.state(), 7))


def log10(n):
    e = max(0, n.bit_length() - 53)
    return e * math.log10(2) + math.log10(max(1, n >> e))


def show_big(ds, k):
    return ' '.join('[%s]%s' % (r if r < 10 ** 6 else '10^%.1f' % log10(r), K.show([(w, 0)]).split(']')[1])
                    for w, r in ds[:k]) + (' ...' if len(ds) > k else '')


def blank(which):
    """the first sample from blank tape (first_sample in lean/Dsweep.lean, dsweep_check.py --blank)"""
    m = Machine(which)
    m.steps = {'b1': 8, 'b2': 3}[which]
    m.set([(WE, 0)] + ([(B11, 0)] if which == 'b1' else []))
    return m


def logged(which, name='%s_lean_last.txt'):
    """the last state of a file of data/: the older engine's (digits, steps)"""
    import caccel
    import lean
    caccel.use(which)
    f = open(os.path.join(HERE, '..', 'data', name % which)).read().strip().split('\n')[-1]
    st, steps, _ = lean.parse_shown(f)
    return K.to_digits(st), steps


def goto(m, steps, tick=None):
    """run to the last sample at or before that step"""
    keep = [None]

    def past():
        if m.steps > steps:
            return True
        keep[0] = (m.state(), m.steps, m.sweeps)
        return False
    m.run(past, tick)
    # the last move went too far: again from before it, adding 2^k sweeps for falling k while they fit
    part = 1 << (m.sweeps - keep[0][2]).bit_length()
    while part:
        P, m.steps, m.sweeps = keep[0]
        m.set(P)
        m.limit = m.sweeps + part
        m.run(lambda: m.sweeps >= m.limit)
        if m.steps <= steps:
            keep[0] = (m.state(), m.steps, m.sweeps)
        part //= 2
    m.limit = None
    P, m.steps, m.sweeps = keep[0]
    m.set(P)


def slow(m, ds, steps, sweeps):
    """single sweeps with dsweep_check.step up to m's sweep count; the state must be the same"""
    while sweeps < m.sweeps:
        (_, ds, t), = K.step(m.table, ds)
        ds, steps, sweeps = K.canon(ds), steps + t, sweeps + 1
    assert (ds, steps, sweeps) == (m.state(), m.steps, m.sweeps), (K.show(ds), K.show(m.state()), steps - m.steps)
    return ds, steps, sweeps


def check(which):
    m = blank(which)
    m.LOW = 3
    m.low_carry = [m.low_carry_rule(i) for i in range(3)]
    s = (m.state(), m.steps, m.sweeps)
    m.set(m.state())
    stops = 0
    for goal in list(range(1, 400)) + list(range(400, 60001, 149)):
        m.limit = goal
        m.run(lambda: m.sweeps >= goal)
        assert m.sweeps == goal
        s = slow(m, *s)
        stops += 1
    print('%s, from blank tape: the same digits and steps as single sweeps at %d stops up to sweep %d (%s steps); %s'
          % (which, stops, m.sweeps, m.steps, dict(m.cnt)))
    # in the middle of the known run, where the low part is small: long jumps against single sweeps
    (ds, steps), sweeps = logged(which), 0
    m = Machine(which)
    m.LOW = 3
    m.low_carry = [m.low_carry_rule(i) for i in range(3)]
    m.set(ds)
    m.steps, m.sweeps = steps, sweeps
    s = (ds, steps, sweeps)
    for goal in [1, 10, 100, 1000, 10000, 40000]:
        m.limit = sweeps + goal
        m.run(lambda: m.sweeps >= m.limit)
        s = slow(m, *s)
    print('%s, from the logged state at 10^%.2f steps: the same after 40,000 more single sweeps; %s' % (
        which, log10(steps), dict(m.cnt)))


def main():
    which, mode = sys.argv[1:3]
    t0 = time.time()
    if mode == 'check':
        return check(which)
    m, last = blank(which), [0]

    def tick(every=20):
        if time.time() - t0 > last[0]:
            last[0] = time.time() - t0 + every
            print('%5.0f s: %s' % (time.time() - t0, m.info()), flush=True)
    if mode == 'goto':
        ok = True
        for name in ('%s_lean_last.txt', 'margins_ckpt_%s.txt'):
            ds, steps = logged(which, name)
            goto(m, steps, tick)
            same = (m.state(), m.steps) == (ds, steps)
            ok &= same
            print('%s, %.0f s: from blank tape to step %d (10^%.2f, sweep %d): %s' % (
                which, time.time() - t0, m.steps, log10(m.steps), m.sweeps,
                'THE SAME digits and step as the state in data/' if same else 'DIFFERENT from the state in data/')
                + name % which, flush=True)
        sys.exit(0 if ok else 1)
    opt = dict(zip(sys.argv[4::2], sys.argv[5::2]))
    ck, digits = opt.get('--ck'), float(opt.get('--digits', 'inf'))
    goal = 10 ** int(digits) if digits != float('inf') else None
    if ck and os.path.exists(ck):
        d = json.load(open(ck))
        assert d['machine'] == which
        m.steps, m.sweeps = d['steps'], d['sweeps']
        m.set([(tuple(w), r) for w, r in d['digits']])
    saved = [time.time()]

    def save():
        if ck:
            with open(ck + '.tmp', 'w') as f:
                json.dump({'machine': which, 'steps': m.steps, 'sweeps': m.sweeps, 'digits': m.state()}, f)
            os.replace(ck + '.tmp', ck)
        saved[0] = time.time()

    def tick2():
        tick(60)
        if time.time() - saved[0] > 60:
            save()
    m.run(lambda: time.time() - t0 > float(sys.argv[3]) or (goal is not None and m.steps >= goal), tick2)
    save()
    print('%s, stop after %.0f s, no halt: %s; %d of %d rules of the table used' % (
        which, time.time() - t0, m.info(), len(m.used), len(m.table)))


if __name__ == '__main__':
    main()
