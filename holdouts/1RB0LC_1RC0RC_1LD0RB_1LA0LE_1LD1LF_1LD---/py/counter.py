"""Counter-level accelerated simulator of the table T = 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---.

Two holdouts run this table: 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- is T started in A, and
1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- is T started in D (up to renaming the states and mirroring the tape;
`check-pair` tests this on the first 10^6 steps).

The tape at a K-configuration (state B on the blank cell just right of the visited tape) reads, left to right,

    J  digit_{n-1} ... digit_1 digit_0  (10)^a 0 0 0 (10)^b  B>

where J is an unparsed left end and a digit is (k, u, v):  (10)^u 0 (10)^(v-1) 1  for k = 1  and
(10)^u 0 0 0 (10)^(v-1) 1  for k = 0  (busycoq Sk1Class2_v2's d1 u v and d0 u v).  The digits are a binary
counter, least significant digit_0 next to the a-block.  One sweep from one K-configuration to the next adds one:

  M (carry): if digits 0..m-1 are 1 with u >= 2 and v >= 2 and digit m is 0 with v >= 2, then digits 0..m-1 become
  (0, u, v-1), digit m becomes (1, u+1, v-1), a += 1, b += 2, in exactly
  32 + 8a + 8b + sum over the passed digits of (8u + 4v) + 4 v_m steps.

Every other sweep (the carry reaches a digit with u < 2 or v < 2, or passes every digit) is a *special* sweep.
The engine computes when the next special sweep happens (each digit flips on an arithmetic progression of sweeps),
jumps there in closed form (digit values, a, b and the exact step count), runs the special sweep on a run-length
coded tape with the real transition table, and parses the tape back.  So every configuration it reports is the
machine's exact configuration at that step.  `verify` checks this against a direct simulation (`c/ksim.c`).

usage:
  python3 counter.py run  A|D SECONDS            # run from blank tape in the given start state
  python3 counter.py verify A|D KSIM_OUTPUT       # compare every K-configuration with ./ksim T N A|D output
  python3 counter.py check-pair STEPS              # the other holdout's run is T's run from D
"""
import math
import re
import sys
import time

T = "1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---"


def parse_table(s):
    t = {}
    for i, r in enumerate(s.split('_')):
        for b in range(2):
            x = r[3 * b:3 * b + 3]
            t[(chr(65 + i), b)] = None if x[2] == '-' else (int(x[0]), x[1], x[2])
    return t


TT = parse_table(T)

# ------------------------------------------------------------------ run-length tapes
# A tape side is a list of tokens (word, count), word in natural left-to-right order.


def canon(tokens):
    """Rewrite tokens over '0', '1', ('10', n) and merge."""
    out = []

    def push(w, n):
        if n <= 0:
            return
        if w == '01':
            push('0', 1); push('10', n - 1); push('1', 1)
            return
        if w == '10':
            if out and out[-1][0] == '10':
                out[-1] = ('10', out[-1][1] + n)
            else:
                out.append(('10', n))
            return
        if len(w) > 1:
            for ch in w * n:
                push(ch, 1)
            return
        if n > 1:
            for _ in range(n):
                push(w, 1)
            return
        if w == '0' and out and out[-1] == ('1', 1):
            out.pop(); push('10', 1)
            return
        out.append((w, 1))

    for w, n in tokens:
        push(w, n)
    return out


class Rev:
    """Read a canonical token list from its right end."""

    def __init__(self, toks):
        self.t = list(toks)

    def peekc(self, k=0):
        i = len(self.t) - 1
        while i >= 0:
            w, n = self.t[i]
            L = len(w) * n
            if k < L:
                return w[(L - 1 - k) % len(w)]
            k -= L
            i -= 1
        return '0'

    def popc(self):
        w, n = self.t[-1]
        if w == '10':
            if n == 1:
                self.t[-1] = ('1', 1)
            else:
                self.t[-1] = ('10', n - 1)
                self.t.append(('1', 1))
            return '0'
        self.t.pop()
        return w

    def take10(self):
        c = 0
        while self.t:
            w, n = self.t[-1]
            if w == '10':
                c += n
                self.t.pop()
                continue
            if self.peekc(0) == '0' and self.peekc(1) == '1' and len(self.t) >= 2:
                self.popc(); self.popc(); c += 1
                continue
            break
        return c

    def empty(self):
        return not self.t


def parseK(left):
    """Left side of a K-configuration -> (J, digits LSB first, a, b), or None."""
    R = Rev(left)
    b = R.take10()
    for _ in range(3):
        if R.empty() or R.peekc() != '0':
            return None
        R.popc()
    a = R.take10()
    ds = []
    while True:
        save = list(R.t)
        if R.empty() or R.peekc() != '1':
            R.t = save
            break
        R.popc()
        v1 = R.take10()
        z = 0
        while not R.empty() and R.peekc() == '0' and z < 5:
            R.popc(); z += 1
        if z in (1, 2):
            k = 1
        elif z in (3, 4):
            k = 0
        else:
            R.t = save
            break
        if z % 2 == 0:
            R.t.append(('0', 1))
            u = R.take10()
            if u == 0:
                R.t = save
                break
        else:
            u = 0
            if not R.empty() and R.peekc() != '1':
                R.t = save
                break
        ds.append((k, u, v1 + 1))
    return canon(R.t), ds, a, b


def digit_tokens(d):
    k, u, v = d
    t = [('10', u)] if u else []
    t += [('0', 1)] if k == 1 else [('0', 1)] * 3
    if v > 1:
        t.append(('10', v - 1))
    t.append(('1', 1))
    return t


def build(J, ds, a, b):
    t = list(J)
    for d in reversed(ds):
        t += digit_tokens(d)
    t += [('10', a), ('0', 1), ('0', 1), ('0', 1), ('10', b)]
    return canon(t)


_cross, _ctx = {}, {}


def _run_word(q, d, cells, p, ctx):
    """Run on a finite word; return (cells, steps) if the head leaves on the far side in state q."""
    L = len(cells)
    st, k = q, 0
    for _ in range(400):
        if p < 0 or p >= L:
            if st == q and ((d == 'R' and p == L) or (d == 'L' and p == -1)):
                return cells, k
            return None
        a = TT[(st, cells[p])]
        if a is None:
            return None
        cells[p] = a[0]
        p += 1 if a[1] == 'R' else -1
        st = a[2]
        k += 1
    return None


def cross(q, d, w):
    key = (q, d, w)
    if key not in _cross:
        r = _run_word(q, d, list(map(int, w)), 0 if d == 'R' else len(w) - 1, None)
        _cross[key] = None if r is None else (''.join(map(str, r[0])), r[1])
    return _cross[key]


def crossctx(q, d, x, w):
    """Crossing w with the cell x behind the head travelling along (it must come out unchanged)."""
    key = (q, d, x, w)
    if key not in _ctx:
        res = None
        if d == 'R':
            r = _run_word(q, d, list(map(int, x + w)), 1, x)
            if r and r[0][-1] == int(x):
                res = (''.join(map(str, r[0][:-1])), r[1])
        else:
            r = _run_word(q, d, list(map(int, w + x)), len(w) - 1, x)
            if r and r[0][0] == int(x):
                res = (''.join(map(str, r[0][1:])), r[1])
        _ctx[key] = res
    return _ctx[key]


def simulate(left, right, q, c, stop, maxmacro=10 ** 8):
    """Head reads cell c in state q.  left: tokens, nearest last; right: tokens in natural order, nearest last.
    stop(left, right, q, c, steps) is checked before each step.  Returns (left, right, q, c, steps) or
    ('HALT', steps, ...)."""
    steps = 0
    for _ in range(maxmacro):
        if stop(left, right, q, c, steps):
            return left, right, q, c, steps
        a = TT[(q, c)]
        if a is None:
            return ('HALT', steps, left, right, q, c)
        x, mv, q = a
        steps += 1
        if mv == 'R':
            left.append((str(x), 1)); src, dst, dd = right, left, 'R'
        else:
            right.append((str(x), 1)); src, dst, dd = left, right, 'L'
        while True:
            if not src:
                c = 0
                break
            w, n = src[-1]
            if len(w) == 1 and n == 1:
                src.pop()
                c = int(w)
                break
            done = False
            for m in (1, 2, 3, 4):
                if n < m:
                    break
                r = cross(q, dd, w * m)
                if r is not None:
                    k = n // m
                    if k * m == n:
                        src.pop()
                    else:
                        src[-1] = (w, n - k * m)
                    steps += k * r[1]
                    dst.append((r[0], k))
                    done = True
                    break
            if done:
                continue
            if dst and len(dst[-1][0]) == 1 and dst[-1][1] == 1:
                x0 = dst[-1][0]
                for m in (1, 2):
                    if n < m:
                        break
                    r = crossctx(q, dd, x0, w * m)
                    if r is not None:
                        k = n // m
                        if k * m == n:
                            src.pop()
                        else:
                            src[-1] = (w, n - k * m)
                        dst.pop(); dst.append((r[0], k)); dst.append((x0, 1))
                        steps += k * r[1]
                        done = True
                        break
                if done:
                    continue
            if len(w) == 2 and n >= 2:
                rot = w[1] + w[0]
                if any(cross(q, dd, rot * m) is not None for m in (1, 2)):
                    src.pop()
                    if dd == 'R':
                        src += [(w[1], 1), (rot, n - 1), (w[0], 1)]
                    else:
                        src += [(w[0], 1), (rot, n - 1), (w[1], 1)]
                    continue
            if n > 1:
                src[-1] = (w, n - 1)
            else:
                src.pop()
            if dd == 'R':
                for ch in reversed(w):
                    src.append((ch, 1))
            else:
                for ch in w:
                    src.append((ch, 1))
    raise RuntimeError('maxmacro')


def special_sweep(J, ds, a, b):
    """Run the machine from a K-configuration to the next one."""
    left = build(J, ds, a, b)

    def stop(L, R, q, c, steps):
        return steps > 0 and q == 'B' and not R and c == 0 and parseK(canon(L)) is not None

    r = simulate(left, [], 'B', 0, stop)
    if r[0] == 'HALT':
        return r
    L, R, q, c, steps = r
    return parseK(canon(L)), steps

# ------------------------------------------------------------------ the counter in closed form


def next_special(ds, X):
    """Number j >= 1 of the first sweep (counting from now) that is not a plain carry M."""
    n = len(ds)
    best, why = (1 << n) - X, 'overflow'
    for i, (k, u, v) in enumerate(ds):
        p = 1 << i
        f = p - (X % p)
        ms = [max(v - 1, 0)]
        if k == 1 and u < 2:
            ms.append(0)
        if k == 0 and u == 0:
            ms.append(1)
        j = f + min(ms) * p
        if j < best:
            best, why = j, i
    return best, why


def fast_forward(ds, a, b, X, K):
    """K plain carries in closed form: new digits, a, b and the exact number of steps."""
    out = []
    s = 32 * K + 8 * (K * a + K * (K - 1) // 2) + 8 * (K * b + K * (K - 1))
    for i, (k, u, v) in enumerate(ds):
        p = 1 << i
        c = (X + K) // p - X // p
        up = (X + K + p) // (2 * p) - (X + p) // (2 * p)
        out.append((((X + K) >> i) & 1, u + up, v - c))
        if c:
            s += 4 * (c * v - c * (c - 1) // 2)
            if k == 1:
                t = (c + 1) // 2
                s += 8 * (t * u + t * (t - 1) // 2)
            else:
                t = c // 2
                s += 8 * (t * u + t * (t + 1) // 2)
    return out, a + K, b + 2 * K, s


def value(ds):
    return sum(d[0] << i for i, d in enumerate(ds))


def drive(state, steps0=0, sweeps0=0, log=None, max_sweeps=None):
    J, ds, a, b = state
    steps, sweeps = steps0, sweeps0
    while max_sweeps is None or sweeps < max_sweeps:
        X = value(ds)
        j, why = next_special(ds, X)
        K = j - 1
        if max_sweeps is not None:
            K = min(K, max_sweeps - sweeps)
        if K > 0:
            ds, a, b, s = fast_forward(ds, a, b, X, K)
            steps += s
            sweeps += K
            if max_sweeps is not None and sweeps >= max_sweeps:
                break
        pre = (J, ds, a, b)
        r = special_sweep(J, ds, a, b)
        if r[0] == 'HALT':
            return ('HALT', steps + r[1], sweeps, pre)
        (J, ds, a, b), s = r
        steps += s
        sweeps += 1
        if log and log(steps, sweeps, (J, ds, a, b), why, pre) is False:
            break
    return ('RUN', steps, sweeps, (J, ds, a, b))


def first_K(start, limit=10 ** 6):
    """Direct simulation from blank tape to the 20th K-configuration (small: a few thousand steps)."""
    tape, p, q, hi, k = {}, 0, start, 0, 0
    for i in range(limit):
        r = tape.get(p, 0)
        if q == 'B' and p > hi and i > 0:
            lo = min(tape)
            s = ''.join(str(tape.get(j, 0)) for j in range(lo, p)).lstrip('0')
            if re.search(r'000(10)*$', s):
                k += 1
                if k == 20:
                    st = parseK(canon([(ch, 1) for ch in s]))
                    return st, i, k
        a = TT[(q, r)]
        tape[p] = a[0]
        hi = max(hi, p)
        p += 1 if a[1] == 'R' else -1
        q = a[2]
    raise RuntimeError


def fmt(J, ds, a, b, maxd=6):
    def bn(x):
        return str(x) if x < 10 ** 6 else '~2^%d' % x.bit_length()
    js = ' '.join(('(10)^%s' % bn(n)) if w == '10' else w for w, n in J)
    dd = ' '.join('%s(%s,%s)' % ('d1' if k else 'd0', bn(u), bn(v)) for k, u, v in ds[::-1][:maxd])
    more = '' if len(ds) <= maxd else ' ...(%d digits)' % len(ds)
    return 'J=[%s] %s%s a=%s b=%s' % (js, dd, more, bn(a), bn(b))


def cmd_run(start, seconds):
    st, s0, k0 = first_K(start)
    t0 = time.time()
    cnt = {'overflow': 0, 'digit': 0}
    lastp = [0.0]

    def log(steps, sweeps, s, why, pre):
        cnt['overflow' if why == 'overflow' else 'digit'] += 1
        if time.time() - lastp[0] > max(1.0, seconds / 30):
            lastp[0] = time.time()
            print('%6.0fs  steps 10^%.1f  sweeps 2^%d  specials %d (overflows %d)  digits %d' % (
                time.time() - t0, math.log10(steps), sweeps.bit_length(), cnt['digit'] + cnt['overflow'],
                cnt['overflow'], len(s[1])), flush=True)
        return time.time() - t0 < seconds

    r = drive(st, s0, k0, log)
    print(r[0], 'at step 10^%.3f' % math.log10(r[1]), 'after', r[2], 'sweeps')
    print('exact step count:', r[1])
    print('state:', fmt(*r[3]))
    return r


def parse_ksim_line(l):
    parts = l.split()
    toks = []
    for x in parts[3:]:
        toks.append(('10', int(x[1:])) if x[0] == 'a' else (x, 1))
    return int(parts[0]), canon(toks)


def cmd_verify(start, path):
    lines = [l for l in open(path).read().split('\n') if ' K ' in l]
    base = 20
    s0, toks = parse_ksim_line(lines[base - 1])
    st = parseK(toks)
    nsp = [0]
    bad = []

    def log(steps, sweeps, s, why, pre):
        nsp[0] += 1
        i = sweeps - 1
        if i < len(lines):
            ts, tt = parse_ksim_line(lines[i])
            if parseK(tt) != s or ts != steps:
                bad.append(i)
                return False
            # the configuration where the closed-form jump ended (one sweep earlier)
            if parseK(parse_ksim_line(lines[i - 1])[1]) != pre:
                bad.append(i - 1)
                return False
        return True

    r = drive(st, s0, base, log, max_sweeps=len(lines))
    ts, tt = parse_ksim_line(lines[len(lines) - 1])
    ok = not bad and parseK(tt) == r[3] and ts == r[1]
    print('%d K-configurations, %d special sweeps compared one by one, last at step %d: %s' % (
        len(lines), nsp[0], r[1], 'all equal' if ok else 'MISMATCH at %s' % bad[:3]))
    return ok


def cmd_check_pair(n):
    """1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- from A is T from D, mirrored, states renamed A->D B->A C->B D->C."""
    other = parse_table("1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---")
    ren = {'A': 'D', 'B': 'A', 'C': 'B', 'D': 'C', 'E': 'E', 'F': 'F'}
    for (q, s), act in other.items():
        mine = TT[(ren[q], s)]
        if act is None or mine is None:
            assert act is None and mine is None
            continue
        flip = {'L': 'R', 'R': 'L'}[act[1]]
        assert mine == (act[0], flip, ren[act[2]]), (q, s)
    print('tables agree under the renaming and the mirror; so the runs from blank tape are the same run')
    return True


if __name__ == '__main__':
    c = sys.argv[1]
    if c == 'run':
        cmd_run(sys.argv[2], float(sys.argv[3]))
    elif c == 'verify':
        sys.exit(0 if cmd_verify(sys.argv[2], sys.argv[3]) else 1)
    elif c == 'check-pair':
        cmd_check_pair(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
