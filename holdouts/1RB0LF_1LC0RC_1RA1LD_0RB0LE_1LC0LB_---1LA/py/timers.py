"""The whole tape of the base-4 wall counter 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA followed as a list of timers.

Digit i (from the left) loses 4^(i-1) words per cycle; its life is run/4^(i-1), in cycles.  The program starts from the exact
state at 4.79*10^63 steps, at the first tape whose last digit is back at life 4608 (home), and goes from home to home:

steady    While no digit runs out, 14 cycles lower every life by 14 and add one digit (bottom.py steady).  Done in closed form.
merge     When a digit is about to run out, a small tape is run exactly (event engine): the digits near the ones that run out,
          the end of the tape, and in place of every long stretch in between about 150 digits with huge runs.  What happens to
          the huge runs (their lives are multiplied by 4^s and lowered by a constant) is what happens to the whole stretch.
          If a digit of the stretch would run out too, it is written out and the small tape is run again.
repeat    If the tape is an earlier one, that much later, with a block of digits put in, and this was seen for one more full
          period, the block is put in as often as the digits to the left of the end live.

A digit is stored as life (a fraction, rounded at 2^-100 if it is long) and the last p bits of its run; the digits at the left
end, and digits whose run is found to be 4^(i-1)*life + k with a fraction k, are kept exactly.  What is not known is filled with
random bits, differently in three small tapes, and long stretches have another length in the third (the same mod 27, because the
last bits also depend on remainders mod 3).  p is the number of last bits on which the three results agree, so it is an estimate.
If the unknown bits decide when the tape is home or which digits are left, the program goes on with the first small tape and
marks the merge with "?": from there on it follows a possible tape.  So a run is measured, not proved.

run SECONDS FILE     go on from FILE (pickle), or start it
check N              the first N merges on the full tape with the event engine, compared with this program digit by digit
                     (N = 3: 2 min, N = 6: about 15 min; the steady stretches in between are done in closed form in both)

usage: python3 timers.py run 600 /tmp/timers.pkl | check 3
"""
import multiprocessing as mp
import os
import pickle
import random
import sys
import time
from fractions import Fraction as Q

import bottom as B
from bottom import E, Run

K = 216                      # bits kept of a run
PAD = 150                    # digits in place of a long stretch (and up to 26 more: the length mod 27 is kept)
HUGE = 2 ** 400
HOME = 4824757               # the last digit at home: 4^(i-1)*4608 + HOME
KAPPA = Q(15250103, 3)
KS = 15250103 * pow(3, -1, 2 ** K) % 2 ** K      # a digit of the steady stretch: 4^(i-1)*life + 15250103/3
NEW = Q(11734, 3)            # life of the last one at home
TOL = Q(1, 2 ** 30)


class GapError(Exception):
    pass


# ------------------------------------------------------------------ lists of digits
def rnd(life, bits=95):
    r = Q(round(life * 3 * 2 ** 20), 3 * 2 ** 20)
    return r if abs(r - life) < Q(1, 2 ** bits) else Q(round(life * 3 * 2 ** 100), 3 * 2 ** 100)


class Seg:
    """n digits with lives l, l + st, ...; the runs are r mod 2^p.  x is the exact run (one digit at the left end) or None.
    If k is not None, l is exact and the run of the digit at place i is exactly 4^(i-1)*life + k"""
    def __init__(s, n, l, st, r, p, x=None, k=None):
        s.n, s.l, s.st, s.r, s.p, s.x, s.k = n, l, st, r % 2 ** p, p, x, k


class Rep:
    """n copies of a list of digits; every life in copy k is larger by k*st"""
    x = None

    def __init__(s, n, body, st):
        s.n, s.body, s.st = n, body, st


def width(s):
    return 1 if isinstance(s, Seg) else total(s.body)


def total(S):
    return sum(s.n * width(s) for s in S)


def lowest(S):
    return min(s.l if isinstance(s, Seg) else lowest(s.body) for s in S)


def least_p(S):
    return min([s.p if isinstance(s, Seg) else least_p(s.body) for s in S if s.x is None] or [K])


def join(S):
    """neighbouring digits with equal spacing and equal last bits become one Seg"""
    out = []
    for s in S:
        if not s.n:
            continue
        if isinstance(s, Rep) or not out or isinstance(out[-1], Rep):
            out.append(s)
            continue
        q, p = out[-1], min(out[-1].p, s.p)
        d = s.l - (q.l + (q.n - 1) * q.st)
        if s.x is q.x is None and s.k == q.k and p > 64 and (q.r - s.r) % 2 ** p == 0 and d > 0 and \
                (q.n == 1 or q.st == d) and (s.n == 1 or s.st == d):
            out[-1] = Seg(q.n + s.n, q.l, d, q.r, p, None, q.k)
        else:
            out.append(s)
    return out


def affine(S, f, b, r=0, p=K, exact=True):
    """lives l -> f*l - b, runs + r, at most p last bits known"""
    return [Seg(s.n, s.l * f - b, s.st * f, s.r + r, min(p, s.p), None, s.k if exact else None) if isinstance(s, Seg)
            else Rep(s.n, affine(s.body, f, b, r, p, exact), s.st * f) for s in S]


def copy(s, k):
    return affine(s.body, 1, -k * s.st)


def cut(S, a, b):
    """the digits a..b-1"""
    o, p = [], 0
    for s in S:
        w = width(s)
        x, y = max(a, p) - p, min(b, p + w * s.n) - p
        p += w * s.n
        if x >= y:
            continue
        if isinstance(s, Seg):
            o.append(Seg(y - x, s.l + x * s.st, s.st, s.r, s.p, s.x, s.k))
            continue
        (q0, r0), (q1, r1) = divmod(x, w), divmod(y, w)
        if q0 == q1:
            o += cut(copy(s, q0), r0, r1)
            continue
        if r0:
            o += cut(copy(s, q0), r0, w)
            q0 += 1
        if q1 > q0:
            o.append(Rep(q1 - q0, copy(s, q0), s.st))
        if r1:
            o += cut(copy(s, q1), 0, r1)
    return o


def digits(S):
    """one Seg per digit"""
    for s in S:
        for k in range(s.n):
            if isinstance(s, Seg):
                yield Seg(1, s.l + k * s.st, Q(0), s.r, s.p, s.x, s.k)
            else:
                yield from digits(copy(s, k))


def small(S, limit, base=0, add=0):
    """(life, position) of digits with life <= limit, sorted; at most 8 per Seg or Rep"""
    o = []
    for s in S:
        for k in range(min(s.n, 8)):
            if isinstance(s, Seg):
                z = [(s.l + k * s.st + add, base + k)] if s.l + k * s.st + add <= limit else []
            else:
                z = small(s.body, limit, base + k * width(s), add + k * s.st)
            if not z:
                break
            o += z
        base += width(s) * s.n
    return sorted(o)


def later(S, t):
    """the same digits t cycles later, if none of them runs out"""
    o, i = [], 2
    for s in S:
        if isinstance(s, Seg):          # near the left end the words taken away still reach the last K bits
            while s.n and s.x is None and i <= K // 2 + 2:
                o.append(Seg(1, s.l - t, Q(0), s.r - t * 4 ** (i - 1), s.p, None, s.k))
                s = Seg(s.n - 1, s.l + s.st, s.st, s.r, s.p, None, s.k)
                i += 1
            if s.n:
                o.append(Seg(s.n, s.l - t, s.st, s.r, s.p, None if s.x is None else s.x - t * 4 ** (i - 1), s.k))
        else:
            o += affine([s], 1, t)
        i += s.n * width(s)
    return o


def born(i, m):
    """the digits born in 14*m steady cycles, the first one at place i"""
    o = []
    for q in range(m):
        life = NEW - 14 * (m - 1 - q)
        if i + q > K // 2 + 2:
            return o + [Seg(m - q, life, Q(14), KS, K, None, KAPPA)]
        o.append(Seg(1, life, Q(0), KS + int(3 * life) * 4 ** (i + q - 1) * pow(3, -1, 2 ** K), K, None, KAPPA))
    return o


# ------------------------------------------------------------------ exact small tapes
def engine(runs, stop, limit=20000):
    """run [0]W0 [0]U + runs until it is home with all lives above stop; the new runs and the number of cycles"""
    assert min(runs) > 0
    r = Run(E, [("W0", 0), ("U", 0)] + [("U", v) for v in runs[:-1]] + [("W1", runs[-1])], 1, "E3", 0, 0, jumps=False)
    c = quiet = 0
    while c < limit:
        old = sum(w == "U" for w, _ in r.D)
        assert not r.step(), "halt"
        quiet += 1
        if quiet > 400 and not r.jumps:        # a local cycle in the middle of the tape: let the driver skip its rounds
            r.jumps, r.hist, r.idx = True, [], {}
        if sum(w == "U" for w, _ in r.D) > old + 1:
            r.jumps, quiet, c, d = False, 0, c + 1, r.D
            if r.L == 1 and r.end == "E3" and d[-1] == ("W1", 4 ** (len(d) - 2) * 4608 + HOME) and \
                    all(w == "U" for w, _ in d[1:-1]) and all(d[i][1] > 4 ** (i - 1) * stop for i in range(2, len(d))):
                return [v for _, v in d[2:]], c
    raise RuntimeError("not home after %d cycles" % c)


def small_tape(items, lens, flip, stop):
    """items: Segs of one digit, or None for a long stretch; lens: how many huge digits stand for each stretch"""
    rg, runs, g = random.Random(1), [], 0
    for x in items:
        if x is None:
            runs += [4 ** (len(runs) + 1 + j) * HUGE + 1 for j in range(lens[g])]
            g += 1
            continue
        i = len(runs) + 2
        full = 4 ** (i - 1) * x.l
        if x.x is not None:
            v = x.x
        elif 2 * i < x.p + 70:                 # life and last bits together give the run
            v = round((full - x.r) / 2 ** x.p) * 2 ** x.p + x.r
        elif x.k is not None and (full + x.k).denominator == 1:
            v = int(full + x.k)
        else:
            m = max(4, 2 * i - 82)
            junk = rg.getrandbits(m) ^ (flip * (2 * rg.getrandbits(m) + 1))
            t = (x.r + (junk << x.p)) % 2 ** m
            v = int((full - t) // 2 ** m) * 2 ** m + t
        runs.append(v)
    return engine(runs + [4 ** (len(runs) + 1) * 4608 + HOME], stop)


def parse(runs, lens):
    """the result of a small tape: ('d', life, run, place) or ('g', s, b, runs mod 2^K): lives of a stretch l -> 4^s*l - b"""
    out, g, k = [], 0, 0
    while k < len(runs) - 1:
        life = Q(runs[k], 4 ** (k + 1))
        if life < HUGE // 2:
            out.append(("d", life, runs[k], k + 2))
            k += 1
            continue
        s = next(s for s in range(200) if 4 ** s * HUGE * 2 >= life)
        lost = [Q(4 ** (s + k + j + 1) * HUGE + 1 - runs[k + j], 4 ** (k + j + 1)) for j in range(lens[g])]
        if max(lost) - min(lost) > Q(1, 2 ** 40):
            raise GapError(g, s, sorted(lost)[len(lost) // 2])
        out.append(("g", s, rnd(lost[-1]), [(v - 1) % 2 ** K for v in runs[k:k + lens[g]]],
                    lost[-1].denominator in (1, 3)))
        k += lens[g]
        g += 1
    assert g == len(lens)
    return out


def equal_bits(a, b):
    d = (a - b) % 2 ** K
    return (d & -d).bit_length() - 1 if d else K


POOL = []


def merge(S, theta=60, stop=45):
    """from a home tape with a digit about to run out to the next home tape where all lives are above stop"""
    if not POOL:
        POOL.append(mp.Pool(3))
    N, out = total(S), set()

    def around(p, b=3, f=3):
        out.update(range(max(0, p - b), min(N, p + f + 1)))
    out.update(range(next((j for j, s in enumerate(S) if s.x is None), len(S))))
    around(N - 1, 8, 0)
    for _, p in small(S, theta):
        around(p)
    for _ in range(60):
        items, gaps, p = [], [], 0
        for e in sorted(out) + [N]:
            if e - p > PAD + 27:
                items.append(None)
                gaps.append((p, e))
            else:
                items += digits(cut(S, p, e))
            items += digits(cut(S, e, e + 1))
            p = e + 1
        lens = [PAD + (b - a - PAD) % 27 for a, b in gaps]
        lens2 = [v + 27 * (1 + q % 2) for q, v in enumerate(lens)]
        res = POOL[0].starmap(small_tape, [(items, lens, 0, stop), (items, lens, 1, stop), (items, lens2, 0, stop)])
        cyc, guess = res[0][1], any(c != res[0][1] for _, c in res)
        try:
            tapes = [parse(r[0], v) for r, v in zip(res, (lens, lens, lens2))]
        except GapError as e:
            g, s, b = e.args
            dying = small(cut(S, *gaps[g]), (b + stop) / 4 ** s)
            for _, p in dying[:10]:
                around(gaps[g][0] + p)
            if not dying:
                around(gaps[g][0], 2, 5)
                around(gaps[g][1] - 1, 5, 2)
            continue
        if not guess:
            guess = len({tuple(x[0] for x in y) for y in tapes}) > 1 or any(
                abs(x[2] - y[2]) > 2 ** -30 or x[1] != y[1] if x[0] == "g" else abs(x[1] - y[1]) > 2 ** -30
                for t in tapes[1:] for x, y in zip(tapes[0], t))
        if guess:                              # unknown bits decide: go on with the first small tape
            tapes = [tapes[0]] * 3
        new, need, g = [], [], 0
        for x, y, z in zip(*tapes):
            if x[0] == "d":
                if g == 0 and x[2] == y[2] == z[2]:
                    new.append(Seg(1, rnd(x[1]), Q(0), 0, 1, x[2]))
                    continue
                if x[2] == y[2]:               # does not depend on unknown bits: run = 4^(i-1)*life + k ?
                    d = 4 ** (z[3] - x[3])
                    k = Q(d * x[2] - z[2], d - 1) if d > 1 else Q(1, 2)
                    life = Q(x[2] - k, 4 ** (x[3] - 1))
                    if 81 % k.denominator == 0 and abs(k) < 2 ** 90 and (81 * 4 ** 60 * life).denominator == 1:
                        new.append(Seg(1, life, Q(0), x[2], min(K, max(4, 2 * x[3] - 122)), None, k))
                        continue
                p = min(equal_bits(x[2], y[2]), equal_bits(x[2], z[2]), K - 8, max(4, 2 * x[3] - 82))
                new.append(Seg(1, rnd(x[1], 75 if g else 95), Q(0), x[2], p))
                continue
            (_, s, b, r, exact), (a, e) = x, gaps[g]
            need += [(l, a + p) for l, p in small(cut(S, a, e), (b + stop) / 4 ** s)]
            p = [K if exact and u == v == 0 else min(K - 8, equal_bits(u, v), equal_bits(u, w)) for u, v, w in zip(r, y[3], z[3])]
            lead = max([q + 1 for q in range(len(r)) if r[q] != r[-1]] + [0])
            assert lead < PAD - 20
            for q in range(lead):
                new += affine(cut(S, a + q, a + q + 1), 4 ** s, b, r[q], p[q], exact and p[q] == K)
            new += affine(cut(S, a + lead, e), 4 ** s, b, r[-1], min(p[lead:]), exact and p[-1] == K)
            g += 1
        if not need:
            return join(new), cyc, guess
        for _, p in sorted(need)[:6]:
            around(p)
    raise RuntimeError("too many digits run out")


# ------------------------------------------------------------------ repeats
def plain(S):
    return join([Seg(s.n, s.l, s.st, s.r, s.p, None, s.k) if isinstance(s, Seg) else s for s in S])


def same(A, C):
    """equal lives"""
    A, C = plain(A), plain(C)
    return len(A) == len(C) and all(
        type(a) is type(c) and a.n == c.n and abs(a.st - c.st) <= TOL and
        (abs(a.l - c.l) <= TOL if isinstance(a, Seg) else same(a.body, c.body)) for a, c in zip(A, C))


def same_end(A, C):
    """number of digits at the right end with equal lives and equal last 40 bits"""
    k = 0
    for a, c in zip(reversed(plain(A)), reversed(plain(C))):
        if type(a) is not type(c):
            break
        if isinstance(a, Seg):
            la, lc = a.l + (a.n - 1) * a.st, c.l + (c.n - 1) * c.st
            if abs(la - lc) > TOL or equal_bits(a.r, c.r) < min(a.p, c.p, 40):
                break
        elif not same(copy(a, a.n - 1), copy(c, c.n - 1)):
            break
        st = abs(a.st - c.st) <= TOL
        k += width(a) * (min(a.n, c.n) if st else 1)
        if a.n != c.n or not st and a.n > 1:
            break
    return k


def repeat(T, S, past):
    """period, digits left of the block, digits of the block"""
    for T0, S0 in reversed(past):
        a = total(S0) - same_end(S0, S)
        b = total(S) - total(S0)
        if b > 0 and total(S0) - a >= 60 and same(later(cut(S0, 0, a), T - T0), cut(S, 0, a)):
            return T - T0, a, b


# ------------------------------------------------------------------ commands
def start():
    d = B.base().D
    return join([Seg(1, rnd(Q(d[i][1], 4 ** (i - 1))), Q(0), d[i][1], K, d[i][1] if i < 43 else None)
                 for i in range(2, len(d) - 1)])


def steady(S):
    m = max(0, min(int((lowest(S) - 25) // 14), 278))
    return join(later(S, 14 * m) + born(total(S) + 2, m)), 14 * m


def run(seconds, name):
    if os.path.exists(name):
        T, S, n, past, seen = pickle.load(open(name, "rb"))
        print(f"from cycle {T}, {n} merges")
    else:
        T, S, n, past, seen = 0, start(), 0, [], None
    t0 = time.time()
    while time.time() - t0 < seconds:
        S, t = steady(S)
        S, c, guess = merge(S)
        T += t + c
        n += 1
        print(f"{n}{'?' if guess else ''}: cycle {T}, {3 + total(S)} digits, stored as {len(S)}; {time.time() - t0:.0f} s", flush=True)
        f = repeat(T, S, past)
        past = past[-60:] + [(T, S)]
        if not f:
            seen = None
        elif not seen or seen[:2] != (f[0], f[2]):
            seen = f[0], f[2], T
        elif T - seen[2] >= f[0]:
            P, a, b = f
            r = int((lowest(cut(S, 0, a + b)) - 100) // P)
            if r > 0:
                block = affine(cut(S, a, a + b), 1, r * P)
                S = join(later(cut(S, 0, a), r * P) + [Rep(r + 1, block, P)] + cut(S, a + b, total(S)))
                T += r * P
                print(f"   repeats every {P} cycles with {b} more digits: {r} times, to cycle {T}", flush=True)
                past.append((T, S))
                seen = None
        pickle.dump((T, S, n, past, seen), open(name + ".tmp", "wb"))
        os.replace(name + ".tmp", name)
    print("   smallest lives:", ["%.6g at digit %d" % (float(l), p + 2) for l, p in small(S, 10 * lowest(S))[:6]])


def check(n):
    S, T = start(), 0
    d = B.base().D
    runs = [v for _, v in d[2:-1]]
    for _ in range(n):
        S, t = steady(S)
        S, c, guess = merge(S)
        assert not guess
        T += t + c
        runs = [v - t * 4 ** (j + 1) for j, v in enumerate(runs)]
        for q in range(t // 14):
            runs.append(int(4 ** (len(runs) + 1) * (NEW - t + 14 * (q + 1)) + Q(15250103, 3)))
        runs, c2 = engine(runs + [4 ** (len(runs) + 1) * 4608 + HOME], 45)
        runs.pop()
        assert c == c2 and total(S) == len(runs)
        for j, (s, v) in enumerate(zip(digits(S), runs)):
            assert s.x == v if s.x is not None else \
                equal_bits(s.r, v) >= s.p and abs(Q(v, 4 ** (j + 1)) - s.l) < TOL * max(1, s.l / 2 ** 20), j + 2
        print(f"cycle {T}: all {len(runs) + 3} digits agree (lives, and at least {least_p(S)} last bits)", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "check":
        check(int(sys.argv[2]))
    else:
        run(float(sys.argv[2]), sys.argv[3])
