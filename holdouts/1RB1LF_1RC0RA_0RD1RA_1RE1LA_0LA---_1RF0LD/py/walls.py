#!/usr/bin/env python3
"""The walls model of the table 1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD, and its checks.

The same table, started in other states, is 1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC (state B) and
1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC (state D).

At a visit (head in F on a new leftmost cell) the tape is  F> 0 1 (10)^a0 s1 (10)^a1 ... sn (10)^an 0^inf.  The walls
are the digits of a binary counter, lowest on the left: s = 0 is the digit 1, s = 1 the digit 0.  A visit adds one;
the gap behind the digit that goes from 0 to 1 loses one copy.  `rule` has what happens when gaps are used up.  Visits
with short gaps close to a used-up one are simulated directly, long gaps shortened and put back linearly.
Observed rules, exact on every test; not a theorem.

    python3 walls.py random SEED [COUNT]     random words: model against direct simulation
    python3 walls.py run [STEPS]             the three runs from blank tape against the model, visit by visit
    python3 walls.py far DIGITS SECONDS [STATE]   10^DIGITS visits of the run from STATE (A), jumping over plain counting
"""
import ctypes, os, random, subprocess, sys, tempfile, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = {"A": "1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD", "B": "1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC",
         "D": "1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC"}
SHORT = 14                                             # gaps longer than this are shortened in direct simulations
_lib = None
def lib():
    global _lib
    if _lib is None:
        d = tempfile.mkdtemp()
        subprocess.run(["g++", "-O2", "-shared", "-fPIC", "-o", d + "/visit.so", HERE + "/../c/visit.cpp"], check=True)
        _lib = ctypes.CDLL(d + "/visit.so")
        _lib.blank.restype = ctypes.c_char_p
        _lib.blank.argtypes = [ctypes.c_char, ctypes.c_longlong, ctypes.c_longlong]
    return _lib

def simulate(a, s):
    """One visit by direct simulation: (a, s, steps), or None for a halt.  s[0] is unused."""
    n = len(s) - 1
    A, S, t = (ctypes.c_longlong * (n + 60))(*a), (ctypes.c_int * (n + 60))(*s), ctypes.c_longlong()
    r = lib().visit(n, A, S, ctypes.byref(t))
    if r == -1: return None
    assert r >= 0, (r, a, s)
    return list(A[:r + 1]), [0] + list(S[1:r + 1]), t.value

def shortened(a, s):
    base = [min(x, SHORT) for x in a]
    r0 = simulate(base, s)
    if r0 is None: return None
    A, t = list(r0[0]), r0[2]
    for i, x in enumerate(a):
        if x > SHORT:
            b = list(base); b[i] += 3
            r = simulate(b, s)
            assert r[1] == r0[1]
            for j, (u, v) in enumerate(zip(r[0], r0[0])):
                assert (u - v) % 3 == 0; A[j] += (u - v) // 3 * (x - SHORT)
            assert (r[2] - r0[2]) % 3 == 0; t += (r[2] - r0[2]) // 3 * (x - SHORT)
    return A, r0[1], t

def plain(a, s):
    """True if every used-up gap the head meets is one of the two standard cases with gaps >= 2 around it."""
    n, k = len(s) - 1, 1
    while k <= n:
        if s[k] == 1: return a[k] > 0
        if a[k] == 0:
            if k == n or a[k - 1] < 2 or a[k + 1] < 2: return False
            if s[k + 1] == 1: return True
            k += 2
        else: k += 1
    return True

def rule(a, s, count):
    """One plain visit, in place; returns its number of steps."""
    n, k, S, steps, pairs, turned = len(s) - 1, 1, 0, 16, [], False
    while k <= n:
        S += a[k - 1]
        if s[k] == 1:                                  # the digit 0 where the carry stops
            s[k] = 0; a[k] -= 1; turned = True
            break
        if a[k] == 0 and s[k + 1] == 1:                # walls 0 and 1 touch: both vanish
            a[k - 1:k + 2] = [a[k - 1] + a[k + 1]]; del s[k:k + 2]
            count["vanish"] += 1; turned = True
            break
        if a[k] == 0: pairs.append(k); k += 2          # walls 0 and 0 touch: settled on the way back
        else: s[k] = 1; k += 1
    back = False
    if not turned:                                     # the carry runs off the end: a new digit
        S += a[-1]; a.append(1); s.append(1); steps += 7; back = True; count["overflow"] += 1
    for j in reversed(pairs):
        if back:
            a[j - 1:j + 2] = [a[j - 1] + a[j + 1]]; del s[j:j + 2]; steps += 3; count["pair removed"] += 1
        else:
            a[j - 1] -= 1; s[j] = 1; a[j] = 2; steps += 19; count["pair opened"] += 1
        back = not back
    if back: a[0:1] = [0, a[0] + 1]; s[1:1] = [0]      # a new lowest digit
    else: a[0] += 2
    while len(s) > 1 and s[-1] == 0 and a[-1] == 0: a.pop(); s.pop()
    return 6 * S + steps

def visit(a, s, count):
    """One visit in place: its steps, or None for a halt."""
    if plain(a, s): return rule(a, s, count)
    count["simulated"] += 1
    r = shortened(a, s)
    if r is None: return None
    a[:], s[:] = r[0], r[1]
    return r[2]

# ---- plain counting in one jump ----------------------------------------------------------------------------------
def value(s): return sum((1 - s[i]) << (i - 1) for i in range(1, len(s)))
def after(N, mod, res): return N + 1 + (res - N - 1) % mod          # least x > N with x = res mod mod
def until_event(a, s):
    """Number of the visit (1 = the next) at which a gap is used up or a used-up gap is met."""
    n, N = len(s) - 1, value(s)
    best = (1 << n) - N
    for j in range(1, n + 1):
        m = 1 << j
        if a[j] == 0: x = after(N, m, 0 if s[j] == 0 else m >> 1)
        else: x = after(N, m, m >> 1) + (a[j] - 1) * m
        best = min(best, x - N)
    return best
def count_on(a, s, m):
    """m visits of plain counting, in place; returns their steps."""
    n, N = len(s) - 1, value(s)
    steps = 16 * m + 6 * (m * a[0] + m * (m - 1))
    for i in range(1, n + 1):
        mod = 1 << i; half = mod >> 1
        passes = (N + m) // mod - N // mod
        turns = (N + m - half) // mod - (N - half) // mod
        steps += 6 * (passes * a[i] - passes * (passes - 1 if s[i] == 0 else passes + 1) // 2)
        a[i] -= turns
    for i in range(1, n + 1): s[i] = 1 - ((N + m >> (i - 1)) & 1)
    a[0] += 2 * m
    return steps

def follow(t, a, s, v, last, seconds=1e9):
    """The model from visit v to visit `last`.  Returns (outcome, v, t, a, s, counts, fronts): fronts lists
    (gap in front, visit, place, walls) whenever two walls 0 come to touch; a halt needs the gap 1 there."""
    count, fronts, t0 = Counter(), [], time.time()
    while v < last and time.time() - t0 < seconds:
        m = min(until_event(a, s), last - v + 1)
        if m > 1: t += count_on(a, s, m - 1); v += m - 1
        if v >= last: break
        c = visit(a, s, count)
        if c is None: return "HALT", v, t, a, s, count, fronts
        t += c; v += 1
        fronts += [(a[i - 1], v, i, len(s) - 1) for i in range(2, len(s) - 1) if a[i] == s[i] == s[i + 1] == 0]
    return "no halt", v, t, a, s, count, fronts

# ---- checks -------------------------------------------------------------------------------------------------------
def parse(line):
    x = [int(u) for u in line.split()]
    return x[0], x[1::2], [0] + x[2::2]
def words(state, steps, most=10**9): return lib().blank(state.encode(), int(steps), most).decode().splitlines()
def big(x): u = str(x); return u if len(u) < 8 else f"{u[0]}.{u[1:4]}e{len(u) - 1}"

def check_random(seed, number):
    rnd, seen = random.Random(seed), Counter()
    while sum(seen.values()) < number:
        n = rnd.randint(1, 9)
        a = [rnd.randint(0, 6)] + [rnd.choice([0, 0, 1, 2, 2, 3, 5, 9, 20]) for _ in range(n - 1)] + [rnd.randint(1, 5)]
        s = [0] + [rnd.choice([0, 0, 1]) for _ in range(n)]
        if any(s[i] == 1 and a[i] == 0 and s[i + 1] == 0 for i in range(1, n)): continue   # reads as another word
        want, A, S, c = simulate(a, s), list(a), list(s), Counter()
        t = visit(A, S, c)
        assert (None if t is None else (A, S, t)) == want, (a, s, A, S, t, want)
        seen["halt" if t is None else "simulated" if c["simulated"] else "rule"] += 1
    print("random words, model = machine:", dict(seen))

def check_run(steps):
    for state, name in NAMES.items():
        w = words(state, steps)
        assert not w[-1].startswith("HALT")
        t, a, s = parse(w[12]); c = Counter()
        for i, line in enumerate(w[13:]):
            t += visit(a, s, c)
            assert (t, a, s) == parse(line), (i, line)
        T, A, S = parse(w[12])
        assert follow(T, A, S, 12, len(w) - 1)[2:5] == (t, a, s)
        print(f"{name}: {len(w) - 13} visits up to step {t}, word and step count equal; jumps agree;", dict(c))

def far(digits, seconds, state="A"):
    t, a, s = parse(words(state, 10**6, 13)[12])
    out, v, t, a, s, c, fr = follow(t, a, s, 12, 10**digits, seconds)
    late = sorted((g, big(u), i, n) for g, u, i, n in fr if u > 10**10)[:3]
    print(f"{NAMES[state]}: {out}, {big(v)} visits, {big(t)} steps, {len(s) - 1} walls, {dict(c)}; two walls 0 touched "
          f"{len(fr)} times; smallest gap in front {min(fr)[0]}, after 10^10 visits (gap, visit, place, walls) "
          f"{[(big(x[0]),) + x[1:] for x in late]}, sum of 1/gap there {sum(1 / x[0] for x in fr if x[1] > 10**10):.1e}")

if __name__ == "__main__":
    x = sys.argv[1:]
    if x and x[0] == "random": check_random(int(x[1]), int(x[2]) if len(x) > 2 else 30000)
    elif x and x[0] == "run": check_run(int(float(x[1])) if len(x) > 1 else 3 * 10**8)
    elif x and x[0] == "far": far(int(x[1]), float(x[2]), *x[3:4])
    else: sys.exit(__doc__)
