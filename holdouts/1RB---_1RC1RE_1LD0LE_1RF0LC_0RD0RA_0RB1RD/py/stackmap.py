"""The stack map `phi` of lean/Stack.lean, in Python (the same cases and bounds), and tools around it.

Table: 1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC--- (lean/Table.lean), the table of this holdout with the states renamed.
A stack is a list of levels (n, m), nearest first: the tape `... [1^n2 (01)^m2 0] 1^n1 (01)^m1 C> 0^inf`.

  python3 py/stackmap.py check [N]        phi against the plain machine on N random stacks (default 20000)
  python3 py/stackmap.py orbit NAME SEC   the orbit of phi for SEC seconds from the stack the machine NAME reaches
                                          (NAME: 78977, 47099, 116343, 145615); stops at the first stack not covered
  python3 py/stackmap.py starts           the first stack of each of the four runs (for lean/Twins.lean)
"""
import random
import sys
import time
from collections import Counter

sys.set_int_max_str_digits(0)

M = "1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---"
T = {}
for _i, _g in enumerate(M.split('_')):
    for _r in (0, 1):
        _t = _g[3 * _r:3 * _r + 3]
        T[('ABCDEF'[_i], _r)] = None if _t[2] == '-' else (int(_t[0]), 1 if _t[1] == 'R' else -1, _t[2])

# The four holdouts with this table: the state of this table their run from blank tape starts in, and whether
# their tape is the mirror image (which does not change the run as a sequence of stacks).
RUNS = {
    "78977": ("1RB---_1RC1RE_1LD0LE_1RF0LC_0RD0RA_0RB1RD", "F"),
    "47099": ("1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---", "A"),
    "116343": ("1RB1RE_1LC0LE_1RD0LB_0RA1RC_0RC0RF_1RA---", "C"),
    "145615": ("1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---", "D"),
}


# ---------------------------------------------------------------- phi, case for case as in lean/Stack.lean
def glue(k, u, s):
    if not s:
        return [(k, u)]
    n, m = s[0]
    if m == 0:
        return [(k + n, u)] + s[1:]
    return [(k + 1, u), (n, m - 1)] + s[1:]


def bump(n, c, s):
    if n == 1:
        if not s:
            return [(0, c + 1)]
        return [(s[0][0], s[0][1] + c + 1)] + s[1:]
    return [(n, c)] + s


def descend(m, s, rs):
    while True:
        if m == 0:
            return None
        b = m - 1
        if not s:
            return ('zero', 0, []), [b] + rs
        (n, c), s = s[0], s[1:]
        if n == 2:
            if c == 0:
                return None
            m, rs = c, [b] + rs
            continue
        if n == 0:
            return ('zero', c, s), [b] + rs
        if n >= 3:
            return ('trip', n - 3, c, s), [b] + rs
        return None


def bot(bt, rs):
    if not rs:
        return None
    r, rs = rs[0], rs[1:]
    if bt[0] == 'trip':
        _, n, c, s = bt
        return (bump(n, c + 7, s), r - 3, rs) if r >= 4 else None
    _, c, s = bt
    return (glue(2 * c + 4, 6, s), r - 5, rs) if r >= 5 else None


def retall(done, i, rs):
    while True:
        if not rs:
            return [(2 * i + 6, 3)] + done
        if rs[0] < 5:
            return None
        if len(rs) == 1:
            return [(2 * (rs[0] - 5) + 6, 3), (2 * i + 2, 6)] + done
        done, i, rs = [(2 * i + 2, 6)] + done, rs[0] - 5, rs[1:]


def carry(a, s):
    d = descend(a + 6, s, [])
    if d is None:
        return None
    b = bot(*d)
    if b is None:
        return None
    return retall(*b)


def phi(s):
    if not s:
        return None
    (n, m), rest = s[0], list(s[1:])
    if n >= 3 and m >= 1:
        k = (n - 3) // 3
        return bump((n - 3) % 3, m + 5 + 5 * k, rest)
    if n == 0 and m >= 4:
        return glue(2 * m + 6, 3, rest)
    if n == 2 and m >= 7:
        return carry(m - 7, rest)
    return None


def why(s):
    """A short reason why phi(s) is None."""
    (n, m), rest = s[0], s[1:]
    if n == 1:
        return "level 1 has one 1"
    if n in (0, 2) and m < (4 if n == 0 else 7):
        return "level 1 too short"
    if n >= 3:
        return "trip with no units"
    d = descend(m - 1, rest, [])
    if d is None:
        return "descent meets a level (2, 0) or one 1"
    return "a level of two ones with too few units (bottom %s)" % d[0][0]


# ---------------------------------------------------------------- the plain machine
def build(s):
    out = ''
    for k, (n, m) in enumerate(reversed(s)):
        out += '1' * n + '01' * m + ('0' if k < len(s) - 1 else '')
    return out


def parse_stack(tape, h):
    i, out = h - 1, []
    while True:
        m = 0
        while i >= 1 and tape[i] == 1 and tape[i - 1] == 0:
            m += 1
            i -= 2
        n = 0
        while i >= 0 and tape[i] == 1:
            n += 1
            i -= 1
        out.append((n, m))
        if not any(tape[:i + 1]):
            return out
        i -= 1


def same(a, b):
    """Equal as tapes: trailing empty levels do not count, nor does a level-1 count of one 1."""
    return build(a).lstrip('0') == build(b).lstrip('0')


def plain_next(s, maxsteps=10 ** 7):
    """Run from SC(s) to the next moment the head is in C at the right end (at least one step)."""
    w = build(s)
    pad = 400
    tape = [0] * pad + [int(c) for c in w] + [0] * (pad * 40)
    h, q, st = pad + len(w), 'C', 0
    while st < maxsteps:
        if q == 'C' and st > 0 and not any(tape[h:]):
            return st, parse_stack(tape, h)
        t = T[(q, tape[h])]
        if t is None:
            return st, 'HALT'
        tape[h] = t[0]
        h += t[1]
        q = t[2]
        st += 1
    return st, 'MAX'


def check(N=20000, seed=1):
    rnd = random.Random(seed)
    counts = Counter()
    bad = 0
    for _ in range(N):
        s = [(rnd.choice([0, 2, 2, 3, 4, 5, 7]), rnd.randint(0, 30))]
        for _k in range(rnd.randint(0, 5)):
            s.append((rnd.choice([0, 2, 2, 2, 3, 4, 5, 8]), rnd.randint(0, 12)))
        new = phi(s)
        if new is None:
            counts['not covered'] += 1
            continue
        # the machine passes through SC states in between only at the ends of whole moves: compare after
        # running the plain machine until it reaches the same tape (a move is one or more C-at-the-end moments)
        st, cur = 0, s
        for _k in range(200):
            dst, cur = plain_next(cur)
            st += dst
            if not isinstance(cur, list) or same(cur, new):
                break
        if not isinstance(cur, list) or not same(cur, new):
            bad += 1
            if bad <= 5:
                print("MISMATCH", s, "phi:", new, "machine:", cur)
        counts['covered, equal' if isinstance(cur, list) and same(cur, new) else 'bad'] += 1
    print(f"{N} random stacks: {dict(counts)}; mismatches {bad}")
    return bad


def start_of(state, limit=10 ** 6):
    """The first moment the run from blank tape in `state` is in C at the right end (with a 1 left of the head)."""
    tape = [0] * 4000
    h, q, st = 2000, state, 0
    while st < limit:
        if q == 'C' and st > 0 and tape[h - 1] == 1 and not any(tape[h:]):
            return st, parse_stack(tape, h)
        t = T[(q, tape[h])]
        tape[h] = t[0]
        h += t[1]
        q = t[2]
        st += 1


def first_covered(state):
    """The first stack of the run from which phi applies at once; its step number."""
    st, s = start_of(state)
    while phi(s) is None:
        d, s = plain_next(s)
        st += d
    return st, s


def short(x):
    return str(x) if x < 10 ** 9 else f"~10^{len(str(x)) - 1}"


def orbit(s, sec, every=0):
    t0 = time.time()
    kinds = Counter()
    n = 0
    maxdepth = len(s)
    while time.time() - t0 < sec:
        new = phi(s)
        if new is None:
            return n, s, kinds, why(s), maxdepth
        k = s[0][0]
        kinds['trip' if k >= 3 else 'zero' if k == 0 else 'carry'] += 1
        s = new
        maxdepth = max(maxdepth, len(s))
        n += 1
        if every and n % every == 0:
            print(n, [tuple(map(short, lv)) for lv in s], flush=True)
    return n, s, kinds, None, maxdepth


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "check"
    if cmd == "check":
        sys.exit(1 if check(int(sys.argv[2]) if len(sys.argv) > 2 else 20000) else 0)
    elif cmd == "starts":
        for name, (mach, q) in RUNS.items():
            print(name, mach, "state", q, "first covered stack at step %d: %s" % first_covered(q))
    elif cmd == "orbit":
        name, sec = sys.argv[2], float(sys.argv[3])
        st, s = first_covered(RUNS[name][1])
        n, s, kinds, unc, md = orbit(s, sec)
        print(f"{RUNS[name][0]}: from step {st}, {n} steps of phi ({dict(kinds)}), deepest stack {md} levels;",
              "stopped by time" if unc is None else f"NOT COVERED: {unc}",
              "; level 1 then has %d bits" % max(s[0]).bit_length())
