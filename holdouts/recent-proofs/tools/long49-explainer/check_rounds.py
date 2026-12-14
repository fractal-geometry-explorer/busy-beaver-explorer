"""Run Long49 from blank tape and price every ready configuration with a Python port of Long49.v's Fit.

    python3 check_rounds.py STEPS > results/rounds.txt     # 1.2e9 steps: about 3 minutes

A ready configuration (Long49.v, `ready r`): state C, every cell at or left of the head blank, then 1 0, then r.
For each one from step 894 (Coq's `ready start`) it prints: step, cells in r, least price, the parse.
fit.js is the same port in JavaScript (used by the page); check_fit.js compares the two on the rounds file.
"""
import sys
from fractions import Fraction as F
from functools import lru_cache
sys.setrecursionlimit(100000)
TM = "1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---"
t, u0, bp = "1010", "100101", "10"

def parse(tm):
    T = {}
    for si, s in enumerate(tm.split("_")):
        for r in range(2):
            c = s[3 * r:3 * r + 3]
            T[(si, r)] = None if c[2] == "-" else (int(c[0]), 1 if c[1] == "R" else -1, ord(c[2]) - 65)
    return T

def readies(tm, steps):
    T = parse(tm); N = 1 << 22; tape = bytearray(N); p = N // 2; q = 0; lo = hi = p
    tr = [[T[(s, a)] for a in (0, 1)] for s in range(6)]
    for n in range(steps):
        if q == 2 and tape[p + 1] == 1 and tape[p + 2] == 0 and 1 not in tape[lo:p + 1]:
            yield n, "".join("1" if c else "0" for c in tape[p + 3:hi + 1]).rstrip("0")
        x = tr[q][tape[p]]
        if x is None: return
        tape[p] = x[0]; p += x[1]; q = x[2]
        lo = min(lo, p); hi = max(hi, p)

def cap(j):
    s = u0
    for _ in range(j): s = bp + "01010" + "01010" + s
    return s
def cap_index(s):
    j = 0
    while len(cap(j)) <= len(s):
        if cap(j) == s: return j
        j += 1
    return -1
afterT = lambda u: u in ("T1", "T2")
pushT = lambda u: "T2" if afterT(u) else "T1"
bump = lambda bit: 0 if bit == "0" else 7
extra = lambda b: F(0) if b else F(5, 4)
is_last3 = lambda s: s == "1" or (s.startswith("11010") and cap_index(s[5:]) >= 0)
last_pre = lambda s, pre: s.startswith(pre) and cap_index(s[len(pre):]) >= 0

def price(r):
    """Least price of r = t t x over the Fit parses of x, with the parse; None if there is none."""
    if not r.startswith(t + t): return None
    x = r[8:]
    @lru_cache(None)
    def num(pos):
        res = set(); rest = x[pos:]
        if rest == "1": res.add((0, 3))
        if rest == "0101": res.add((0, 4))
        if rest == "1101": res.add((0, 5))
        j = cap_index(rest)
        if j >= 0: res.add((j + 1, 1))
        w = x[pos:pos + 5]
        if w == "01010": res |= {(i, 2 * m) for i, m in num(pos + 5)}
        if w == "11010": res |= {(i, 2 * m + 1) for i, m in num(pos + 5)}
        return frozenset(res)
    @lru_cache(None)
    def fit(s, u, h, pos):
        best = {}
        def put(b, a, p):
            if b not in best or a < best[b][0]: best[b] = (a, p)
        rest = x[pos:]
        if rest.startswith(t) and ((not s) or (h >= 1 and (not afterT(u) or h >= 3))):              # FT
            for b, (a, p) in fit(s, pushT(u), h + 1, pos + 4).items(): put(b, a / 2, "t " + p)
        if len(rest) >= 5 and rest[1:5] == "1010" and not (afterT(u) and rest[0] == "0"):         # FD
            for b, (a, p) in fit(s, "PD", h - 1, pos + 5).items(): put(b, 4 + bump(rest[0]) + 2 * a, "d" + rest[0] + " " + p)
        if len(rest) >= 8 and rest[1:8] == "1001010" and not (afterT(u) and rest[0] == "0") and ((not s) or h >= 1):  # FN
            for b, (a, p) in fit(True, "PN", h, pos + 8).items(): put(True, F(21, 2) + bump(rest[0]) + a + extra(b), "a" + rest[0] + " " + p)
        if rest == u0: put(False, F(3), "u0")                                                      # FU
        if is_last3(rest): put(False, F(3), "x3")                                                  # F3
        if rest == "0101" or (last_pre(rest, "0101001010") and not afterT(u)): put(False, F(3), "x4")   # F4
        if rest == "1101": put(False, F(3), "x5")                                                  # F5
        elif last_pre(rest, "1101001010"): put(False, F(6), "x5")
        if u == "PD" and h >= 0 and rest.startswith(bp) and (rest[2:] == "1101" or last_pre(rest[2:], "1101001010")): put(False, F(3), "10x5")  # FX
        if u == "PD" and h >= 1 and rest.startswith(bp + "01010") and is_last3(rest[7:]): put(False, F(3), "10d0x3")  # FY
        if h >= 2 and rest == "11": put(False, F(3), "o1")
        if u == "PD" and h >= 2 and rest == "01001": put(False, F(3), "o2")
        if h >= 2 and rest == "11001": put(False, F(3), "o3")
        if h >= 1 and rest.startswith("11001010") and cap_index(rest[8:]) >= 0: put(True, F(59, 4), "a1cap")  # FV
        if afterT(u):                                                                              # Foff
            for i, n in num(pos):
                k = (n - 6) // 2
                if n >= 6 and n % 2 == 0 and (i == 0 or u == "T2") and not (s and h == 2 and k != 0):
                    put(False, F(7 * (2 + 2 * k)), "num%d" % n)
        return best
    res = fit(False, "T2", 2, 0)
    return min(res.values()) if res else None

if __name__ == "__main__":
    for n, r in readies(TM, int(sys.argv[1])):
        if n < 894: continue
        g = price(r)
        print(n, len(r), "none" if g is None else "%s %.6f" % (g[0], float(g[0])), "" if g is None else "t t " + g[1], flush=True)
