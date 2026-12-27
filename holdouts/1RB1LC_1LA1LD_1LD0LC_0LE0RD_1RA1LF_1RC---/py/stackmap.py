#!/usr/bin/env python3
"""The epoch map of the table 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC--- on numbers, and its checks.

Three holdouts are this table started in different states: 1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC--- (state A),
1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD--- (state E) and 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA--- (state C, mirrored).

Words q = 10000, p = 10110, S = 1011, r = 1000.  F = 2, 3, 5, 8, 13, ... for k = 1, 2, 3, ... (Fibonacci numbers).
State [N; ..., z, y; x, k]:

    0 q 0 S p^3 S q^N r ... r q^z r q^y r q^x r E(k),   E(k) = S q^(F_k-2) r E(k-2),   E(1) = S r p,  E(0) = S p

with the head in state D at the left end (an r-type epoch start).  `step` below is the map from one r-type start to
the next.  It is an observation (exact on every tape tried), not a theorem.

    python3 stackmap.py rules SEED [SECONDS]   random tapes: map against direct simulation (N, stack and tail)
    python3 stackmap.py large K Z              x = 0 below a large entry: every y up to the halting range, next entry Z
    python3 stackmap.py real                   the three runs from blank tape against the map
    python3 stackmap.py tail N                 the tail of the three runs for N map steps, large entries cut to 9 and 15
    python3 stackmap.py far LEVELS             the three runs by the map alone, watching for a halt or a coincidence
"""
import ctypes, math, os, random, subprocess, sys, tempfile, time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
F = [1, 2]
def fib(k):
    while len(F) <= k: F.append(F[-1] + F[-2])
    return F[k]

NAMES = {"A": "1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---", "E": "1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---",
         "C": "1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---"}

# ---- tapes ------------------------------------------------------------------------------------------------------
def q(n): return "" if n == 0 else "q " if n == 1 else f"q^{n} "
def E(k): return "S p" if k == 0 else "S r p" if k == 1 else f"S {q(fib(k) - 2)}r {E(k - 2)}"
def tail(ys, x, k):
    """ys: the entries above x, the deepest (next to x) first."""
    return "".join(q(y) + "r " for y in reversed(ys)) + q(x) + "r " + E(k)
def tape(N, ys, x, k): return f"0 q 0 S p^3 S {q(N)}r " + tail(ys, x, k)
def flat(words):
    out = []
    for w in words.split():
        a, _, n = w.partition("^")
        out += [a] * int(n) if n and a in "rS" else [w]
    return out
def read(words):
    """The state [N, ys, x, k] of an r-type start, or None."""
    t = flat(words)
    if t[:6] != ["0", "q", "0", "S", "p^3", "S"]: return None
    cells, i, nums = t[6:], 0, []
    while i < len(cells) and cells[i] != "S":
        if cells[i][0] == "q":
            nums.append(int(cells[i][2:] or 1)); i += 1
        else: nums.append(0)
        if i >= len(cells) or cells[i] != "r": return None
        i += 1
    if len(nums) < 2: return None
    for k in range(1, 40):
        if flat(E(k)) == cells[i:]: return nums[0], nums[1:-1][::-1], nums[-1], k
    return None

_lib = None
def epoch(words, state="D", limit=2e10):
    global _lib
    if _lib is None:
        d = tempfile.mkdtemp()
        subprocess.run(["g++", "-O2", "-shared", "-fPIC", "-o", d + "/epoch.so", HERE + "/../c/epoch.cpp"], check=True)
        _lib = ctypes.CDLL(d + "/epoch.so")
        _lib.epoch.restype = ctypes.c_char_p
        _lib.epoch.argtypes = [ctypes.c_char_p, ctypes.c_char, ctypes.c_double]
    out = _lib.epoch(words.encode(), state.encode(), limit).decode()
    if "|" not in out: return out, None
    w, n = out.split("|")
    return w.strip(), int(n)

# ---- the map ----------------------------------------------------------------------------------------------------
class Halts(Exception): pass
class Coincidence(Exception): pass

def step(N, ys, x, k):
    """One step (1 epoch, or 2 with an S-type start between).  ys is changed in place (deepest entry first).
    Returns (rule, N, x, k)."""
    f, tot = fib(k), sum(ys)
    if x >= f - 1:                                    # pay F_k - 1, one level up
        rule, new = "pay", (N + tot + x, x - (f - 1), k + 1)
    elif x == f - 2:                                  # the tail closes up and takes in the entry above it
        y = ys.pop(0)
        rule, new = "pop", (N + tot + fib(k + 2) - 2, y + f, k)
    elif x > 0:                                       # too small: back one level, richer by F_(k-1) + 1
        rule, new = "refill", (3 * (N + tot) + x + f + 2, x + fib(k - 1) + 1, k - 1)
    else:                                             # x = 0: the entry above is touched
        y = ys[0]
        if y >= f - 2: raise Coincidence if y in (f - 2, f - 1, fib(k + 2) - 3, fib(k + 2) - 2) else \
            Halts if y >= 2 * (fib(k + 2) - 2) else LargeEntry
        ys[0] = y + 1
        rule, new = "touch", (3 * (N + tot - y) + y + f + 2, fib(k - 1), k - 1)
    ys.append(N + 3)
    return (rule,) + new
class LargeEntry(Exception): pass                      # F_k <= y < 2(F_(k+2) - 2): ends as [y + 1; 1, k], see `large`

# ---- checks -----------------------------------------------------------------------------------------------------
def rules(seed, seconds):
    rnd, t0, good = random.Random(seed), time.time(), Counter()
    while time.time() - t0 < seconds:
        k = rnd.randint(3, 8); f = fib(k)
        kind = rnd.choice(["pay", "pop", "refill", "touch"])
        x = {"pay": rnd.randint(f - 1, 3 * f), "pop": f - 2, "refill": rnd.randint(1, f - 3), "touch": 0}[kind]
        ys = [rnd.randint(1, rnd.choice([4, 30, 60])) for _ in range(rnd.randint(2, 5))]
        if kind == "touch": ys[0] = rnd.randint(1, f - 3)
        N = rnd.randint(4, 60)
        w = tape(N, ys, x, k); start = w
        rule, N2, x2, k2 = step(N, ys, x, k)
        for _ in range(1 if rule in ("pay", "pop") else 2): w, _n = epoch(w)
        assert rule == kind and flat(w) == flat(tape(N2, ys, x2, k2)), (start, rule, w, tape(N2, ys, x2, k2))
        good[rule, k] += 1
    print("random tapes, all as the map says:", sum(good.values()), dict(sorted(good.items())))

def orbit(w, n, z):
    """The next n epoch starts; above the entry z everything is cut to 9 and 15 again after each epoch."""
    out = []
    for _ in range(n):
        w, s = epoch(w)
        out.append(w)
        if s is None: break
        if cut(w, z):
            head = "0 q 0 S p^3 S q^9 r q^15 r " if flat(w)[3] == "S" else "0 q 0 p S q^9 S q^15 S "
            w = head + " ".join(cut(w, z))
    return out
def cut(w, z):     # the part of the tape below the marker entry q^z
    t = flat(w)
    return t[t.index(f"q^{z}"):] if f"q^{z}" in t else None

def large(k, z):
    """x = 0 and y >= F_k - 2: which y come back to [y + 1; 1, k], which halt."""
    lim, special = 2 * (fib(k + 2) - 2), {}
    back = halt = 0
    for y in range(fib(k) - 2, lim + 10):
        out = orbit(tape(9, [y, z, 15], 0, k), 7, z)
        h = out[-1].startswith("HALT")
        if y in (fib(k) - 2, fib(k) - 1, fib(k + 2) - 3, fib(k + 2) - 2):
            special[y] = "HALT" if h else "no halt in 7 epochs"
        elif y >= lim: assert h, y; halt += 1
        else:
            ref = [cut(w, z) for w in orbit(tape(9, [y + 1, z, 15], 1, k), 2, z)]
            assert not h and any(cut(w, z) in ref for w in out if cut(w, z)), y
            back += 1
    print(f"k={k} F_k={fib(k)} next entry {z}: y from {fib(k)} to {lim - 1}: {back} come back to [y+1; 1, k];"
          f" y from {lim}: {halt} of {halt} halt; coincidences {special}")

def blank(state, n):
    """The first n epoch starts from blank tape."""
    w, s = epoch("0", state); tot = s; out = [(tot, w)]
    while len(out) < n:
        w, s = epoch(w); tot += s; out.append((tot, w))
    return out
def first(state, n):
    """First r-type start of the form of the map with k >= 3, and all the starts after it."""
    runs = blank(state, n)
    for i, (t, w) in enumerate(runs):
        st = read(w)
        if st and st[3] >= 3 and len(st[1]) > 3: return t, st, runs[i:]
    raise SystemExit("no start found")
STARTS = {"A": 11, "E": 10, "C": 10}

def real():
    for state, name in NAMES.items():
        t, (N, ys, x, k), runs = first(state, STARTS[state])
        want = {tuple(flat(w)) for _, w in runs}; print(name, "from step", t, "N =", N, "stack", ys, "x, k =", x, k)
        n = 0
        while True:
            rule, N, x, k = step(N, ys, x, k)
            if tuple(flat(tape(N, ys, x, k))) not in want: break
            n += 1; print("   ", rule, "N =", N, "x, k =", x, k, "- same tape in the real run")
        assert n >= 3

def tails(n):
    for state, name in NAMES.items():
        t, (N, ys, x, k), _ = first(state, 9)
        ys = ys[:6]; c = Counter()
        for i in range(n):
            w = tape(9, ys + [15], x, k); ys2 = list(ys)
            rule, _, x, k = step(9, ys2, x, k); ys = ys2[:-1]
            for _ in range(1 if rule in ("pay", "pop") else 2): w, _s = epoch(w)
            got = read(w); assert got[1][:len(ys)] == ys and got[2:] == (x, k), (i, rule, w)
            c[rule] += 1
        print(name, n, "map steps of the tail as in the simulation:", dict(c), "now x, k =", x, k)

def far(levels):
    """Entries are computed exactly while they are pushed (the first epochs); after that only the tail is followed,
    with the climb x -> x + 2 (3 epochs) taken in one jump."""
    for state, name in NAMES.items():
        t0 = time.time()
        t, (N, ys, x, k), _ = first(state, 9)
        que, S, i, ep, lv, need = list(ys), sum(ys), 0, 0, 0, levels + 20
        big, top, near = 0, 0.0, None
        while lv < levels:
            f, rec = fib(k), len(que) < need
            if x >= f - 1:
                if rec: N, S, p = N + S + x, S + N + 3, N + 3; que.append(p)
                x -= f - 1; k += 1; ep += 1; continue
            y = que[i]
            if x == 0:
                if y >= f - 2:
                    assert not rec
                    ratio = float(y * 10**6 // f) / 1e6; big += 1; top = max(top, ratio)
                    d = min(abs(y - (f - 1)), abs(y - (fib(k + 2) - 2)))
                    gap = d.bit_length() - y.bit_length(); near = gap if near is None else min(near, gap)
                    if d == 0: print(name, "COINCIDENCE at level", lv, "k", k, "y", y); break
                    if y >= 2 * (fib(k + 2) - 2): print(name, "HALTS at level", lv, "k", k, "y", y); break
                    if y == f - 2: i += 1; que[i] += f - 1; x = 1
                    elif y == fib(k + 2) - 3: i += 1; que[i] += fib(k + 2) - 2; x = 1
                    else: que[i] = y + 1; x = 1
                    ep += 2; continue
                if rec: N, S, p = 3 * (N + S - y) + y + f + 2, S + 1 + N + 3, N + 3; que.append(p)
                que[i] = y + 1; x = fib(k - 1); k -= 1; ep += 2
            elif x == f - 2:
                if rec: N, S, p = N + S + fib(k + 2) - 2, S - y + N + 3, N + 3; que.append(p)
                x = y + f; que[i] = 0; i += 1; ep += 1; lv += 1
            elif rec:
                N, S, p = 3 * (N + S) + x + f + 2, S + N + 3, N + 3; que.append(p)
                x += fib(k - 1) + 1; k -= 1; ep += 2
            else:
                j = (f - 2 - x) // 2
                if j: x += 2 * j; ep += 3 * j
                else: x += fib(k - 1) + 1; k -= 1; ep += 2
        print(f"{name}: {lv} stack entries used up, k = {k}, about 2^{ep.bit_length()} epochs; x = 0 met a large entry "
              f"{big} times, largest y/F_k {top:.3f} (a halt needs 2F_(k+2)/F_k = 5.236); closest coincidence missed "
              f"by a factor 2^{near} of y; {time.time() - t0:.0f} s", flush=True)

if __name__ == "__main__":
    a = sys.argv[1:] or ["real"]
    if a[0] == "rules": rules(int(a[1]), float(a[2]) if len(a) > 2 else 20)
    elif a[0] == "large": large(int(a[1]), int(a[2]))
    elif a[0] == "real": real()
    elif a[0] == "tail": tails(int(a[1]))
    elif a[0] == "far": far(int(a[1]))
    else: sys.exit(__doc__)
