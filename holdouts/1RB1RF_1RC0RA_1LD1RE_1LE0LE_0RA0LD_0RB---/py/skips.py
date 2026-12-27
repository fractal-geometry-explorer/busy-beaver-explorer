#!/usr/bin/env python3
"""Skipped cells, zero lists and the bound n > 2*3^j (27 December 2026).  See the README section of that date.

A tail is written as in the README: digits (sea width, then a, b, c = values 0, 1, 2, or z = the half-done digit 00 00),
| = one skipped cell, "k." = a sea of k pairs with no digit behind it.

  skips.py table                    one carry through a skipped cell, for every kind of digit behind it
  skips.py zero SEED SECONDS        random tapes whose digits are all 0 (top digit 2): how many halt within 8 resets
  skips.py law START RESETS         the real run (many ticks at once): smallest n / 3^j for each kind of digit in place j
  skips.py step SEED SECONDS        random tapes that satisfy the bound: do they still satisfy it one round later?
Everything here is a bounded computation, not a proof.
"""
import collections, itertools, math, os, random, re, subprocess, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import passes

W = ((1, 1), (1, 0), (1, 1), (1, 0), (0, 0), (0, 0))
D = ((1, 1), (1, 1), (-1, 1), (-1, -1), (1, -1), (1, 0))
S = ((1, 5), (2, 0), (3, 4), (4, 4), (0, 3), (1, -1))
CELLS = {"a": "0001", "b": "0011", "c": "0010", "z": "0000"}
NAME = {v[2:]: k for k, v in CELLS.items()}


def read(t):
    """cells behind the main sea -> list of items as text"""
    t = t.rstrip("0"); e = len(t); t += "0" * 4
    i = k = 0; out = []
    while i < e:
        if t[i] == "1":
            if k:
                out.append("%d." % k); k = 0
            out.append("|"); i += 1
        elif t[i + 1] == "1":
            k += 1; i += 2
        else:
            out.append("%d%s" % (k, NAME[t[i + 2:i + 4]])); k = 0; i += 4
    return " ".join(out + (["%d." % k] if k else []))


def cells(s):
    """inverse of read"""
    return "".join("1" if x == "|" else "01" * int(x[:-1]) + CELLS.get(x[-1], "") for x in s.split())


def resets(tapes, count, steps=10 ** 11):
    """tapes: (n, items); the first resets of each as (n, items) or "HALT" """
    inp = "".join("0 %s%s\n" % ("10" * n, cells(s)) for n, s in tapes)
    out = subprocess.run([passes.binary("fastcfg"), "resets", str(count), str(steps)], input=inp, capture_output=True, text=True).stdout
    res = [[] for _ in tapes]
    for line in out.split("\n"):
        f = line.split()
        if line.startswith("RESET"):
            m = re.match(r"(?:10)*", f[5]); res[int(f[2])].append((m.end() // 2, read(f[5][m.end():])))
        elif line.startswith("HALT"):
            res[int(f[2])].append("HALT")
    return res


def tick(s):
    """one tick behind an endless sea"""
    L = [1, 0] * 60 + [1]; R = [int(c) for c in reversed("1" + cells(s))]; cur = 0; q = 4
    for t in range(10 ** 5):
        if t and q == 4 and cur == 0 and R and R[-1] == 1 and re.fullmatch("(10)*1", "".join(map(str, L))):
            return read("".join(map(str, reversed(R)))[1:])
        w, d, n = W[q][cur], D[q][cur], S[q][cur]
        if n < 0:
            return "HALT"
        q = n
        if d > 0:
            L.append(w); cur = R.pop() if R else 0
        else:
            R.append(w); cur = L.pop()
    return "no turn"


def cmd_table():
    for first, then in itertools.product(["%d%s" % (k, v) for v in "abcz" for k in (0, 1, 2)], ["0a", "1a", "0b", "1b", "0c", "|"]):
        s = "5c 5c | %s %s 5b" % (first, then)
        print("%-20s -> %s" % (s, tick(s)))


def zero_tape(rng, hi):
    n = int(math.exp(rng.uniform(math.log(4), math.log(hi))))
    return n, " ".join("%da" % rng.choice([0, 0, 1, 1, 1, 2, 3, 4, 8]) for _ in range(rng.randint(1, 10))) + rng.choice([" 0c", " 1c"])


def cmd_zero(seed, seconds):
    rng = random.Random(seed); t0 = time.time(); tapes = 0; halted = []
    while time.time() - t0 < seconds:
        pop = [zero_tape(rng, 1500) for _ in range(1000)]; tapes += len(pop)
        halted += [p for p, r in zip(pop, resets(pop, 8)) if "HALT" in r]
    print("%d tapes with all digits 0 (sea 4 to 1,500 pairs, 1 to 10 digits, widths 0 to 8), 8 resets each: %d halt %s" % (tapes, len(halted), halted[:3]))


def digits(s):
    return [x for x in s.split() if x[-1] in CELLS]


def cmd_law(start, count):
    p = subprocess.Popen([passes.binary("fastcfg"), "runv", start, "9000000000000000000", "bulk"], stdout=subprocess.PIPE, text=True)
    best = {}; seen = n = 0
    for line in p.stdout:
        v = list(map(int, line.split()[1:]))
        if len(v) < 4 or v[0] != 1 or v[1] < 2 or v[2] != 0:
            continue
        n = v[1]; s = read("".join(str(x) if x < 2 else "01" * (x - 1) for x in v[3:])); d = digits(s); seen += 1
        for j, x in enumerate(d):
            key = (int(math.log(n, 3)), "top" if j == len(d) - 1 else "0b" if x == "0b" else x[-1])
            if n / 3 ** j < best.get(key, (9e9,))[0]:
                best[key] = (n / 3 ** j, n, j, s)
        if seen == count:
            break
    p.kill()
    print("start %s: %d resets, main sea up to %d pairs; smallest n / 3^j, by scale floor(log3 n):" % (start, seen, n))
    for sc in sorted({k[0] for k in best}):
        if sc >= 6:
            print("  %2d  " % sc + "  ".join("%s %.2f" % (k, best[sc, k][0]) for k in ("top", "a", "b", "0b", "c", "z") if (sc, k) in best))
    for k, b in sorted(best.items()):
        if k[0] >= 6 and k[1] in ("b", "0b") and b[0] < 2:
            print("  below 2: n = %d, place %d, tail %s" % b[1:])


def broken(n, s):
    d = digits(s)
    return any(x[-1] == "b" and n < 2 * 3 ** j for j, x in enumerate(d[:-1])) or n < 0.33 * 3 ** (len(d) - 1)


def redraw(rng, n, s):
    """new values and widths for the places j with 3^j < n/9 that have no skipped cell above them; new widths elsewhere (0 stays 0)"""
    T = s.split(); out = []; j = 0
    for i, x in enumerate(T):
        if x == "|" or x[-1] in "z.":
            out.append(x); j += x[-1] == "z"; continue
        k, v = int(x[:-1]), x[-1]
        if n / 3 ** j > 9 and "|" not in T[i:]:
            v = rng.choice("abc"); k = rng.choice([0, 0, 1, 1, 2, 3, 5])
        elif k:
            k = rng.choice([1, 1, 2, 3, 4, 7])
        out.append("%d%s" % (k, v)); j += 1
    return " ".join(out)


def cmd_step(seed, seconds):
    rng = random.Random(seed); real = []
    for start in "AB":
        real += [(n, read(t)) for _, n, t in passes.reset_tapes(start, 3 * 10 ** 11) if 700 < n < 3000]
    tapes = halts = bad = 0; ex = []; t0 = time.time()
    while time.time() - t0 < seconds:
        pop = []
        while len(pop) < 300:
            n, s = rng.choice(real); s = redraw(rng, n, s); n = int(n * rng.uniform(.9, 1.1))
            if not broken(n, s):
                pop.append((n, s))
        for (n, s), r in zip(pop, resets(pop, 1)):
            tapes += 1
            if not r or r[0] == "HALT":
                halts += bool(r); continue
            if broken(*r[0]):
                bad += 1; ex.append("%d: %s -> %d: %s" % (n, s, *r[0]))
    print("%d redrawn tapes inside the bound: %d halt within the round, %d (%.2f%%) are outside it at the next reset" % (tapes, halts, bad, 100 * bad / tapes))
    print("\n".join("  " + e for e in ex[:4]))


if __name__ == "__main__":
    a = sys.argv[1:]
    if not a or a[0] not in ("table", "zero", "law", "step"):
        sys.exit(__doc__)
    globals()["cmd_" + a[0]](*[int(x) if x.isdigit() else x for x in a[1:]])
