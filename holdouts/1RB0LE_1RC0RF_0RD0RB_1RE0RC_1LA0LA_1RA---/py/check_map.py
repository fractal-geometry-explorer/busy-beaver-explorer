#!/usr/bin/env python3
"""Checks of the cycle map of 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA--- (c/cyclemap.c, c/freegaps.c, c/cyc17.c).

    python3 check_map.py            about a minute on four cores
    python3 check_map.py far 70     also the accelerated run (70 seconds): is the word before the first large gap known?

1. blank tape: P(n+1) and K(n+1) from P(n) and a much smaller gap with the same remainder mod 4, for the cycles of cyc17;
2. for words P from freegaps, P' is the same for three gaps K with one remainder mod 4, and K' = 2K + c;
3. for P = A 0^g 111 with g large, A' and the end of P' are the same for five g with one remainder mod 8, and the new
   gap grows by 12 when g grows by 8.
"""
import concurrent.futures
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TMP = tempfile.mkdtemp()


def build(name):
    out = os.path.join(TMP, name)
    subprocess.run(["gcc", "-O2", "-w", "-o", out, os.path.join(HERE, "..", "c", name + ".c")], check=True)
    return out


def cycles(pairs):
    """{(P, K): (P', K')}; K' is None if the run halted or found no cycle start."""
    parts = [pairs[i::4] for i in range(4)]

    def go(part):
        text = "".join(f"{p} {k}\n" for p, k in part)
        return subprocess.run([MAP], input=text, capture_output=True, text=True).stdout.split("\n")

    res = {}
    with concurrent.futures.ThreadPoolExecutor(4) as ex:
        for part, lines in zip(parts, ex.map(go, parts)):
            for pair, line in zip(part, lines):
                f = line.split()
                res[pair] = (f[3], int(f[0])) if f[0].isdigit() else (f[0], None)
    return res


def word(rle):
    return "".join(t.split("^")[0] * int((t + "^1").split("^")[1]) for t in rle.split())


def blank():
    out = subprocess.run([build("cyc17"), "200000000", "22"], capture_output=True, text=True).stdout
    run = [(word(m[2]) + "111", int(m[1])) for m in re.finditer(r"^C .* K (\d+) .* P (.*)$", out, re.M)]
    ask = [(p, 4 * (len(p) // 2 + 40) + k % 4) for p, k in run]
    res, bad = cycles(ask), 0
    for i in range(5, len(run) - 1):
        p, k = res[ask[i]]
        bad += p != run[i + 1][0] or k is None or k - 2 * ask[i][1] != run[i + 1][1] - 2 * run[i][1]
    print(f"blank tape, cycles 6 to {len(run) - 1}: {len(run) - 6} steps of the map compared, {bad} wrong")


def words():
    env = dict(os.environ, EVERY="150")
    out = []
    for keep in ("1", "2", "3"):
        r = subprocess.run([FREE, keep, "8", "33", keep], capture_output=True, text=True, env=env).stdout
        out += re.findall(r"^P (.*)$", r, re.M)
    return sorted(set(out))


def level_one(ps):
    ks = {(p, r): [4 * (len(p) // 2 + 40 + e) + r for e in (0, 1, len(p))] for p in ps for r in (1, 3)}
    res = cycles([(p, k) for (p, _), v in ks.items() for k in v])
    slope = {}
    for (p, _), v in ks.items():
        a, b, c = (res[p, k] for k in v)
        same = a[0] == b[0] == c[0] and None not in (a[1], b[1], c[1])
        q = (b[1] - a[1]) // (v[1] - v[0]) if same else None
        if same and c[1] - a[1] != q * (v[2] - v[0]):
            q = None
        slope[q] = slope.get(q, 0) + 1
    dead = sum(v[1] is None for v in res.values())
    print(f"P' depends only on P and K mod 4, and K' = 2K + c in {slope.get(2, 0)} of {len(ks)} cases, 4K + c in"
          f" {slope.get(4, 0)} (two cycles; the start between them has no 111 before the gap); runs without a next cycle {dead}")


def level_two(ps):
    heads = sorted({m[1] for p in ps for m in [re.fullmatch(r"(.*?1)0{33,}.*", p)] if m})
    ask = {(a, r, g): [(a + "0" * (64 + g + 8 * j) + "111", 4 * (2 * len(a) + 600) + r) for j in range(5)]
           for a in heads for r in (1, 3) for g in (1, 3, 5, 7)}
    res, good, ends = cycles([x for v in ask.values() for x in v]), 0, {}
    for v in ask.values():
        ms = [re.fullmatch(r"(.*1)(0{33,})(1.*?)", res[x][0]) for x in v]
        if all(ms):
            gaps = [len(m[2]) for m in ms]
            good += len({(m[1], m[3]) for m in ms}) == 1 and all(b - a == 12 for a, b in zip(gaps, gaps[1:]))
            ends[ms[0][3]] = ends.get(ms[0][3], 0) + 1
    print(f"P = A 0^g 111, {len(heads)} words A: only g mod 8 matters and g' = 3g/2 + c in {good} of {len(ask)} cases;"
          f" P' ends in one large gap and 111 in {ends.get('111', 0)}")


def far(seconds):
    """The word before the first gap of 33 or more zeros at each cycle of the accelerated run."""
    import time
    sys.set_int_max_str_digits(0)
    sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py", "bbtools"))
    import rleaccel_rec
    known = set()
    for seed in "12":
        r = subprocess.run([FREE, seed, "20", "33", str(1 + int(seed))], capture_output=True, text=True,
                           env=dict(os.environ, W="1"))
        known |= set(r.stderr.split())
    s = rleaccel_rec.RecSim("1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---", 4, back=True)
    t0, prev, last, n, new = time.time(), False, 10 ** 4, 0, []
    while time.time() - t0 < seconds and s.halted is None:
        s.run(s.nmacro + 1)
        left, right = s.stacks()
        edge = s.d == 1 and len(right) == 1
        if edge and not prev and s.steps > 2 * last:
            runs = left[1:]
            size, at = max((k, i) for i, (b, k) in enumerate(runs) if b == 0) if any(b == 0 for b, _ in runs) else (0, 0)
            if at >= len(runs) - 4 and 16 * size > sum(k for _, k in runs):   # the last gap is the largest: cycle start
                tape = "".join(format(b, "04b") * min(k, 3000) for b, k in runs[:400]).lstrip("0")
                m = re.match(r"(.*?1)0{33,}", tape)
                n += 1
                last = s.steps
                if m and m[1] not in known:
                    new.append(n)
        prev = edge
    print(f"accelerated run: {n} cycles, 10^{len(str(s.steps)) - 1} steps, halted {s.halted is not None}; "
          f"{len(known)} known words; cycles with another word: {new}")


MAP, FREE = build("cyclemap"), build("freegaps")
if __name__ == "__main__":
    blank()
    ps = words()
    level_one(ps[:1200])
    level_two(ps)
    if sys.argv[1:2] == ["far"]:
        far(float(sys.argv[2]))
