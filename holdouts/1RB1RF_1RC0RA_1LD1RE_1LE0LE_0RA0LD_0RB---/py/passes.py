#!/usr/bin/env python3
"""The run of 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- as two passes, its counter digits, and which tapes halt.

The same table started in state B is 1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---, and started in state D it is the
mirror image of 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB, so every rule here holds for all three (--start).

  passes.py rules                    check the pass rules against the table, for every surrounding tape
  passes.py digits [--start S] [N]   read the turns of the first N steps (default 3e8) as digit lists
  passes.py lists                    every short list of narrow digits: which halt
  passes.py marker                   two digit lists of the real run with the two left seas changed
  passes.py resets [--start S] [N]   the reset tapes of the first N steps with their seas changed
  passes.py windows [--start S] [N]  for each reset tape, the main-sea lengths up to 600 that would halt
  passes.py samerun [N]              do the three start states ever share a reset tape (default 4e10 steps each)
  passes.py counter [--start S] [N]  check the counter rules (one tick; a low digit that runs out) on the first N steps
  passes.py inner [--start S] [N]    whenever a low digit of value 1 runs out: which leftmost-sea lengths would halt
  passes.py long [--start S] [N]     no halt in N steps (default 1e13), by the sea-jumping simulator ../c/fastcfg.cpp
  passes.py merge [N]                the reset tapes of the three starts in N steps (default 2e13): which runs have merged
  passes.py bulkcheck [--start S] [N] the run with many ticks at once against the plain run: same reset tapes at the
                                     same steps for the first N steps (default 1e13)
  passes.py far [--start S] [SEC]    the run with many ticks at once for SEC seconds (default 60): how far, any halt
  passes.py cleaning [--start S] [N] the cleaning time Tc of every reset tape's tail (ticks, behind an endless sea, until
                                     the digits are all on one grid), against the real sea; and seas Tc..Tc+7 redrawn
  passes.py haltword [--start S] [N] reset tapes with a shortened main sea: on those that halt, how long before the halt
                                     the word 11 shows in the frame a carry keeps; on those that do not, whether it does
  passes.py closure [--start S] [N]  from every fifth reset tape with the sea redrawn to Tc..1.3 Tc: are the next 12
                                     reset tapes again at or above their cleaning time (default 3e9 steps)
  passes.py ceiling [--start S] [N]  every third reset tape after 1e8 steps: the largest main-sea length that halts,
                                     on a grid from 0.1 to 1.1 times the real length (default 1e12 steps, 25 minutes)

Everything but `rules` is a computation on bounded runs (C helpers in ../c, compiled to a temporary folder).
"""
import collections
import itertools
import math
import os
import random
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
NAME = "1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---"
TM = {}
for _i, _p in enumerate(NAME.split("_")):
    for _b in (0, 1):
        _t = _p[3 * _b:3 * _b + 3]
        TM["ABCDEF"[_i], _b] = None if _t[0] == "-" else (int(_t[0]), 1 if _t[1] == "R" else -1, _t[2])

# ---- the pass rules -------------------------------------------------------------------------------------------
# Carry: A on the first cell of the word.  (word, written, exit): exit ">" = A on the cell after the word;
# "<D" / "<E" = that state on the cell before the word; "halt".
CARRY = [("01", "10", ">"), ("101", "100", ">"), ("1000", "1010", ">"), ("0010", "1110", ">"),
         ("10010", "10110", ">"), ("000", "001", "<D"), ("0011", "0000", "<E"), ("10011", "01000", "<D"),
         ("11", "11", "halt")]
# Left pass: D on the second cell of a pair.  (pair, written, exit): "<D" = D on the cell before the pair,
# "A" = A on the second cell of the pair.
LEFT = [("10", "01", "<D"), ("11", "00", "<D"), ("01", "00", "A"), ("00", "01", "A")]
# E on a single cell (the exit "<E" of the carry): 1 becomes 0 with D on the cell before; 0 stays with A after.


def run_local(cells, pos, state, lo, hi, maxn=200):
    """run until the head leaves cells[lo:hi] or is in A at a cell > its start or halts"""
    cells = list(cells); start = pos
    for n in range(maxn):
        if not lo <= pos < hi:
            return cells, pos, state
        t = TM[state, cells[pos]]
        if t is None:
            return cells, pos, "halt"
        cells[pos] = t[0]; pos += t[1]; state = t[2]
        if state == "A" and n > 0 and (pos >= hi or pos < lo):
            return cells, pos, state
    raise RuntimeError("no exit")


def cmd_rules():
    pad = 3
    n = 0
    for word, out, ex in CARRY:
        for ctx in itertools.product((0, 1), repeat=2 * pad):
            cells = list(ctx[:pad]) + [int(c) for c in word] + list(ctx[pad:])
            lo, hi = pad, pad + len(word)
            # the carry reads the word only; run step by step until the head is outside the word in a fixed state
            c2 = list(cells); pos = lo; st = "A"; res = None
            for k in range(100):
                t = TM[st, c2[pos]]
                if t is None:
                    res = "halt"; break
                c2[pos] = t[0]; pos += t[1]; st = t[2]
                if pos == hi and st == "A": res = ">"; break
                if pos == lo - 1 and st in "DE": res = "<" + st; break
                assert lo <= pos < hi, (word, ctx)
            assert res == ex, (word, res)
            want = cells[:lo] + [int(c) for c in out] + cells[hi:]
            assert c2 == want, (word, ctx)
            n += 1
    # the words are a complete prefix code: every infinite word starts with exactly one of them
    for w in itertools.product("01", repeat=6):
        w = "".join(w)
        assert sum(w.startswith(x[0]) for x in CARRY) == 1, w
    for pair, out, ex in LEFT:
        for ctx in itertools.product((0, 1), repeat=2 * pad):
            cells = list(ctx[:pad]) + [int(c) for c in pair] + list(ctx[pad:])
            c2 = list(cells); pos = pad + 1; st = "D"
            for k in range(2):
                t = TM[st, c2[pos]]; c2[pos] = t[0]; pos += t[1]; st = t[2]
            res = "<D" if (st == "D" and pos == pad - 1) else "A" if (st == "A" and pos == pad + 1) else None
            assert res == ex and c2 == cells[:pad] + [int(c) for c in out] + cells[pad + 2:], (pair, ctx)
            n += 1
    assert TM["E", 1] == (0, -1, "D") and TM["E", 0] == (0, 1, "A")
    # A is entered only by B1 and E0, which both write 0 and move right: the cell left of a carry start is 0
    assert [k for k, v in TM.items() if v and v[2] == "A"] == [("B", 1), ("E", 0)]
    # the only way to stop: A on 1 followed by 1 (A1 = 1RF, F1 halts)
    assert [k for k, v in TM.items() if v is None] == [("F", 1)] and [k for k, v in TM.items() if v and v[2] == "F"] == [("A", 1)]
    print("rules OK: 9 carry words (a complete prefix code), 4 pairs of the left pass, %d cases" % n)


# ---- C helpers ------------------------------------------------------------------------------------------------
_BIN = {}


def binary(name):
    if name not in _BIN:
        d = tempfile.mkdtemp(prefix="passes-")
        out = os.path.join(d, name)
        src = os.path.join(HERE, "..", "c", name + ".c")
        if os.path.exists(src):
            subprocess.run(["gcc", "-O2", "-o", out, src], check=True)
        else:
            subprocess.run(["g++", "-O2", "-o", out, src + "pp"], check=True)
        _BIN[name] = out
    return _BIN[name]


def turns(start, nsteps, every=1):
    p = subprocess.Popen([binary("turns"), start, "-", str(nsteps), str(every)], stdout=subprocess.PIPE, text=True)
    for line in p.stdout:
        f = line.split()
        if f[0] != "HALT":
            yield int(f[0]), f[1], f[2] if len(f) > 2 else ""
    p.wait()


def halts(cfgs, nsteps, jobs=4, fast=False):
    """cfgs: list of (L, R) strings; returns {index: step} for those that halt within nsteps (fast: by fastcfg)"""
    parts = [list(range(i, len(cfgs), jobs)) for i in range(jobs)]
    procs = []
    for part in parts:
        inp = "".join("%s %s\n" % (cfgs[i][0], cfgs[i][1] or "-") for i in part)
        f = tempfile.TemporaryFile("w+"); f.write(inp); f.seek(0)
        procs.append(subprocess.Popen([binary("fastcfg" if fast else "runcfg"), str(nsteps)], stdin=f, stdout=subprocess.PIPE,
                                      stderr=subprocess.DEVNULL, text=True))
    res = {}
    for part, p in zip(parts, procs):
        for line in p.communicate()[0].split("\n"):
            f = line.split()
            if f and f[0] == "HALT":
                res[part[int(f[2])]] = int(f[4])
    return res


# ---- digits ---------------------------------------------------------------------------------------------------
CODE = {0: "01", 1: "11", 2: "10"}
VAL = {v: k for k, v in CODE.items()}


def tape_of(digits):
    """the cells from the head on, at a turn at the marker: 1, then for each digit (width, value) its sea
    (01)^width and its two pairs 00 xy"""
    return "1" + "".join("01" * k + "00" + CODE[v] for k, v in digits)


def parse_digits(right):
    """inverse of tape_of; None if the cells are not of that form"""
    if not right or right[0] != "1":
        return None
    body = right[1:].rstrip("0")
    if len(body) % 2:
        body += "0"
    i = 0; k = 0; out = []
    while i < len(body):
        pr = body[i:i + 2]
        if pr == "01":
            k += 1; i += 2
        elif pr == "00" and (body[i + 2:i + 4] + "00")[:2] in VAL:
            out.append((k, VAL[(body[i + 2:i + 4] + "00")[:2]])); k = 0; i += 4
        else:
            return None
    return out if k == 0 else None


def show(digits):
    return " ".join("%d%s" % (k, "abc"[v]) for k, v in digits)


def cmd_digits(start, nsteps):
    n = ok = 0
    left = collections.Counter(); low = collections.Counter()
    for t, L, R in turns(start, nsteps):
        if not R.startswith("1"):
            continue
        n += 1
        d = parse_digits(R)
        left[re.sub(r"(?:10){2,}", "S", L)] += 1
        if not d:
            continue
        ok += 1
        low[d[0][1]] += 1
    print("start %s, %d steps: %d turns with the head cell 1; %d (%.1f%%) are digit lists" % (start, nsteps, n, ok, 100.0 * ok / n))
    print("low digit value at those turns:", dict(sorted(low.items())))
    print("left of the head (S = a sea of 2 or more pairs 10), commonest shapes:")
    for w, c in left.most_common(12):
        print("  %7d  %s" % (c, w))
    print("  %d shapes in all" % len(left))


def cmd_lists():
    cfgs = []; lists = []
    for m, wr in ((3, 4), (4, 3), (5, 2)):
        for d in itertools.product(itertools.product(range(wr), range(3)), repeat=m):
            d = list(d) + [(0, 2)]
            lists.append(d); cfgs.append(("0" + "10" * 7, tape_of(d)))
    h = halts(cfgs, 200000)
    print("%d digit lists (3 digits of width 0..3, 4 of width 0..2, 5 of width 0..1, then a top digit 0c; left sea of 7 pairs)" % len(cfgs))
    print("%d halt within 200,000 steps:" % len(h))
    for i in sorted(h):
        print("  %-22s step %d" % (show(lists[i]), h[i]))


MARKER_LISTS = [("1b 0c 0b 0b 0c", [(1, 1), (0, 2), (0, 1), (0, 1), (0, 2)], 1, 71, 2962044),
                ("1b 0a 0c 0b 0c", [(1, 1), (0, 0), (0, 2), (0, 1), (0, 2)], 1, 62, 2964602)]


def cmd_marker():
    for name, tail, v0, yreal, step in MARKER_LISTS:
        for x in (20, 200):
            ys = list(range(330))
            cfgs = [("0" + "10" * x, tape_of([(y, v0)] + tail)) for y in ys]
            h = halts(cfgs, 20000000)
            print("digits yb %s (the run has y = %d at step %d), left sea %d pairs: halts for y in %s"
                  % (name, yreal, step, x, sorted(ys[i] for i in h)))


def cmd_resets(start, nsteps):
    tapes = [(t, R) for t, L, R in turns(start, nsteps) if L == "0" and t > 3000 and re.match(r"(?:10){2,}", R)]
    print("start %s: %d reset tapes in %d steps" % (start, len(tapes), nsteps))
    cfgs = []
    for t, R in tapes:
        m = re.match(r"(?:10)+", R)
        for n in range(2, 81):
            cfgs.append(("0", "10" * n + R[m.end():]))
    h = halts(cfgs, 2000000)
    print("main sea set to 2..80 pairs: %d tapes, %d halt within 2,000,000 steps" % (len(cfgs), len(h)))
    rnd = random.Random(7); cfgs = []
    for t, R in tapes:
        for rep in range(12):
            cfgs.append(("0", re.sub(r"(?:10){2,}", lambda m: "10" * rnd.randint(2, 30), R)))
    h = halts(cfgs, 10000000)
    print("every sea of 2 or more pairs redrawn in 2..30: %d tapes, %d halt within 10,000,000 steps" % (len(cfgs), len(h)))


def cmd_windows(start, nsteps):
    tapes = [(t, R) for t, L, R in turns(start, nsteps) if L == "0" and t > 3000 and re.match(r"(?:10){2,}", R)]
    res = collections.defaultdict(list)
    for lo, hi in ((2, 100), (101, 300), (301, 600)):
        cfgs = []; meta = []
        for t, R in tapes:
            m = re.match(r"(?:10)+", R)
            for n in range(lo, hi + 1):
                cfgs.append(("0", "10" * n + R[m.end():])); meta.append((t, m.end() // 2, n))
        h = halts(cfgs, 6 * hi * hi + 5000)     # a round of n sweeps takes about 2 n^2 steps
        for i in h:
            res[meta[i][:2]].append(meta[i][2])
    print("start %s: %d reset tapes in %d steps; %d have a halting main-sea length in 2..600" % (start, len(tapes), nsteps, len(res)))
    for (t, n0), v in sorted(res.items()):
        v.sort()
        par = "odd" if all(x % 2 for x in v) else "even" if not any(x % 2 for x in v) else "mixed"
        print("  step %d, real length %d: halts for %d..%d (%d values, all %s)" % (t, n0, v[0], v[-1], len(v), par))


def cmd_samerun(nsteps):
    sets = {}
    procs = {s: subprocess.Popen([binary("resets"), s, str(nsteps)], stdout=subprocess.PIPE, text=True) for s in "ABD"}
    for s, p in procs.items():
        sets[s] = {line.split()[1] for line in p.communicate()[0].split("\n") if line and not line.startswith("HALT")}
    for a, b in itertools.combinations("ABD", 2):
        print("start %s (%d reset tapes) and start %s (%d): %d in common" % (a, len(sets[a]), b, len(sets[b]), len(sets[a] & sets[b])))


# ---- the counter: one tick, and the three ways a low digit runs out ----

LEFT_SHAPE = re.compile(r"^((?:10)*)(?:0((?:10)+))?((?:11(?:10)*)*)$")


def parse_left(left):
    """the cells up to the head at a marker turn as (m, q, walls): seas (10)^m 0 (10)^q (or (10)^q alone, m = 0),
    then walls 11 each followed by a sea (10)^s, listed by s; None for any other shape"""
    m = LEFT_SHAPE.match(left.lstrip("0"))
    if not m:
        return None
    a = len(m.group(1)) // 2
    mk, q = (0, a) if m.group(2) is None else (a, len(m.group(2)) // 2)
    return mk, q, [len(x) // 2 for x in re.findall(r"11((?:10)*)", m.group(3))]


def increment(digits):
    """add one to the digit values, lowest first; a carry out of the top makes a new top digit of width 0, value 2"""
    d = list(digits)
    for i, (w, v) in enumerate(d):
        if v < 2:
            d[i] = (w, v + 1)
            return d
        d[i] = (w, 0)
    return d + [(0, 2)]


def run_out(left, digits):
    """the next clean marker turn after a low digit of width 0, when the next digit has width >= 1; None if the
    inner marker's jump 2*3^k does not fit in the leftmost sea"""
    mk, q, walls = left
    walls = list(walls)
    v = digits[0][1]
    rest = [(digits[1][0] - 1, digits[1][1])] + list(digits[2:])
    grow = {0: 3, 1: 1, 2: 1}[v]
    if walls: walls[-1] += grow
    else: q += grow
    if v == 0:                       # absorbed into the sea
        return (mk, q, walls), increment(rest)
    walls.append(1)                  # values 1 and 2 become a wall 11 10
    if v == 2:
        return (mk, q, walls), increment(rest)
    jump = 2 * 3 ** (len(walls) - 1)
    if jump >= q - 1:
        return None
    return (mk + jump, q - jump, walls), rest


def cmd_counter(start, nsteps):
    prev = None; st = collections.Counter(); bad = []
    for t, left, right in turns(start, nsteps):
        d = parse_digits(right)
        if not d:
            continue
        cur = (parse_left(left), d, left.lstrip("0"))
        if prev and prev[1][0][0] >= 1:
            want = increment([(prev[1][0][0] - 1, prev[1][0][1])] + prev[1][1:])
            ok = d == want and cur[2] == prev[2] + "10"
            st["tick", ok] += 1
            if not ok: bad.append((t, "tick"))
        elif prev and prev[0] and len(prev[1]) >= 2 and prev[1][1][0] >= 1:
            p = run_out(prev[0], prev[1]); v = prev[1][0][1]
            k = "jump does not fit" if p is None else p == (cur[0], cur[1])
            st["run-out of value %d" % v, k] += 1
            if k is False: bad.append((t, "run-out"))
        prev = cur
    for k, n in sorted(st.items(), key=str):
        print("start %s  %-22s %-18s %d" % (start, k[0], {True: "as the rule says", False: "DIFFERENT"}.get(k[1], k[1]), n))
    assert not bad, bad[:5]
    print("counter: OK")


def cmd_inner(start, nsteps, cap=1500):
    ev = []
    for t, left, right in turns(start, nsteps):
        d = parse_digits(right)
        sh = parse_left(left)
        if d and d[0] == (0, 1) and sh and sh[1] >= 2:
            m = LEFT_SHAPE.match(left.lstrip("0"))
            ev.append((t, sh, m.group(3), right))
    scanned = hit = 0
    for t, (mk, q, walls), rest, right in ev:
        jump = 2 * 3 ** len(walls); hi = min(cap, 2 * (mk + jump) + 80)
        if mk + jump + 40 > cap:
            continue
        qs = list(range(2, hi + 1))
        pre = "0" + "10" * mk + "0" if mk else "0"
        hs = halts([(pre + "10" * x + rest, right.rstrip("0") + "0") for x in qs], 40 * hi * hi + 2000000, fast=True)
        scanned += 1
        if hs:
            hit += 1
            hq = sorted(qs[i] for i in hs)
            print("start %s step %d: inner marker %d, real sea %d, %d walls, jump %d: halts for sea %d..%d (%d lengths),"
                  " that is leftmost sea %d..%d in all" % (start, t, mk, q, len(walls), jump, hq[0], hq[-1], len(hq),
                                                           mk + hq[0], mk + hq[-1]))
    print("start %s: %d moments in %d steps, %d scanned (sea 2..%d), %d with a halting length"
          % (start, len(ev), nsteps, scanned, cap, hit))


def cmd_long(start, nsteps):
    out = subprocess.run([binary("fastcfg"), "runq", start, str(nsteps)], capture_output=True, text=True).stdout
    last = out.strip().split("\n")[-1] if out.strip() else ""
    assert "HALT" not in out, out[-200:]
    print("start %s: no halt in %d steps (last line: %s)" % (start, nsteps, last))


def reset_hashes(start, nsteps):
    """{hash of the tape at a reset sweep: step}, first occurrence"""
    out = {}
    p = subprocess.Popen([binary("fastcfg"), "runh", start, str(nsteps)], stdout=subprocess.PIPE, text=True)
    for line in p.stdout:
        f = line.split()
        if len(f) >= 3 and f[0].isdigit():
            out.setdefault(f[1], int(f[0]))
    p.wait()
    return out


def cmd_merge(nsteps):
    runs = {s: reset_hashes(s, nsteps) for s in "ABD"}
    for x, y in ("AD", "AB", "BD"):
        common = sorted(set(runs[x]) & set(runs[y]), key=lambda k: runs[x][k])
        msg = "starts %s and %s: %d and %d reset tapes in %d steps, %d in common" % (
            x, y, len(runs[x]), len(runs[y]), nsteps, len(common))
        if common:
            k = common[0]
            later = [h for h in runs[x] if runs[x][h] >= runs[x][k]]
            msg += "; first at step %d of %s = step %d of %s; step differences %s; %d of the %d later tapes of %s" \
                   " are tapes of %s" % (runs[x][k], x, runs[y][k], y, sorted(set(runs[x][h] - runs[y][h] for h in common)),
                                         sum(h in runs[y] for h in later), len(later), x, y)
        print(msg)


def cmd_ceiling(start, nsteps, stride=3):
    p = subprocess.Popen([binary("fastcfg"), "run", start, str(nsteps)], stdout=subprocess.PIPE, text=True)
    k = seen = 0; worst = 0.0; hits = []
    for line in p.stdout:
        sp = line.find(" ")
        if sp < 0 or line.startswith("HALT"):
            continue
        k += 1
        t = int(line[:sp]); body = line[sp + 1:].strip()
        m = re.match(r"(?:10){2,}", body)
        if k % stride or not m or t < 1e8:
            continue
        n0 = m.end() // 2; tail = body[m.end():]
        grid = set(); x = 0.1 * n0
        while x < 1.1 * n0:
            grid.add(int(x)); grid.add(int(x) + 1); x *= 1.03
        grid = sorted(grid)
        hs = halts([("0", "10" * n + tail) for n in grid], 6 * grid[-1] ** 2 + 1000000, fast=True)
        seen += 1
        if hs:
            top = max(grid[i] for i in hs); worst = max(worst, top / n0); hits.append(t)
            print("start %s step %d: sea %d = %.2f x 3^%d; largest halting length %d (%.3f of it)"
                  % (start, t, n0, n0 / 3 ** int(math.log(n0 / 3.0, 3)), int(math.log(n0 / 3.0, 3)), top, top / n0), flush=True)
    print("start %s: %d reset tapes, %d halt for some length from 0.1 to 1.1 of the real one; largest ratio %.3f"
          % (start, seen, len(hits), worst))


# ---- the cleaning time of a tail ----

def cleaning_time(tail, sea):
    big = 4 * sea + 20000
    out = subprocess.run([binary("fastcfg"), "clean", str(60 * big * big)], input="0 " + "10" * big + tail + "\n",
                         capture_output=True, text=True).stdout
    return int(out.split()[6]) if out.startswith("CLEAN") else None


def reset_tapes(start, nsteps, first=10 ** 6):
    p = subprocess.Popen([binary("fastcfg"), "run", start, str(nsteps)], stdout=subprocess.PIPE, text=True)
    for line in p.stdout:
        sp = line.find(" ")
        if sp < 0 or not line[:sp].isdigit() or int(line[:sp]) < first:
            continue
        body = line[sp + 1:].strip()
        m = re.match(r"(?:10){2,}", body)
        if m:
            yield int(line[:sp]), m.end() // 2, body[m.end():]


def cmd_cleaning(start, nsteps):
    rows = []; tested = 0; bad = []
    for t, sea, tail in reset_tapes(start, nsteps):
        tc = cleaning_time(tail, sea)
        assert tc is not None, t
        rows.append((sea / max(tc, 1), t, sea, tc))
        ns = list(range(max(2, tc), tc + 8))
        hs = halts([("0", "10" * n + tail) for n in ns], 20 * ns[-1] ** 2 + 2000000, fast=True)
        tested += len(ns); bad += [(t, ns[i]) for i in hs]
    rows.sort()
    print("start %s: %d reset tapes from step 1e6 to %d, each has a cleaning time; real sea / cleaning time: smallest"
          " %.2f, below 2: %d, below 3: %d" % (start, len(rows), nsteps, rows[0][0], sum(r[0] < 2 for r in rows),
                                               sum(r[0] < 3 for r in rows)))
    for r in rows[:4]:
        print("   ratio %.2f at step %d: sea %d, cleaning time %d" % r)
    print("   %d seas redrawn to the cleaning time or up to 7 more: %d halt %s" % (tested, len(bad), bad[:5]))


def cmd_closure(start, nsteps, stride=5, gens=12):
    k = starts = checked = below = halted = 0
    for t, sea, tail in reset_tapes(start, nsteps):
        k += 1
        if k % stride:
            continue
        tc = cleaning_time(tail, sea)
        for n in sorted({max(tc, 2), tc + 1, tc + 2, int(1.1 * tc) + 2, int(1.3 * tc) + 3, int(1.3 * tc) + 4}):
            starts += 1
            out = subprocess.run([binary("fastcfg"), "resets", str(gens), str(4000 * (n + len(tail)) ** 2 + 10 ** 8)],
                                 input="0 " + "10" * n + tail + "\n", capture_output=True, text=True).stdout
            halted += "HALT" in out
            for line in out.split("\n"):
                f = line.split()
                if line.startswith("RESET") and len(f) > 5:
                    m = re.match(r"(?:10)*", f[5]); n2 = m.end() // 2
                    checked += 1
                    below += n2 < cleaning_time(f[5][m.end():], n2)
    print("start %s: %d redrawn starts, %d halt within %d resets; %d later reset tapes, %d with a sea below their"
          " cleaning time" % (start, starts, halted, gens, checked, below))


def cmd_bulkcheck(start, nsteps):
    def seq(extra):
        out = subprocess.run([binary("fastcfg"), "runh", start, str(nsteps)] + extra, capture_output=True, text=True).stdout
        return [tuple(l.split()[:2]) for l in out.split("\n") if len(l.split()) >= 3]
    plain = seq([]); bulk = seq(["bulk"])
    n = len(plain)
    assert n > 10 and bulk[:n] == plain, "the two runs differ"
    print("start %s: the %d reset tapes of the first %d steps are the same, at the same steps, with many ticks at once"
          " (which goes on to step %s)" % (start, n, nsteps, bulk[-1][0]))


def cmd_far(start, seconds):
    try:
        out = subprocess.run([binary("fastcfg"), "runq", start, "9000000000000000000", "bulk"], capture_output=True,
                             text=True, timeout=seconds).stdout
    except subprocess.TimeoutExpired as e:
        out = e.stdout.decode() if isinstance(e.stdout, bytes) else (e.stdout or "")
    lines = [l for l in out.strip().split("\n") if l]
    halted = [l for l in lines if l.startswith("HALT")]
    print("start %s after %d seconds: %s" % (start, seconds, halted[0] if halted else "no halt; last report: " + lines[-1]))


# ---- the halting word in the frame of a carry ----
def carry_cut(b):
    """The cells right of the head at an E-reads-0 turn, cut into words: 01 = s; a word that starts with 00 is a digit
    of 4 cells (the carry turns on it until its value is 2, then passes all 4); words that start with 1 as a carry
    reads them, 11 = H."""
    b = list(b)
    while b and b[-1] == 0:
        b.pop()
    n = len(b); b += [0] * 6; p = 0; w = []
    while p < n:
        if b[p] == 0:
            if b[p + 1] == 1: w.append("s"); p += 2
            else: w.append("zacb"[b[p + 2] * 2 + b[p + 3]]); p += 4
        elif b[p + 1] == 1: w.append("H"); p += 2
        elif b[p + 2] == 1: w.append("m"); p += 3
        elif b[p + 3] == 0: w.append("x"); p += 4
        elif b[p + 4] == 0: w.append("y"); p += 5
        else: w.append("Z"); p += 5
    return "".join(w)


def halt_word_turns(cells, nsteps):
    """(halting step or None, for each E-reads-0 turn whether H is in the cut); cells from the head on, head in A."""
    table = {"A": ((1, 1, "B"), (1, 1, "F")), "B": ((1, 1, "C"), (0, 1, "A")), "C": ((1, -1, "D"), (1, 1, "E")),
             "D": ((1, -1, "E"), (0, -1, "E")), "E": ((0, 1, "A"), (0, -1, "D")), "F": ((0, 1, "B"), None)}
    tape = {i: int(c) for i, c in enumerate(cells)}
    pos, st, hi, seen = 0, "A", len(cells), []
    for n in range(nsteps):
        c = tape.get(pos, 0)
        if st == "E" and c == 0:
            seen.append("H" in carry_cut([tape.get(i, 0) for i in range(pos + 1, hi + 2)]))
        t = table[st][c]
        if t is None:
            return n, seen
        tape[pos] = t[0]; pos += t[1]; st = t[2]; hi = max(hi, pos)
    return None, seen


def cmd_haltword(start, nsteps, tapes=500, seas=120, controls=400):
    """Reset tapes with the main sea shortened: on those that halt, when does H show in the cut?"""
    rng = random.Random(start)
    exe = binary("fastcfg")
    out = subprocess.run([exe, "run", start, str(nsteps)], capture_output=True, text=True).stdout
    ls = [l.split() for l in out.split("\n")]
    ls = [f[1] for f in ls if len(f) == 2 and set(f[1]) <= set("01") and int(f[0]) > 10 ** 6]
    cfgs = []
    for r in rng.sample(ls, min(tapes, len(ls))):
        k = 0
        while r[2 * k:2 * k + 2] == "10":
            k += 1
        top = min(int(.2 * k) + 10, 400)
        cfgs += ["10" * j + r[2 * k:] for j in rng.sample(range(1, top), min(seas, top - 1))]
    res = subprocess.run([exe, "5000000"], input="".join("- %s\n" % c for c in cfgs), capture_output=True, text=True).stdout
    halt = {int(f[2]): int(f[4]) for f in (l.split() for l in res.split("\n")) if f and f[0] == "HALT"}
    lead = []; odd = 0
    for i, step in halt.items():
        n, seen = halt_word_turns(cfgs[i], 2 * step + 100)
        assert n is not None
        if True in seen and all(seen[seen.index(True):]): lead.append(len(seen) - seen.index(True))
        else: odd += 1
    rest = [c for i, c in enumerate(cfgs) if i not in halt]
    false = sum(any(halt_word_turns(c, 50000)[1]) for c in rng.sample(rest, min(controls, len(rest))))
    print("start %s: %d tapes with a shortened sea, %d halt within 5000000 steps" % (start, len(cfgs), len(halt)))
    print("  on %d of them 11 enters the cut and stays until the halt, %s turns before it; other behaviour: %d" % (
        len(lead), "%d to %d" % (min(lead), max(lead)) if lead else "-", odd))
    print("  of %d tapes that did not halt, %d ever show 11 in the cut (first 50000 steps)" % (min(controls, len(rest)), false))


if __name__ == "__main__":
    args = sys.argv[1:]
    start = "A"
    if "--start" in args:
        i = args.index("--start"); start = args[i + 1]; del args[i:i + 2]
    cmd = args[0] if args else "rules"
    num = int(float(args[1])) if len(args) > 1 else None
    if cmd == "rules": cmd_rules()
    elif cmd == "digits": cmd_digits(start, num or 300000000)
    elif cmd == "lists": cmd_lists()
    elif cmd == "marker": cmd_marker()
    elif cmd == "resets": cmd_resets(start, num or 300000000)
    elif cmd == "windows": cmd_windows(start, num or 300000000)
    elif cmd == "samerun": cmd_samerun(num or 40000000000)
    elif cmd == "counter": cmd_counter(start, num or 300000000)
    elif cmd == "inner": cmd_inner(start, num or 300000000)
    elif cmd == "long": cmd_long(start, num or 10 ** 13)
    elif cmd == "merge": cmd_merge(num or 2 * 10 ** 13)
    elif cmd == "bulkcheck": cmd_bulkcheck(start, num or 10 ** 13)
    elif cmd == "far": cmd_far(start, num or 60)
    elif cmd == "cleaning": cmd_cleaning(start, num or 10 ** 11)
    elif cmd == "haltword": cmd_haltword(start, num or 2 * 10 ** 10)
    elif cmd == "closure": cmd_closure(start, num or 3 * 10 ** 9)
    elif cmd == "ceiling": cmd_ceiling(start, num or 10 ** 12)
    else: sys.exit(__doc__)
