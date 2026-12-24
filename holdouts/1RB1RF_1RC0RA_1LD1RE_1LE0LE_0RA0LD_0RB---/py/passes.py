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

Everything but `rules` is a computation on bounded runs (C helpers in ../c, compiled to a temporary folder).
"""
import collections
import itertools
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
        subprocess.run(["gcc", "-O2", "-o", out, os.path.join(HERE, "..", "c", name + ".c")], check=True)
        _BIN[name] = out
    return _BIN[name]


def turns(start, nsteps, every=1):
    p = subprocess.Popen([binary("turns"), start, "-", str(nsteps), str(every)], stdout=subprocess.PIPE, text=True)
    for line in p.stdout:
        f = line.split()
        if f[0] != "HALT":
            yield int(f[0]), f[1], f[2] if len(f) > 2 else ""
    p.wait()


def halts(cfgs, nsteps, jobs=4):
    """cfgs: list of (L, R) strings; returns {index: step} for those that halt within nsteps"""
    parts = [list(range(i, len(cfgs), jobs)) for i in range(jobs)]
    procs = []
    for part in parts:
        inp = "".join("%s %s\n" % (cfgs[i][0], cfgs[i][1] or "-") for i in part)
        f = tempfile.TemporaryFile("w+"); f.write(inp); f.seek(0)
        procs.append(subprocess.Popen([binary("runcfg"), str(nsteps)], stdin=f, stdout=subprocess.PIPE,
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
    else: sys.exit(__doc__)
