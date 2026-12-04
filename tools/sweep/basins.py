"""Small-parameter halting basins of the Lean-proved reduced maps (work item 27, 4 December 2026).

For every map module in maps/ (the same `step` the sweep engine runs, each a Lean `next` case for case):

1. Shapes.  A state is a tuple; its *shape* keeps the tags (str, bool, None) and marks the numbers.  The shapes
   are the ones the start orbit visits in its first SHAPE_STEPS steps.
2. Grid.  For each shape, every state whose numbers lie in 0..B (B chosen so a shape has at most about GRID
   states) is iterated until it halts (`step` returns None), leaves the Lean domain (`Stuck`), repeats a state
   (an exact cycle: it never halts), or runs out of budget (MAX_STEPS steps or numbers over MAX_BITS bits).
   Fates are memoised over all visited states with small numbers.
3. Residues.  For each number slot and modulus q = 2..12, the halting rate in each residue class.  A class
   with no halt while the shape's overall rate is high is reported as an *empty class*; the report says
   whether the start orbit (first ORBIT_STEPS steps) ever enters it.
4. Abstract shield search.  Each number slot is abstracted to `v` if v < T, else `T + (v mod q)`.  Transitions
   between abstract states are sampled with random representatives (small and large).  If the abstract states
   reachable from the start's abstraction contain no state where `step` halts, that is a *candidate N3 shield*
   (sampled, so only a lead: a proof must show the abstraction is exact).  Otherwise the report lists the
   abstract halting doorways that the abstraction cannot rule out.

usage:
    python3 tools/sweep/basins.py [SLUG ...] [--out DIR] [--quick] [--slice i/n] [--grid G/G1]
(DIR defaults to $LR_CKPT, so it runs as a longrun job; finished maps are skipped on resume.)
writes DIR/<slug>.json and prints one summary line per map.
"""
import collections
import itertools
import json
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.set_int_max_str_digits(0)

import engine  # noqa: E402
from maps._common import Stuck  # noqa: E402

SHAPE_STEPS = 20000
ORBIT_STEPS = 20000
GRID = 40000
GRID1 = 3000
MAX_STEPS = 3000
MAX_BITS = 2048
MEMO_BITS = 64
MODS = list(range(2, 13))


def isnum(x):
    return (isinstance(x, int) or type(x).__name__ == "mpz") and not isinstance(x, bool)


def shape(s):
    return tuple("#" if isnum(x) else x for x in s)


def numslots(sh):
    return [i for i, x in enumerate(sh) if x == "#"]


def fill(sh, vals):
    out = list(sh)
    for i, v in zip(numslots(sh), vals):
        out[i] = v
    return tuple(out)


def nbits(s):
    return max([int(x).bit_length() for x in s if isnum(x)] or [0])


def safe_step(m, s):
    """-> ('ok', s2) | ('halt', None) | ('stuck', msg) | ('error', msg)"""
    try:
        s2, _ = m.step(s)
    except Stuck as e:
        return "stuck", str(e)[:60]
    except (ValueError, ZeroDivisionError, KeyError, IndexError, TypeError, AssertionError, RecursionError) as e:
        return "error", type(e).__name__
    if s2 is None:
        return "halt", None
    return "ok", tuple(int(x) if type(x).__name__ == "mpz" else x for x in s2)


def start_orbit(m, n):
    s = tuple(int(x) if isnum(x) else x for x in m.START)
    out = [s]
    for _ in range(n):
        k, s2 = safe_step(m, s)
        if k != "ok":
            break
        if nbits(s2) > 4096:  # keep the residue bookkeeping cheap; the long runs are the sweep's job
            break
        s = s2
        out.append(s)
    return out


def fates(m, starts):
    """Fate of each start: ('halt', n) | ('cycle', n) | ('stuck', n) | ('error', n) | ('unknown', n)."""
    memo = {}
    res = {}
    for s0 in starts:
        if s0 in memo:
            res[s0] = memo[s0]
            continue
        path = []
        onpath = {}
        s = s0
        fate = None
        while True:
            if s in memo:
                f, n = memo[s]
                fate = (f, n)
                break
            if s in onpath:
                fate = ("cycle", 0)
                break
            if len(path) >= MAX_STEPS or nbits(s) > MAX_BITS:
                fate = ("unknown", 0)
                break
            onpath[s] = len(path)
            path.append(s)
            k, s2 = safe_step(m, s)
            if k != "ok":
                fate = (k, 1)
                path.pop()
                del onpath[s]
                memo_put(memo, s, (k, 0))
                fate = (k, 0)
                break
            s = s2
        f, n = fate
        for t in reversed(path):
            n += 1
            if f in ("halt", "stuck", "error", "cycle") or f == "unknown":
                memo_put(memo, t, (f, n))
        res[s0] = memo.get(s0, (f, n))
    return res


def memo_put(memo, s, v):
    if nbits(s) <= MEMO_BITS:
        memo[s] = v


def grid_for(sh):
    k = len(numslots(sh))
    if k == 0:
        return [sh], 0
    # one-number maps rarely grow fast enough to leave the memo range, so every start costs a full budget:
    # use a shorter range for them
    B = max(3, int((GRID if k > 1 else GRID1) ** (1.0 / k)) - 1)
    return [fill(sh, v) for v in itertools.product(range(B + 1), repeat=k)], B


def residue_table(cells, k):
    """cells: list of (vals, halted).  -> per slot, per q: list of [n, halts] by residue."""
    out = []
    for j in range(k):
        per = {}
        for q in MODS:
            t = [[0, 0] for _ in range(q)]
            for vals, h in cells:
                c = t[vals[j] % q]
                c[0] += 1
                c[1] += h
            per[q] = t
        out.append(per)
    return out


def empty_classes(table, rate, n, orbit_vals):
    """Residue classes (slot, q, r) with many samples and no halt, while the shape's rate is high."""
    found = []
    if rate < 0.02 or n < 200:
        return found
    for j, per in enumerate(table):
        for q, t in per.items():
            for r, (cnt, h) in enumerate(t):
                if h == 0 and cnt * rate >= 8:
                    # smallest q only: skip if implied by a divisor class
                    if any(q % d == 0 and d < q and (j, d, r % d) in [(a, b, c) for a, b, c, _ in found] for d in MODS):
                        continue
                    entered = sum(1 for v in orbit_vals if v[j] % q == r)
                    found.append((j, q, r, entered))
    return found


FORMS = ((1, 1), (1, 2), (2, 1))  # (a, b): the form a*v_i - b*v_j for each ordered pair i < j


def abstract(vals, T, q, D=0):
    base = tuple(v if v < T else T + (v % q) for v in vals)
    if not D or len(vals) < 2:
        return base
    rel = []
    for i, j in itertools.combinations(range(len(vals)), 2):
        for a, b in FORMS:
            d = a * vals[i] - b * vals[j]
            rel.append(max(-D - 1, min(D + 1, d)))
    return base + tuple(rel)


def representatives(a, T, q, rng, nbig, D=0, k=None):
    """Concrete values in abstract class a (per slot; with D, also matching the relational part)."""
    k = len(a) if k is None else k
    per = a[:k]

    def one_slot(x):
        if x < T:
            return x
        r = x - T
        lo = T + ((r - T) % q)  # smallest v >= T with v = r mod q
        scale = rng.choice((1, 1, 2, 8, 64, 2 ** 20, 2 ** 70))
        return lo + q * rng.randrange(scale)

    if not D or k < 2:
        return [tuple(one_slot(x) for x in per) for _ in range(nbig)]
    reps = []
    tries = 0
    while len(reps) < nbig and tries < 60 * nbig:
        tries += 1
        vals = [one_slot(x) for x in per]
        if rng.random() < 0.7:  # put the point near one of the lines a*v_i = b*v_j + d
            i, j = rng.sample(range(k), 2)
            fa, fb = rng.choice(FORMS)
            pairs = list(itertools.combinations(range(k), 2))
            want = a[k + 3 * pairs.index((min(i, j), max(i, j))) + FORMS.index((fa, fb))] if i < j else None
            base = vals[j] if i < j else vals[i]
            # choose v_i so that fa*v_i - fb*v_j is near `want` (or near 0) and v_i keeps its class
            tgt = (fb * vals[j] + (want if want is not None and abs(want) <= D else rng.randrange(-D, D + 1)))
            if i < j and fa and tgt % fa == 0 and tgt // fa >= 0:
                vals[i] = tgt // fa
            del base
        cand = tuple(vals)
        if abstract(cand, T, q, D) == a:
            reps.append(cand)
    return reps


def shield_search(m, orbit, T, q, rng, nbig=24, cap=200000, D=0):
    """Sampled abstract reachability (BFS) from the start orbit's abstractions.  -> dict.
    When a doorway is reachable, `path` is a shortest abstract route from a start abstraction to it: the
    places a shield at this (T, q) would have to cut."""
    seeds = []
    for s in orbit[:2000]:
        sh = shape(s)
        vals = tuple(s[i] for i in numslots(sh))
        x = (sh, abstract(vals, T, q, D))
        if x not in seeds:
            seeds.append(x)
    parent = {x: None for x in seeds}
    todo = collections.deque(seeds)
    doorways = []
    stuck = 0
    while todo:
        if len(parent) > cap:
            return {"T": T, "q": q, "D": D, "result": "too many abstract states", "states": len(parent)}
        sh, a = todo.popleft()
        for vals in representatives(a, T, q, rng, nbig, D, len(numslots(sh))):
            k, s2 = safe_step(m, fill(sh, vals))
            if k == "halt":
                if (sh, a) not in doorways:
                    doorways.append((sh, a))
                continue
            if k != "ok":
                stuck += 1
                continue
            sh2 = shape(s2)
            v2 = tuple(s2[i] for i in numslots(sh2))
            nxt = (sh2, abstract(v2, T, q, D))
            if nxt not in parent:
                parent[nxt] = (sh, a)
                todo.append(nxt)
    f = fmt_abs(T, q)
    out = {"T": T, "q": q, "D": D, "states": len(parent), "n_doorways": len(doorways),
           "doorways": [f(d) for d in doorways[:12]], "stuck_samples": stuck,
           "result": "candidate shield" if not doorways else "doorway reachable"}
    if doorways:
        path = []
        x = doorways[0]
        while x is not None:
            path.append(f(x))
            x = parent[x]
        out["path"] = path[::-1]
    return out


def fmt_abs(T, q):
    def f(x):
        sh, a = x
        parts = []
        it = iter(a)
        for c in sh:
            if c == "#":
                v = next(it)
                parts.append(str(v) if v < T else f">={T},={v - T}%{q}")
            else:
                parts.append(repr(c))
        rest = list(it)
        return "(" + ", ".join(parts) + ")" + (" rel" + repr(tuple(rest)) if rest else "")
    return f


def analyse(slug, quick=False):
    m = engine.load(slug)
    t0 = time.time()
    orbit = start_orbit(m, ORBIT_STEPS if not quick else 2000)
    shapes = collections.Counter(shape(s) for s in orbit[:SHAPE_STEPS])
    rep = {"slug": slug, "machine": m.MACHINE, "vars": list(m.VARS), "start": repr(m.START), "halt": m.HALT,
           "kind": getattr(m, "KIND", ""), "orbit_steps": len(orbit) - 1, "shapes": []}
    for sh, cnt in shapes.most_common():
        cells, B = grid_for(sh)
        if quick:
            cells = cells[:4000]
        f = fates(m, cells)
        slots = numslots(sh)
        k = len(slots)
        tally = collections.Counter(v[0] for v in f.values())
        hal = [(tuple(s[i] for i in slots), 1 if f[s][0] == "halt" else 0) for s in cells
               if f[s][0] in ("halt", "cycle", "unknown")]
        nh = sum(h for _, h in hal)
        rate = nh / len(hal) if hal else 0.0
        orbit_vals = [tuple(s[i] for i in slots) for s in orbit if shape(s) == sh]
        tab = residue_table(hal, k)
        empt = empty_classes(tab, rate, len(hal), orbit_vals)
        # halting times
        ht = sorted(n for (fa, n) in f.values() if fa == "halt")
        # smallest halting states (by sum of numbers)
        small_halts = sorted((s for s in cells if f[s][0] == "halt"), key=lambda s: (sum(s[i] for i in slots), s))[:8]
        # slowest halting small states
        slow = sorted((s for s in cells if f[s][0] == "halt"), key=lambda s: -f[s][1])[:5]
        cyc = [s for s in cells if f[s][0] == "cycle"][:5]
        rep["shapes"].append({
            "shape": repr(sh), "orbit_visits": cnt, "B": B, "grid": len(cells),
            "fates": dict(tally), "halt_rate": round(rate, 4),
            "halt_steps_median": ht[len(ht) // 2] if ht else None, "halt_steps_max": ht[-1] if ht else None,
            "smallest_halting": [repr(s) for s in small_halts],
            "slowest_halting": [[repr(s), f[s][1]] for s in slow],
            "cycles": [repr(s) for s in cyc],
            "empty_classes": [{"slot": m.VARS[slots[j]] if slots[j] < len(m.VARS) else slots[j], "q": q, "r": r,
                               "start_orbit_enters": e} for j, q, r, e in empt],
            "rate_by_residue": {str(m.VARS[slots[j]] if slots[j] < len(m.VARS) else slots[j]):
                                {str(q): [round(h / c, 3) if c else None for c, h in tab[j][q]] for q in (2, 3, 4, 6, 8, 9, 12)}
                                for j in range(k)},
        })
    # abstract shield search
    rng = random.Random(27)
    shields = []
    configs = [(T, q, 0) for T, q in ((2, 2), (2, 3), (2, 4), (3, 6), (2, 8), (2, 9), (3, 12), (4, 16), (3, 18),
                                       (4, 24), (4, 36))]
    configs += [(T, q, D) for T, q, D in ((2, 2, 4), (2, 3, 4), (2, 4, 6), (3, 6, 8), (3, 12, 14))]
    for T, q, D in configs:
        if quick and q > 6:
            continue
        shields.append(shield_search(m, orbit, T, q, rng, cap=20000 if quick else 60000, D=D))
        if shields[-1]["result"] == "candidate shield":
            # recheck with 6x the samples and two other seeds: sparse sampling misses transitions
            for seed in (1, 2):
                r = shield_search(m, orbit, T, q, random.Random(seed), nbig=150, cap=100000, D=D)
                if r["result"] != "candidate shield":
                    r["result"] = "refuted on recheck (seed %d, 150 samples)" % seed
                    shields.append(r)
                    break
            else:
                shields[-1]["result"] = "candidate shield (rechecked, 150 samples, 3 seeds)"
                break
    rep["shield_search"] = shields
    rep["seconds"] = round(time.time() - t0, 1)
    return rep


def summary(rep):
    sh = rep["shapes"]
    tot = collections.Counter()
    for s in sh:
        tot.update(s["fates"])
    sres = [f"{x['T']}/{x['q']}:{x['result'][:9]}" for x in rep["shield_search"]]
    empt = sum(len(s["empty_classes"]) for s in sh)
    return (f"{rep['machine']}  shapes={len(sh)} fates={dict(tot)} empty_classes={empt} "
            f"shield={sres[-1] if sres else '-'} {rep['seconds']}s")


def main(a):
    out = None
    quick = False
    slc = None
    sl = []
    it = iter(a)
    for x in it:
        if x == "--out":
            out = next(it)
        elif x == "--quick":
            quick = True
        elif x == "--grid":  # e.g. --grid 6000/1000: states per shape for several numbers / for one number
            global GRID, GRID1
            GRID, GRID1 = map(int, next(it).split("/"))
        elif x == "--slice":
            i, n = map(int, next(it).split("/"))
            slc = (i, n)
        else:
            sl.append(x)
    if not sl:
        sl = engine.slugs()
    if slc:
        sl = sl[slc[0]::slc[1]]
    out = out or os.environ.get("LR_CKPT")
    if out:
        os.makedirs(out, exist_ok=True)
    for s in sl:
        if out and os.path.exists(os.path.join(out, s + ".json")):
            continue
        rep = analyse(s, quick)
        print(summary(rep), flush=True)
        if out:
            tmp = os.path.join(out, s + ".json.tmp")
            with open(tmp, "w") as f:
                json.dump(rep, f, indent=1)
            os.replace(tmp, os.path.join(out, s + ".json"))


if __name__ == "__main__":
    main(sys.argv[1:])
