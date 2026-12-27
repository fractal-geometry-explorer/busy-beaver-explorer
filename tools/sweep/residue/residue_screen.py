#!/usr/bin/env python3
"""residue_screen.py: can a map of tools/sweep/maps be followed by residues alone?

Brainstorm item 25 (23 December 2026), "residue sieves for orbit hunts": where a halt needs the orbit value in a
residue class, follow only the residues and skip the big numbers.  That works for a map exactly when the branch
taken at every event, and the next residue, are functions of the current residue modulo one fixed M.  This script
measures, for every proved map, how far that is from true.

For each map it runs the orbit from START until the numbers are large (or a budget is spent), takes that state s0,
records the next T events (the labels of `accel` if the module has one, else of `step`), and then repeats the T
events from s0 with ONE big coordinate x replaced by x + M, for M = 144 B^e with B in (2, 3, 6, 10, 210) and B^e near
2^16, 2^64, 2^256, 2^1024, and again with B^e near x/2^1024, x/2^256, x/2^64 (the factor 144 keeps x mod 12
for a few events whatever B is).  L is the number of events for which the labels still agree.

    L = T for a small M          the coordinate enters the next T branch decisions only through x mod M
                                 ("closed": a residue walk would do)
    L grows in step with log M   every event uses up digits of the residue; `bits/event` is (log2 M) / L for the
                                 best base.  A walk over N events must carry x mod 2^(bits/event * N), to be
                                 compared with the number itself, which grows by `growth` bits per event
    L does not grow with M       the decisions read the size or the leading digits of x, not a residue

usage:
    python3 residue_screen.py              all maps, a table (about 2 minutes)
    python3 residue_screen.py SLUG ...     chosen maps, with the L table per coordinate
    python3 residue_screen.py --json F     also write the rows to F
    python3 residue_screen.py --selftest   five synthetic maps with known answers
"""
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
import engine  # noqa: E402
from maps._common import Stuck  # noqa: E402

BASES = (2, 3, 6, 10, 210)
LOW = (16, 64, 256, 1024)        # log2 of the small moduli
REL = (64, 256, 1024)            # log2 of x / (M / 144) for the large ones
T_EVENTS = 3000
WARM_BITS = 6000
WARM_SECONDS = 3.0
WARM_EVENTS = 300000
RUN_SECONDS = 1.5


def isnum(x):
    return isinstance(x, int) and not isinstance(x, bool)


def advancer(m):
    acc = getattr(m, "accel", None)
    if acc is None:
        return lambda s: m.step(s)

    def adv(s):
        s2, _n, lab = acc(s)
        return s2, lab
    return adv


def obs(lab, s):
    """What a walk that skips the big numbers must still get right at each event: the branch label, the size (bit
    length) of every number, which is where thresholds and levels show, and every number mod 12, which is what
    the halting tests read (a map may floor without branching and only test the remainder much later)."""
    if s is None:
        return (lab, None)
    return (lab, tuple((x.bit_length(), int(x % 12)) for x in s if isnum(x)))


def itinerary(adv, s, t, seconds, ref=None):
    """obs of up to t events from s; with `ref`, stops at the first one that differs.  Returns (list, end state)."""
    out, t0 = [], time.time()
    for i in range(t):
        try:
            s2, lab = adv(s)
        except Stuck:
            out.append(("<stuck>", None))
            return out, None
        o = obs(lab, s2)
        out.append(o)
        if ref is not None and (i >= len(ref) or ref[i] != o):
            return out, s2
        if s2 is None:
            return out, None
        s = s2
        if (i & 63) == 0 and time.time() - t0 > seconds:
            break
    return out, s


def agree(a, b):
    n = min(len(a), len(b))
    for i in range(n):
        if a[i] != b[i]:
            return i
    return n


def screen(slug, verbose=False):
    m = engine.load(slug) if isinstance(slug, str) else slug
    adv = advancer(m)
    row = {"slug": getattr(m, "SLUG", ""), "machine": m.MACHINE, "kind": getattr(m, "KIND", "")}
    s, n, t0 = m.START, 0, time.time()
    while engine.bits(s) < WARM_BITS and n < WARM_EVENTS and time.time() - t0 < WARM_SECONDS:
        try:
            s2, _ = adv(s)
        except Stuck:
            break
        if s2 is None:
            break
        s, n = s2, n + 1
    row["warm_events"], row["bits"] = n, engine.bits(s)
    ref, send = itinerary(adv, s, T_EVENTS, RUN_SECONDS)
    t = len(ref)
    row["T"] = t
    row["growth"] = round((engine.bits(send) - engine.bits(s)) / t, 4) if send is not None and t else None
    coords = [j for j, x in enumerate(s) if isnum(x) and x.bit_length() >= 192]
    if not coords or t < 50:
        row["verdict"] = "small"
        return row
    row["coords"] = {}
    low_rate, top_rate, low_by, top_by = 0.0, 0.0, None, None
    for j in coords:
        x, tab = s[j], {}
        nb = x.bit_length()
        sizes = sorted(set(k for k in LOW + tuple(nb - r for r in REL) if 8 <= k <= nb - 8))
        for b in BASES:
            for k in sizes:
                mod = 144 * b ** max(1, round(k / math.log2(b)))
                p = tuple(x + mod if i == j else v for i, v in enumerate(s))
                lab, _ = itinerary(adv, p, t, RUN_SECONDS, ref)
                tab[(b, k)] = agree(ref, lab)
        name = m.VARS[j] if j < len(getattr(m, "VARS", ())) else str(j)
        c = classify(tab, t, nb)
        row["coords"][name] = {"bits": nb, "L": {f"{b}^e~2^{k}": v for (b, k), v in tab.items()}, **c}
        if verbose:
            print(f"  {name} ({nb} bits): low digits {c['low']}, leading digits {c['top']}")
            for b in BASES:
                print("     base %-4d" % b + "  ".join(f"2^{k}: {tab[(b, k)]}" for k in sizes))
        for part, cur in (("low", low_rate), ("top", top_rate)):
            v = c[part]
            r = math.inf if v == "none" else (v if isinstance(v, float) else 0.0)
            if r > cur:
                if part == "low":
                    low_rate, low_by = r, name
                else:
                    top_rate, top_by = r, name
    row["low_rate"], row["low_by"], row["top_rate"], row["top_by"] = low_rate, low_by, top_rate, top_by
    row["verdict"] = "followable" if low_rate == 0 and top_rate == 0 else "not followable"
    if n >= WARM_EVENTS and row["bits"] < 1000:
        row["verdict"] = "slow"          # under 0.01 bits per event: the exact numbers are cheap already
    return row


def rate(tab, base, ks, t, key=lambda k: k):
    """Bits per event from L at the sizes ks (L must grow with key(k)); None if L does not grow."""
    pts = sorted((key(k), tab[(base, k)]) for k in ks)
    inside = [p for p in pts if p[1] < t]
    if not inside:
        return 0.0                                   # every size outlasts the window
    if len(inside) == 1:
        return inside[0][0] / max(1, inside[0][1]) if inside[0][1] > 4 else None
    (k0, l0), (k1, l1) = inside[0], inside[-1]
    if l1 - l0 < 4:
        return None
    return (k1 - k0) / (l1 - l0)


def classify(tab, t, nb):
    """One coordinate's table {(base, log2 M): L}.  low: 'closed' (a modulus of at most 64 bits keeps the whole
    window), a rate in bits per event, or 'none' (no modulus helps).  top: 'stable' (a relative change of about 2^-57
    keeps the window, for a base that keeps the low digits), or a rate in bits per event."""
    low_sizes = [k for k in LOW if (BASES[0], k) in tab]
    low = "none"
    cands = []
    for b in BASES:
        if any(tab[(b, k)] >= t for k in low_sizes if k <= 64):
            low = "closed"
            break
        r = rate(tab, b, low_sizes, t)
        if r is not None and r > 0:
            cands.append(r)
    if low != "closed" and cands:
        low = round(min(cands), 3)
    top_sizes = [nb - r for r in REL if (BASES[0], nb - r) in tab]
    top = "stable"
    if top_sizes:
        b = max(BASES, key=lambda b: sum(tab[(b, k)] for k in top_sizes))     # the base that keeps the low digits
        if tab[(b, max(top_sizes))] < t:
            r = rate(tab, b, top_sizes, t, key=lambda k: nb - k)
            top = round(r, 3) if r else "stable"
    return {"low": low, "top": top}


def _e1(s):          # holdouts/1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE/py/macro.py, mstep
    k, m = s
    if m >= 4 or (m == 3 and k % 2 == 0):
        return ((3 * (k // 2) + 3, m - 2), "e") if k % 2 == 0 else ((3 * (k // 2) + 5, m - 3), "o")
    if m == 3:
        return (3 * (k // 2) + 4, 1), "3"
    if m == 2:
        return ((2, 3 * k + 5), "new") if k % 2 == 0 else (None, "H")
    if m == 1:
        if k % 2 == 1:
            return (2, 3 * k + 3), "new"
        raise Stuck("runs right forever")
    if k % 2 == 0:
        return (2, 3 * k), "new"
    raise Stuck("runs right forever")


def _e2(s):          # holdouts/1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC/py/macro.py, mstep
    n, m = s
    if m >= 2:
        return ((3 * n // 2 + 4, m - 1), "0") if n % 4 == 0 else (((3 * n + 10) // 2, m - 2), "2")
    if m == 1:
        return ((3 * n // 2 + 4, 0), "0") if n % 4 == 0 else ((4, 3 * n // 2 + 6), "new")
    return ((4, 3 * n // 2 + 5), "new") if n % 4 == 0 else (None, "H")


def _d31(s):         # holdouts/1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA/py/orbitfast.py: f(10a + d) = 31a + K[d//2]
    x, z = s
    return (31 * (x // 10) + (15, 27, 47, 35, 36)[x % 10 // 2], z), "0123456789"[int(x % 10)]


def extras():
    """Coin machines with no module in tools/sweep/maps: their maps as the holdout folders state them.  The two
    countdown maps start inside a long epoch (m = 10^1200 stands in for the real count), where the screen can see
    what an epoch's end will read."""
    out = []
    for name, start, step, kind in (
            ("1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE", (2, 10 ** 1200), _e1, "parity-3/2"),
            ("1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC", (4, 10 ** 1200), _e2, "parity-3/2"),
            ("1RB1LC_1RC0RF_1RD0LB_1RE0LD_1LF---_0RA1LA", (22, 0), _d31, "base-31/10")):
        t = _Toy(name, start, step)
        t.KIND, t.SLUG = kind, "extra"
        out.append(t)
    return out


class _Toy:
    """A synthetic map for the self-test: step(s) -> (s2, label)."""

    def __init__(self, name, start, step):
        self.MACHINE, self.SLUG, self.KIND, self.START, self.VARS, self.step = name, name, "toy", start, ("x", "y"), step


def selftest():
    """Maps whose answer is known.  The screen must call the first two followable and name the right digits and
    the right rate for the others."""
    def thr(s):                       # d -> 3d + 1, minus the level length 10*2^i when it passes it
        d, i = s
        d = 3 * d + 1
        if d >= 10 << i:
            return (d - (10 << i), i + 1), "up"
        return (d, i), "in"
    toys = [
        (_Toy("x -> 5x + 2", (1, 0), lambda s: ((5 * s[0] + 2, 0), "d")), "followable", None, None),
        (_Toy("x -> 3x + 1 or 3x + 5 by x mod 4", (1, 0),
              lambda s: ((3 * s[0] + (1 if s[0] % 4 < 2 else 5), 0), "ab"[s[0] % 4 < 2])), "followable", None, None),
        (_Toy("x -> floor(3x/2), label = parity", (7, 0), lambda s: ((3 * s[0] // 2, 0), "eo"[s[0] % 2])),
         "not followable", 1.0, 0.0),
        (_Toy("x -> floor(4x/3) + 2", (7, 0), lambda s: ((4 * s[0] // 3 + 2, 0), "t")),
         "not followable", math.log2(3), 0.0),
        (_Toy("tripling against thresholds 10*2^i", (1, 0), thr), "not followable", 0.0, math.log2(3) - 2 / 3),
    ]
    ok = True
    for m, want, low, top in toys:
        r = screen(m)
        good = r["verdict"] == want
        if low is not None:
            good = good and abs(r["low_rate"] - low) < 0.06 and abs(r["top_rate"] - top) < 0.12
        ok = ok and good
        print(f"{'ok  ' if good else 'FAIL'} {m.MACHINE}: {r['verdict']}, low {r.get('low_rate')}, "
              f"leading {r.get('top_rate')}, growth {r.get('growth')}")
    print("self-test passed" if ok else "self-test FAILED")
    return 0 if ok else 1


def main(argv):
    if argv[:1] == ["--selftest"]:
        return selftest()
    out = None
    if "--json" in argv:
        i = argv.index("--json")
        out = argv[i + 1]
        argv = argv[:i] + argv[i + 2:]
    slugs = argv or (engine.slugs() + extras())
    rows = []
    for slug in slugs:
        r = screen(slug, verbose=bool(argv))
        rows.append(r)
        g = r.get("growth")
        if r["verdict"] == "small":
            extra = "the numbers stay small: nothing to skip"
        else:
            if r["verdict"] == "slow":
                extra0 = f"{r['bits']} bits after {r['warm_events']:,} events: the exact run is cheap; "
            else:
                extra0 = ""
            lo = "closed" if r["low_rate"] == 0 else ("no modulus helps (%s)" % r["low_by"] if r["low_rate"] == math.inf
                                                      else "%.3g bits/event (%s)" % (r["low_rate"], r["low_by"]))
            hi = "stable" if r["top_rate"] == 0 else "%.3g bits/event (%s)" % (r["top_rate"], r["top_by"])
            extra = extra0 + f"low digits: {lo}; leading digits: {hi}"
        print(f"{r['machine']}  {r['kind']:<16} bits={r['bits']:<6} growth={('%.3f' % g) if g is not None else '-':<6}"
              f" {r['verdict']:<14} {extra}", flush=True)
    if out:
        with open(out, "w") as f:
            for r in rows:             # "none": no modulus helps (strict JSON has no infinity)
                if r.get("low_rate") == math.inf:
                    r["low_rate"] = "none"
            json.dump(rows, f, indent=1)
            f.write("\n")


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
