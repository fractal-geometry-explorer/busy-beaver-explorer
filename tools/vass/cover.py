"""Forward runs and backward coverability on a counter system (modes, natural-number counters, edges with box
guards and affine updates; see visitsys.Edge).

`backward(edges, targets, ...)` computes the set of configurations that can reach a target, as a list of boxes per
mode, by repeated preimages with subsumption: the classical backward coverability algorithm. It is exact, and
always terminates, on the vector-addition fragment (every update is `counter := counter + c` or a copy of one
counter, guards are lower bounds, the target is upward closed). Outside that fragment three things can happen and
each is reported:
- a preimage is over-approximated (an update that mixes counters, a negative or fractional coefficient, a residue
  guard): `exact` is False;
- the boxes keep growing (targets that are not upward closed, such as "counter = 0"): after `widen_after`
  preimages along one branch through the same mode a bound that still moves is dropped (interval widening);
- the box budget runs out: the result is 'unknown'.
The computed set always contains every configuration that can reach a target, so "the start is not in it" is a
proof (about the counter system) that no target is reachable. "The start is in it" is a proof only when nothing
was approximated; otherwise the forward run decides.
"""
from fractions import Fraction

INF = float("inf")
DOORS = ("GAP", "PEEK", "HALT", "LIMIT")


def _ceil(x):
    return -((-x.numerator) // x.denominator)


def _floor(x):
    return x.numerator // x.denominator


def edge_exact(e):
    if e.res:
        return False
    if e.A is None:
        return True
    for row in e.A:
        nz = [a for a in row if a != 0]
        if len(nz) > 1 or any(a.denominator != 1 or a < 0 for a in nz):
            return False
    return True


def pre(e, lo2, hi2):
    """A box that contains {v in guard(e) : A v + b in [lo2, hi2]}; exactly that set when edge_exact(e).
    Returns (lo, hi) or None when empty."""
    lo, hi = list(e.lo), list(e.hi)
    multi = []
    for row, c, L, H in zip(e.A, e.b, lo2, hi2):
        nz = [i for i, a in enumerate(row) if a != 0]
        if not nz:
            if not (L <= c <= H):
                return None
        elif len(nz) == 1 and row[nz[0]] > 0:
            i = nz[0]
            a = row[i]
            lo[i] = max(lo[i], _ceil((Fraction(L) - c) / a))
            if H != INF:
                hi[i] = min(hi[i], _floor((Fraction(H) - c) / a))
        else:
            multi.append((row, c, L, H, nz))
    for _ in range(2):
        for row, c, L, H, nz in multi:
            for i in nz:
                smin = smax = Fraction(0)
                for j in nz:
                    if j == i:
                        continue
                    a = row[j]
                    lo_j, hi_j = lo[j], hi[j]
                    if a > 0:
                        smin += a * lo_j
                        smax = INF if (smax == INF or hi_j == INF) else smax + a * hi_j
                    else:
                        smax = smax if smax == INF else smax + a * lo_j
                        smin = -INF if (smin == -INF or hi_j == INF) else smin + a * hi_j
                a = row[i]
                # L - c - smax <= a v_i <= H - c - smin
                low = None if smax == INF else Fraction(L) - c - smax
                high = None if (H == INF or smin == -INF) else Fraction(H) - c - smin
                if a > 0:
                    if low is not None:
                        lo[i] = max(lo[i], _ceil(low / a))
                    if high is not None:
                        hi[i] = min(hi[i], _floor(high / a))
                else:
                    if high is not None:
                        lo[i] = max(lo[i], _ceil(high / a))
                    if low is not None:
                        hi[i] = min(hi[i], _floor(low / a))
    for l, h in zip(lo, hi):
        if l > h:
            return None
    return lo, hi


def _inside(lo, hi, lo2, hi2):
    return all(a >= c and b <= d for a, b, c, d in zip(lo, hi, lo2, hi2))


def backward(edges, targets, init=None, max_boxes=20000, widen_after=None, seconds=None):
    """targets: list of (mode, lo, hi). init: (mode, v) or None.
    Returns dict(status, boxes, exact, widened, path): status is 'unreachable' (fixpoint, init outside), 'in-set'
    (init inside a box; `path` is the list of edges from init towards the target that produced it), 'closed' (no
    init given) or 'unknown' (box or time budget)."""
    import time
    deadline = None if seconds is None else time.time() + seconds
    into = {}
    for e in edges:
        if isinstance(e.dst, int):
            into.setdefault(e.dst, []).append(e)
    boxes = {}   # mode -> list of entries
    work = []
    exact = True
    widened = False

    def add(mode, lo, hi, parent, via):
        nonlocal widened
        cur = boxes.setdefault(mode, [])
        if widen_after is not None and parent is not None:
            anc, depth = parent, 0
            last = None
            while anc is not None:
                if anc["mode"] == mode:
                    depth += 1
                    if last is None:
                        last = anc
                anc = anc["parent"]
            if depth >= widen_after and last is not None:
                lo = [p if n >= p else 0 for n, p in zip(lo, last["lo"])]
                hi = [p if n <= p else INF for n, p in zip(hi, last["hi"])]
                widened = True
        for b in cur:
            if _inside(lo, hi, b["lo"], b["hi"]):
                return None
        ent = {"mode": mode, "lo": lo, "hi": hi, "parent": parent, "via": via}
        cur.append(ent)
        work.append(ent)
        return ent

    def hit(ent):
        return init is not None and ent["mode"] == init[0] and \
            all(l <= x <= h for l, x, h in zip(ent["lo"], init[1], ent["hi"]))

    def path_of(ent):
        p = []
        while ent is not None and ent["via"] is not None:
            p.append(ent["via"])
            ent = ent["parent"]
        return p

    total = 0
    for mode, lo, hi in targets:
        ent = add(mode, list(lo), list(hi), None, None)
        if ent is not None:
            total += 1
            if hit(ent):
                return {"status": "in-set", "boxes": boxes, "exact": exact, "widened": widened, "path": []}
    i = 0
    while i < len(work):
        ent = work[i]
        i += 1
        for e in into.get(ent["mode"], ()):
            p = pre(e, ent["lo"], ent["hi"])
            if p is None:
                continue
            if not edge_exact(e):
                exact = False
            new = add(e.src, p[0], p[1], ent, e)
            if new is None:
                continue
            total += 1
            if hit(new):
                return {"status": "in-set", "boxes": boxes, "exact": exact and not widened, "widened": widened,
                        "path": path_of(new)}
            if total > max_boxes or (deadline is not None and time.time() > deadline):
                return {"status": "unknown", "boxes": boxes, "exact": exact, "widened": widened, "path": None}
    return {"status": "unreachable" if init is not None else "closed", "boxes": boxes,
            "exact": exact and not widened, "widened": widened, "path": None}


def check_fixpoint(edges, boxes, targets):
    """Independent re-check of a backward result: every target is inside a box, and the preimage of every box
    through every edge is inside one box. Returns True or a description of the first failure."""
    for mode, lo, hi in targets:
        if not any(_inside(lo, hi, b["lo"], b["hi"]) for b in boxes.get(mode, ())):
            return "target not covered in mode %s" % mode
    for e in edges:
        if not isinstance(e.dst, int):
            continue
        for b in boxes.get(e.dst, ()):
            p = pre(e, b["lo"], b["hi"])
            if p is None:
                continue
            if not any(_inside(p[0], p[1], c["lo"], c["hi"]) for c in boxes.get(e.src, ())):
                return "preimage through an edge of mode %s is not covered" % e.src
    return True


def door_targets(edges, kinds):
    return [(e.src, e.lo, e.hi) for e in edges if e.dst in kinds]


# ----------------------------------------------------------------------------------------------- forward


def _edge_at(by_src, mode, v):
    for e in by_src.get(mode, ()):
        if e.holds(v):
            return e
    return None


def forward(edges, mode, v, max_rules=1_000_000, accel=True, max_period=6):
    """Runs the counter system. Returns dict(status, mode, v, rules, door, jumps): status is 'door' (the edge
    `door` leads out), 'stuck' (no edge matches: a hole in the table), 'error' (an update left the naturals) or
    'limit'. `rules` counts rule applications including the accelerated ones. With accel, a cycle of up to
    max_period edges whose composition is a translation is applied as many times as its guards allow at once."""
    by_src = {}
    for e in edges:
        by_src.setdefault(e.src, []).append(e)
    v = list(v)
    n = 0
    steps_done = 0
    jumps = 0
    hist = []
    while steps_done < max_rules:
        e = _edge_at(by_src, mode, v)
        if e is None:
            return {"status": "stuck", "mode": mode, "v": v, "rules": n, "door": None, "jumps": jumps}
        if not isinstance(e.dst, int):
            return {"status": "door", "mode": mode, "v": v, "rules": n, "door": e, "jumps": jumps}
        try:
            v = e.apply(v)
        except ValueError:
            return {"status": "error", "mode": mode, "v": v, "rules": n, "door": e, "jumps": jumps}
        mode = e.dst
        n += 1
        steps_done += 1
        hist.append(e)
        if accel and len(hist) >= 2 * max_period:
            for p in range(1, max_period + 1):
                if hist[-p:] == hist[-2 * p:-p]:
                    k = _jump(hist[-p:], mode, v)
                    if k > 0:
                        cyc = hist[-p:]
                        d = _delta(cyc, v)
                        v = [x + k * dx for x, dx in zip(v, d)]
                        n += k * p
                        jumps += 1
                        hist = []
                    break
            if len(hist) > 4 * max_period:
                del hist[:-2 * max_period]
    return {"status": "limit", "mode": mode, "v": v, "rules": n, "door": None, "jumps": jumps}


def _compose_is_translation(cyc):
    m = len(cyc[0].lo)
    M = [[Fraction(int(i == j)) for j in range(m)] for i in range(m)]
    for e in cyc:
        if e.res:
            return False
        M = [[sum(e.A[i][k] * M[k][j] for k in range(len(M))) for j in range(m)] for i in range(len(e.A))]
    return len(M) == m and all(M[i][j] == int(i == j) for i in range(m) for j in range(m))


def _delta(cyc, v):
    w = list(v)
    for e in cyc:
        w = e.apply(w)
    return [a - b for a, b in zip(w, v)]


def _jump(cyc, mode, v):
    """How many whole periods of `cyc` can be applied from (mode, v) for sure (0 if none or not a translation)."""
    if cyc[0].src != mode or not _compose_is_translation(cyc):
        return 0
    d = _delta(cyc, v)
    # stage vectors for k = 0 and k = 1
    s0, s1 = [list(v)], [[x + dx for x, dx in zip(v, d)]]
    for e in cyc[:-1]:
        if not e.holds(s0[-1]) or not e.holds(s1[-1]):
            return 0
        s0.append(e.apply(s0[-1]))
        s1.append(e.apply(s1[-1]))
    best = None
    for e, a, b in zip(cyc, s0, s1):
        for l, h, x, y in zip(e.lo, e.hi, a, b):
            dx = y - x
            if not (l <= x <= h):
                return 0
            if dx > 0 and h != INF:
                k = (int(h) - x) // dx
            elif dx < 0:
                k = (x - l) // (-dx)
            else:
                continue
            best = k if best is None else min(best, k)
    if best is None:
        return 0  # nothing bounds the cycle: it runs forever; the caller sees the limit
    return max(0, best)  # periods 0..best all satisfy the guards; jump `best` periods


def unbounded_cycle(edges, mode, v, max_rules=100_000, max_period=6):
    """Runs forward and reports a translation cycle that no guard ever stops (a proof, about the counter system,
    that it runs forever from here). Returns (rules_before, [edges]) or None."""
    try:
        return _unbounded_cycle(edges, mode, v, max_rules, max_period)
    except ValueError:   # an update left the naturals: the table is wrong there, nothing is claimed
        return None


def _unbounded_cycle(edges, mode, v, max_rules, max_period):
    by_src = {}
    for e in edges:
        by_src.setdefault(e.src, []).append(e)
    v = list(v)
    hist = []
    n = 0
    while n < max_rules:
        e = _edge_at(by_src, mode, v)
        if e is None or not isinstance(e.dst, int):
            return None
        v = e.apply(v)
        mode = e.dst
        n += 1
        hist.append(e)
        for p in range(1, max_period + 1):
            if len(hist) >= 2 * p and hist[-p:] == hist[-2 * p:-p] and _compose_is_translation(hist[-p:]):
                cyc = hist[-p:]
                d = _delta(cyc, v)
                w0, w1 = list(v), [x + dx for x, dx in zip(v, d)]
                ok = True
                for e2 in cyc:
                    if not e2.holds(w0) or not e2.holds(w1):
                        ok = False
                        break
                    for l, h, x, y in zip(e2.lo, e2.hi, w0, w1):
                        if (y > x and h != INF) or y < x:
                            ok = False
                    w0, w1 = e2.apply(w0), e2.apply(w1)
                if ok:
                    return n, cyc
                k = _jump(cyc, mode, v)
                if k > 0:
                    v = [x + k * dx for x, dx in zip(v, d)]
                    hist = []
                break
    return None
