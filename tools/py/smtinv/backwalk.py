"""Backward walk from the bad regions of a counter program, inside an inductive invariant.

    from smtinv.backwalk import backwalk
    b = backwalk(P, inv, depth=30)        # inv: Result.inv of synthesize, a {loc: Z3 formula}, or None
    b.status                              # 'closed', 'start-inside', 'open' (depth, width or time limit reached)

Layer 0 is each bad region cut down to the invariant. The next layer holds, for every rule into a region R, the
states of the invariant that the rule sends into R (guard and R with the update substituted; no quantifier, so
rules with fresh inputs are refused), minus the states of all earlier regions. If a layer is empty, the regions
found are ALL states of the invariant that can reach a bad state. If moreover no start state is in them, the
program never reaches a bad region ('closed'): non-halting by an invariant together with a finite backward set,
which neither has to be of the template shape. This is more than k-induction with the same invariant.

If it stays open, `b.layers` still sharpens the question: when layer j has one region, every bad run passes
through it (`b.narrow()`). That is how lean/Ten.lean of 1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD was made.
"""
import time

import z3


class Region:
    def __init__(self, loc, cond, path, bad):
        self.loc, self.cond, self.path, self.bad = loc, cond, path, bad   # path: rule names from here to the bad state

    def __repr__(self):
        return "%s: %s -> %s" % (self.loc, " ".join(self.path) or "-", self.bad)


class Back:
    def __init__(self, status, layers, why, seconds):
        self.status, self.layers, self.why, self.seconds = status, layers, why, seconds

    def widths(self):
        return [len(l) for l in self.layers]

    def narrow(self):
        """The deepest layer with exactly one region, or None. Every run to a bad state that is longer than that
        many steps passes through it."""
        js = [j for j, l in enumerate(self.layers) if len(l) == 1]
        return js[-1] if js else None

    def __repr__(self):
        return "Back(%s, widths %s, %s, %.1f s)" % (self.status, self.widths(), self.why, self.seconds)


def _simp(c):
    try:
        r = z3.Then("simplify", "propagate-ineqs", "ctx-simplify")(c)
        return z3.simplify(r.as_expr())
    except z3.Z3Exception:
        return z3.simplify(c)


def backwalk(P, inv=None, depth=30, width=64, time_limit=60, timeout=4000):
    t0 = time.time()
    assert not any(t.inputs for t in P.trans), "rules with fresh inputs are not supported"
    I = {}
    for l in P.locs:
        f = z3.BoolVal(True) if inv is None else (inv[l] if isinstance(inv, dict) else inv.formula(l, P.X))
        I[l] = z3.And(f, *P.assumed(l))

    def sat(*fs):
        s = z3.Solver()
        s.set("timeout", timeout)
        s.add(*fs)
        return s.check()

    seen, layers, why, unknown = {l: [] for l in P.locs}, [], "", 0
    cand = [Region(loc, c, [], name) for name, loc, c in P.bads]
    status = "open"
    while True:
        layer = []
        for r in cand:
            if time.time() - t0 > time_limit:
                why = "time limit"
                break
            new = z3.And(r.cond, *[z3.Not(c) for c in seen[r.loc]])
            a = sat(I[r.loc], new)
            if a == z3.unsat:
                continue
            unknown += a == z3.unknown          # an unknown region is kept: that is the safe side
            r.cond = _simp(r.cond)
            seen[r.loc].append(r.cond)
            layer.append(r)
        if why:
            break
        if not layer:
            status = "closed"
            break
        layers.append(layer)
        for loc, _pt, c in P.inits:
            if any(r.loc == loc and sat(c, r.cond) != z3.unsat for r in layer):
                status, why = "start-inside", "layer %d" % (len(layers) - 1)
        if status == "start-inside":
            break
        if len(layers) > depth or len(layer) > width:
            why = "depth limit" if len(layers) > depth else "width limit"
            break
        cand = []
        for r in layer:
            for t in P.trans:
                if t.dst == r.loc:
                    sub = [(P.X[v], e if z3.is_expr(e) else z3.IntVal(e)) for v, e in t.update.items()]
                    cand.append(Region(t.src, z3.And(t.guard, z3.substitute(r.cond, *sub)), [t.name] + r.path, r.bad))
    if unknown:
        why = (why + "; " if why else "") + "%d solver timeouts, regions kept" % unknown
    return Back(status, layers, why, time.time() - t0)


def recheck(P, inv, b):
    """Independent check of a 'closed' result: K = invariant minus the regions holds at the start, excludes the bad
    regions and is kept by every rule. Returns the list of failures (empty: proved)."""
    K = {}
    for l in P.locs:
        f = z3.BoolVal(True) if inv is None else (inv[l] if isinstance(inv, dict) else inv.formula(l, P.X))
        K[l] = z3.And(f, *[z3.Not(r.cond) for y in b.layers for r in y if r.loc == l])
    fails = []

    def unsat(tag, *fs):
        s = z3.Solver()
        s.set("timeout", 60000)
        s.add(*fs)
        if s.check() != z3.unsat:
            fails.append(tag)

    for loc, _pt, c in P.inits:
        unsat("start " + loc, c, z3.Not(K[loc]))
    for name, loc, c in P.bads:
        unsat("bad " + name, K[loc], c, *P.assumed(loc))
    for t in P.trans:
        sub = [(P.X[v], e if z3.is_expr(e) else z3.IntVal(e)) for v, e in t.update.items()]
        unsat("rule " + t.name, K[t.src], t.guard, *P.assumed(t.src), z3.Not(z3.substitute(K[t.dst], *sub)))
    return fails
