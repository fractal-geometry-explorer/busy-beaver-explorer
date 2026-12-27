"""synthesize(P): find an inductive invariant of a counter program that excludes its bad regions.

    1. Run the program (random choices where it is nondeterministic). A run that reaches a bad region is a real
       counterexample and is returned as such.
    2. Candidate atoms: unit directions, the linear terms of the guards and bad regions, residues of the
       variables for the moduli the program mentions, and a class split on the residue tests it mentions.
    3. Fixpoint (engine.py) from the tightest candidate invariant on the run.
    4. If a bad state is still inside: look for K new linear atoms, with one constant per class, that are
       inductive together with the fixpoint and exclude the bad regions (farkas.py, Farkas' lemma inside Z3,
       K and the coefficient bound B growing). The atoms go back into the engine with their constants.

A returned invariant has passed `engine.check` (fresh solvers on plain formulas). It is a Z3 result until the
generated Lean file (`lean.py`, one `omega` per implication) has been compiled.
"""
import time

import z3

from .engine import Engine, check, norm_dir, dir_str
from . import farkas


# ---- reading candidate atoms off the program ----------------------------------------------------------------
def linear(e):
    """{name: coeff, 1: const} for a linear Z3 integer term, or None."""
    k = e.decl().kind()
    if z3.is_int_value(e):
        return {1: e.as_long()}
    if k == z3.Z3_OP_UNINTERPRETED and not e.children():
        return {e.decl().name(): 1}
    ch = [linear(c) for c in e.children()]
    if any(c is None for c in ch):
        return None

    def add(a, b, s=1):
        r = dict(a)
        for x, c in b.items():
            r[x] = r.get(x, 0) + s * c
        return r
    if k == z3.Z3_OP_ADD:
        r = {}
        for c in ch:
            r = add(r, c)
        return r
    if k == z3.Z3_OP_SUB:
        r = ch[0]
        for c in ch[1:]:
            r = add(r, c, -1)
        return r
    if k == z3.Z3_OP_UMINUS:
        return {x: -c for x, c in ch[0].items()}
    if k == z3.Z3_OP_MUL and len(ch) == 2:
        for a, b in (ch, ch[::-1]):
            if set(a) <= {1}:
                return {x: a.get(1, 0) * c for x, c in b.items()}
    return None


def harvest(P):
    """(directions, residue terms) mentioned by guards and bad regions. A residue term is (direction, modulus)."""
    dirs, rts, caps = [], [], {}
    vs = set(P.vars)

    def walk(e):
        k = e.decl().kind()
        if k in (z3.Z3_OP_LE, z3.Z3_OP_GE, z3.Z3_OP_LT, z3.Z3_OP_GT, z3.Z3_OP_EQ, z3.Z3_OP_DISTINCT) \
                and z3.is_int(e.arg(0)):
            a, b = linear(e.arg(0)), linear(e.arg(1))
            if a is not None and b is not None:
                d = {x: a.get(x, 0) - b.get(x, 0) for x in set(a) | set(b) if x != 1}
                d = {x: c for x, c in d.items() if c}
                if d and set(d) <= vs:
                    dirs.append(d)
                    dirs.append({x: -c for x, c in d.items()})
                    if len(d) == 1 and abs(list(d.values())[0]) == 1:      # variable compared with a constant
                        (x, c), = d.items()
                        const = (b.get(1, 0) - a.get(1, 0)) * c
                        caps.setdefault(x, set()).add(const)
        if k == z3.Z3_OP_MOD and z3.is_int_value(e.arg(1)):
            a = linear(e.arg(0))
            if a is not None:
                d = {x: c for x, c in a.items() if x != 1 and c}
                if d and set(d) <= vs:
                    rts.append((d, e.arg(1).as_long()))
        for c in e.children():
            walk(c)
    for t in P.trans:
        walk(t.guard)
    for _n, _l, c in P.bads:
        walk(c)
    def uniq(xs, f):
        seen, out = set(), []
        for x in xs:
            if f(x) not in seen:
                seen.add(f(x))
                out.append(x)
        return out
    return uniq(dirs, norm_dir), uniq(rts, lambda r: (norm_dir(r[0]), r[1])), caps


def settled(d, pts, frac=0.6):
    """The minimum of d over the run is already reached in its first `frac` part (so d looks bounded below)."""
    if len(pts) < 20:
        return True
    vals = [sum(c * p[v] for v, c in d.items()) for p in pts]
    cut = int(len(vals) * frac)
    return min(vals[:cut]) <= min(vals[cut:])


class Result:
    def __init__(self, status, **kw):
        self.status = status
        self.__dict__.update(kw)

    def __repr__(self):
        return "<smtinv %s>" % self.status


def synthesize(P, key="auto", rterms="auto", dirs=(), mods=(), steps=2000, seeds=3, Kmax=2, Bmax=3, mus=(0, 1),
               time_limit=300, widen=6, max_classes=4096, cap=6, fixed=None, samples=None, verbose=True):
    """See the module text. key: list of (direction, modulus) or (direction, "cap", T), or "auto"; rterms: list
    of (direction, modulus), or "auto"; dirs: extra directions; fixed: {var: coefficient} pinned in new atoms.
    samples: recorded states [(loc, {var: value})] to use instead of (or, with steps > 0, besides) runs. For a
    program without rules the result is a *candidate*: the tightest statement of this shape that holds on the
    samples and excludes the bad regions, which is what a proof would have to establish.

    Result.status: 'invariant' (inductive, excludes bad, re-checked), 'bad-reachable' (a run hit a bad region:
    Result.event), 'candidate' (no rules), 'none' (Result.bad_inside lists bad states the best invariant found
    still contains, Result.inv is that invariant)."""
    t0 = time.time()
    say = print if verbose else (lambda *a, **k: None)
    # 1. runs
    given = list(samples or [])
    samples, by_loc = [], {l: [] for l in P.locs}
    for loc, pt in given:
        samples.append((loc, pt))
        by_loc[loc].append(pt)
    for sd in range(seeds if (steps and P.trans) else 0):
        run, ev = P.run(steps, seed=sd)
        if ev and ev[0] == "bad":
            return Result("bad-reachable", event=ev, run=run)
        for loc, pt in run:
            samples.append((loc, pt))
            by_loc[loc].append(pt)
    say("  %d sample states (%d recorded, the rest from %d runs)" % (len(samples), len(given), seeds))
    # 2. candidates
    hd, hr, caps = harvest(P)
    if rterms == "auto":
        ms = sorted({m for _d, m in hr} | set(mods))
        rterms = list(hr) + [({v: 1}, m) for v in P.vars for m in ms if ({v: 1}, m) not in hr]
    if key == "auto":
        key, n = [], 1
        for d, m in hr:
            if n * m <= max_classes:
                key.append((d, m))
                n *= m
        for x in P.vars:                 # small values the program tests: their own classes
            cs = [c for c in caps.get(x, ()) if 0 <= c <= cap]
            if cs and n * (max(cs) + 3) <= max_classes:
                key.append(({x: 1}, "cap", max(cs) + 1))
                n *= max(cs) + 3
    base = [{v: s} for v in P.vars for s in (1, -1)] + hd + list(dirs)
    base = [d for d in base if any(settled(d, by_loc[l]) for l in P.locs if by_loc[l])]
    say("  %d base directions, %d residue terms, key %s" % (
        len(base), len(rterms), [(dir_str(it[0]),) + tuple(it[1:]) for it in key]))
    def finish(E, learned, rnd):
        I = E.inv
        formulas = {l: I.formula(l, P.X) for l in P.locs}
        ok, fails = check(P, formulas, quiet=not verbose, samples=samples)
        return Result(("invariant" if P.trans else "candidate") if ok else "check-failed", inv=I, formulas=formulas, learned=learned,
                      fails=fails, seconds=time.time() - t0, engine=E, samples=samples)

    E = Engine(P, base, rterms, key, widen=widen)
    E.seed(samples)
    try:
        I = E.fixpoint(deadline=t0 + time_limit)
    except TimeoutError:
        say("  time limit in the fixpoint (%d classes so far)" % sum(len(c) for c in E.inv.cls.values()))
        return Result("none", engine=E, inv=None, bad_inside=[], why="time limit in the fixpoint",
                      seconds=time.time() - t0, samples=samples)
    bs = E.bad_states(limit=2)
    say("  fixpoint: %d directions, %d atoms, %d classes, %d bad states inside, %.1f s" % (
        len(I.dirs), I.size(), sum(len(c) for c in I.cls.values()), len(bs), time.time() - t0))
    if not bs:
        return finish(E, [], 0)
    got, kb = farkas.search(P, I, samples, Kmax, Bmax, mus, fixed, say=say,
                            time_limit=max(5, time_limit - (time.time() - t0)))
    if not got:
        say("  no new atoms close the gap: %s (%.1f s)" % (kb, time.time() - t0))
        return Result("none", engine=E, inv=I, bad_inside=bs, why=kb, seconds=time.time() - t0, samples=samples)
    say("  farkas (K, B) = %s: %s" % (kb, ";  ".join(dir_str(d) for d, _ in got)))
    E2 = Engine(P, I.dirs + [d for d, _ in got], rterms, key, widen=widen)
    E2.seed(samples)
    n0 = len(I.dirs)
    assert len(E2.inv.dirs) == n0 + len(got), "a learned direction repeats a base direction"
    for j, (d, cs) in enumerate(got):            # start the new atoms at the constants Farkas found
        for (loc, k), c0 in cs.items():
            if k in E2.inv.cls[loc]:
                E2.inv.cls[loc][k][n0 + j] = max(E2.inv.cls[loc][k][n0 + j], c0)
    E2.learned_consts = got
    try:
        I2 = E2.fixpoint(deadline=t0 + 2 * time_limit)
    except TimeoutError:
        return Result("none", engine=E, inv=I, bad_inside=bs, learned=got, seconds=time.time() - t0,
                      why="time limit in the fixpoint with the new atoms", samples=samples)
    bs = E2.bad_states(limit=2)
    say("  fixpoint with the new atoms: %d atoms, %d bad states inside, %.1f s" % (
        I2.size(), len(bs), time.time() - t0))
    if bs:
        return Result("none", engine=E2, inv=I2, bad_inside=bs, learned=got, seconds=time.time() - t0,
                      why="the new atoms did not survive the fixpoint", samples=samples)
    return finish(E2, got, 1)
