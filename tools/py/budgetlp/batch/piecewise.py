"""Piecewise and k-step potentials for the batch (follow-up to item 16 on the closest machines).

`refine(shapes, rules)` turns every rule into a control of its own: the piece "state x is about to take rule
i". A piece has its own copies of the counters, so budgetlp gives it its own slopes, and a transition from
piece i to piece j carries both guards (guard_i at x, guard_j at the next state). The potential found is then
piecewise linear with one piece per rule; refining twice gives one piece per pair of consecutive rules, which
is what a two-step induction needs.

usage (from tools/py):
  python3 -m budgetlp.batch.piecewise MACHINE_PREFIX [--depth 1] [--mods 1,2,3] [--time-limit 600] [--out DIR]
"""
import argparse
import json
import os
import time
from math import gcd

from ..lin import Lin, ONE
from ..rules import synthesize, verify
from . import run as R
from .symexec import Rule, extract, make_feasible


def rename(e, m):
    if not isinstance(e, Lin):
        return e
    out = Lin.const(e[ONE])
    for v in e.vars():
        out = out + Lin.var(m[v]) * e[v]
    return out


def refine(shapes, rules):
    """One piece per rule. Returns (shapes', rules', piece_know) where piece_know[shape'] is the residue
    knowledge every state of the piece satisfies."""
    from ..lin import Cons
    nshapes, nrules, pk = {}, [], {}
    names = {}
    for i, r in enumerate(rules):
        s = "%s#%d" % (r.src, i)
        m = {v: "%s#%d.%s" % (r.src, i, v.split(".", 1)[1]) for v in r.vars}
        nshapes[s] = [m[v] for v in r.vars]
        names[i] = (s, m)
        pk[s] = {m[v]: k for v, k in r.know.items()}
    by_src = {}
    for j, r in enumerate(rules):
        by_src.setdefault(r.src, []).append(j)
    for i, r in enumerate(rules):
        s, m = names[i]
        cons_i = [Cons(rename(c.e, m), c.sense) for c in r.cons]
        know_i = {m[v]: k for v, k in r.know.items()}
        if r.kind == "bad":
            nrules.append(Rule(s, nshapes[s], cons_i, know_i, "bad", label=r.label))
            continue
        feas = make_feasible(set(nshapes[s]))
        upd = [rename(Lin.lift(u), m) for u in r.upd]
        for j in by_src.get(r.dst, []):
            rj = rules[j]
            sj, mj = names[j]
            sub = dict(zip(rj.vars, upd))
            cons = list(cons_i) + [Cons(c.e.subst(sub), c.sense) for c in rj.cons]
            if not feas(cons, know_i):
                continue
            nrules.append(Rule(s, nshapes[s], cons, know_i, "ok", dst=sj, upd=upd))
    return nshapes, nrules, pk


def build(shapes, rules, pk, N):
    """As run.build_system, minus the instances that land in a residue class the target piece never has."""
    S, bads = R.build_system(shapes, rules, N)
    if N > 1:
        keep = []
        for br in S.rules:
            name, res = br.dst.split("[")
            res = [int(x) for x in res.rstrip("]").split(",")] if res.rstrip("]") else []
            ok = True
            for v, x in zip(shapes[name], res):
                m, r = pk.get(name, {}).get(v, (1, 0))
                g = gcd(m, N)
                if x % g != r % g:
                    ok = False
            if ok:
                keep.append(br)
        S.rules = keep
    return S, bads


def piece_of(rules, shapes, lab, leaves):
    """The piece (refined shape) of a concrete state: the rule that applies."""
    env = dict(zip(shapes[lab], leaves))
    for i, r in enumerate(rules):
        if r.src == lab and R.rule_applies(r, env):
            return i
    return None


def search(spec, depth, mods, time_limit, steps=400, log=print):
    M = R.load_module(spec["m"], spec.get("file"))
    shapes, sty, rules = extract(M, spec["entry"])
    orbit, end, _ = R.concrete_orbit(M, spec, steps)
    levels = [(shapes, rules, {})]
    for _ in range(depth):
        levels.append(refine(levels[-1][0], levels[-1][1]))
    shp, rls, pk = levels[-1]
    # the piece of an orbit state: follow the rule applied at each level
    def locate(k):
        lab, leaves = orbit[k][0], list(orbit[k][1])
        for d in range(depth):
            i = piece_of(levels[d][1], levels[d][0], lab, leaves)
            lab = "%s#%d" % (lab, i)
        return lab, leaves
    k0 = 0
    for i, (lab, leaves, _, _) in enumerate(orbit[:80]):
        if max(leaves, default=0) < 10 ** 9:
            k0 = i
    out = {"machine": spec["m"], "entry": spec["entry"], "depth": depth, "pieces": len(shp), "rules": len(rls),
           "init_step": k0, "tries": []}
    log("%s depth %d: %d pieces, %d transitions" % (spec["m"], depth, len(shp), len(rls)))
    for N in mods:
        t0 = time.time()
        try:
            S, bads = build(shp, rls, pk, N)
        except Exception as e:  # noqa: BLE001
            out["tries"].append({"N": N, "result": "skipped: %s" % e})
            continue
        lab, leaves = locate(k0)
        env = {v: 0 for v in S.vars}
        env.update(zip(shp[lab], leaves))
        init = [(R.loc_of(shp, N, lab, leaves), env)]
        bad = [(sc, None, rows) for (_, sc, rows) in bads]
        e = {"N": N, "instances": len(S.rules), "controls": len(S.controls), "vars": len(S.vars)}
        log("  N=%d: %d instances, %d controls, %d counters" % (N, len(S.rules), len(S.controls), len(S.vars)))
        B, _ = R.quiet(synthesize, S, bad=bad, init=init, time_limit=time_limit, verbose=False, allow_empty=True)
        if B is not None:
            okv, _ = verify(S, [B], bad=bad, init=init, quiet=True, allow_empty=True)
            viol = None
            for i in range(k0, len(orbit)):
                l2, lv2 = locate(i)
                if R.budget_value(B, shp, N, l2, lv2) < 0:
                    viol = i
                    break
            e.update(result="budget", verified_exact=bool(okv), orbit_violation=viol, budget_str=str(B)[:6000])
        else:
            ids = sorted({b[0] for b in bads})
            hyps, left, progress = [], list(ids), True
            while left and progress:
                progress = False
                for i in list(left):
                    sub = [(sc, None, rows) for (j, sc, rows) in bads if j == i]
                    Bi, _ = R.quiet(synthesize, S, bad=sub, init=init, time_limit=max(time_limit / 8, 5),
                                    verbose=False, allow_empty=True, hyps=tuple(hyps))
                    if Bi is not None:
                        Bi.name = "B%d" % len(hyps)
                        hyps.append(Bi)
                        left.remove(i)
                        progress = True
            e.update(result="conjunction" if not left else "none", bad_pieces=len(ids),
                     left=[repr(rls[i])[:300] for i in left])
            if not left:
                okv, _ = verify(S, hyps, bad=bad, init=init, quiet=True, allow_empty=True)
                viol = None
                for i in range(k0, len(orbit)):
                    l2, lv2 = locate(i)
                    if any(R.budget_value(Bh, shp, N, l2, lv2) < 0 for Bh in hyps):
                        viol = i
                        break
                e.update(verified_exact=bool(okv), orbit_violation=viol,
                         budget_str="\n".join(str(Bh)[:3000] for Bh in hyps))
        e["seconds"] = round(time.time() - t0, 1)
        log("    -> %s (%s s)%s" % (e["result"], e["seconds"],
                                   "" if e["result"] != "none" else ", %d of %d halting pieces left" %
                                   (len(e["left"]), e["bad_pieces"])))
        out["tries"].append(e)
        if e["result"] in ("budget", "conjunction"):
            break
    return out


def main():
    from .specs import SPECS
    ap = argparse.ArgumentParser()
    ap.add_argument("machine")
    ap.add_argument("--entry", default="")
    ap.add_argument("--depth", type=int, default=1)
    ap.add_argument("--mods", default="1,2,3")
    ap.add_argument("--time-limit", type=float, default=600)
    ap.add_argument("--out", default="")
    a = ap.parse_args()
    spec = [s for s in SPECS if s["m"].startswith(a.machine) and (not a.entry or s["entry"] == a.entry)][0]
    res = search(spec, a.depth, [int(x) for x in a.mods.split(",")], a.time_limit,
                 log=lambda *x: print(*x, flush=True))
    if a.out:
        os.makedirs(a.out, exist_ok=True)
        p = os.path.join(a.out, "%s.d%d.m%s.json" % (spec["m"], a.depth, a.mods.replace(",", "_")))
        json.dump(res, open(p + ".tmp", "w"), indent=1)
        os.replace(p + ".tmp", p)


if __name__ == "__main__":
    main()
