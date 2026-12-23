"""smtinv over the counter maps that the budgetlp batch (brainstorm-50-dec23 item 16) exports from Lean.

For each map of budgetlp.batch.specs: read the rules with the batch's own exporter (symexec.extract), turn them
into an smtinv Prog (one location per state shape, plus HALT), check that Prog.run reproduces the batch's
concrete orbit, and ask two questions:

  halt:    every bad case of the map (halt, stuck, uncovered) is a bad region;
  domain:  only the cases that are not labelled halt are bad (halting cases go to a sink), when the map
           distinguishes them. This is the "never stuck" lemma that Lean proves by hand.

Needs the exporter of the budgetlp batch (`budgetlp.batch`, item 16's patch); without it this script only says so.
usage (from tools/py): HOLDOUTS=../../holdouts python3 -m smtinv.examples.lean_maps OUTDIR SECONDS [-j N] [--only SUBSTR]
One JSON per map in OUTDIR; maps that already have one are skipped. `python3 -m smtinv.examples.lean_maps_report
OUTDIR` prints the table of holdouts/recent-proofs/followup/smt-invariants-lean-maps.md.
"""
import json
import os
import sys
import time
import traceback
from fractions import Fraction
from math import gcd

import z3


def to_prog(shapes, rules, halt_sink):
    from budgetlp.lin import Lin, ONE
    from smtinv import Prog
    allvars = [v for s in shapes for v in shapes[s]]
    P = Prog(allvars, list(shapes) + ["HALT"])

    def term(e):
        if not isinstance(e, Lin):
            e = Lin.const(Fraction(e))
        D = 1
        for k in e.c:
            D = D * e.c[k].denominator // gcd(D, e.c[k].denominator)
        t = z3.IntVal(0)
        for k, c in e.c.items():
            t = t + int(c * D) * (1 if k == ONE else P.X[k])
        return z3.simplify(t if D == 1 else t / D)

    for s in shapes:
        for v in allvars:
            P.assume(P.X[v] >= 0 if v in shapes[s] else P.X[v] == 0, s)
    labels = []
    for i, r in enumerate(rules):
        g = [term(c.e) >= 0 if c.sense == ">=" else term(c.e) == 0 for c in r.cons]
        g += [P.X[v] % m == x for v, (m, x) in r.know.items() if m > 1]
        g = z3.And(g) if g else z3.BoolVal(True)
        if r.kind == "bad":
            labels.append(r.label)
            if halt_sink and r.label == "halt":
                P.rule("r%d_halt" % i, g, {v: 0 for v in allvars}, src=r.src, dst="HALT")
            else:
                P.bad("r%d_%s" % (i, r.label or "none"), g, r.src)
            continue
        up = {v: z3.IntVal(0) for v in allvars}
        for v, u in zip(shapes[r.dst], r.upd):
            up[v] = term(u)
        P.rule("r%d" % i, g, up, src=r.src, dst=r.dst)
    return P, labels


def ask(P, seconds):
    from smtinv import synthesize
    out = {}
    try:
        r = synthesize(P, steps=300, seeds=1, time_limit=seconds, verbose=False)
    except Exception as e:  # noqa: BLE001
        return {"status": "error", "error": repr(e), "trace": traceback.format_exc()[-600:]}
    out["status"] = r.status
    out["seconds"] = round(getattr(r, "seconds", 0), 1)
    if r.status == "bad-reachable":
        out["event"] = [r.event[0], r.event[1], r.event[2]]
        return out
    inv = getattr(r, "inv", None)
    if inv is not None:
        out["classes"] = sum(len(c) for c in inv.cls.values())
        out["inequalities"] = inv.size()
        out["invariant"] = inv.pretty()[:6000]
        # which bad regions the best invariant excludes
        exc = []
        for name, loc, c in P.bads:
            s = z3.Solver()
            s.set("timeout", 5000)
            s.add(inv.formula(loc, P.X), c, *P.assumed(loc))
            exc.append((name, str(s.check())))
        out["bad_regions"] = len(exc)
        out["bad_excluded"] = [n for n, x in exc if x == "unsat"]
        out["bad_left"] = [n for n, x in exc if x != "unsat"]
    if r.status == "none":
        out["why"] = r.why
        out["bad_inside"] = [[n, l, {k: str(v) for k, v in p.items() if v}] for n, l, p in r.bad_inside[:2]]
    if getattr(r, "learned", None):
        out["learned"] = [str(d) for d, _ in r.learned]
    return out


def one(args):
    idx, outdir, seconds = args
    from budgetlp.batch import run as B
    from budgetlp.batch.specs import SPECS
    from budgetlp.batch.symexec import extract, Rule as SRule
    from budgetlp.lin import Lin
    B.HOLDOUTS = os.environ["HOLDOUTS"]
    spec = SPECS[idx]
    name = "%s.%s.%s" % (spec["m"], spec.get("file", "").replace(".lean", ""), spec["entry"])
    path = os.path.join(outdir, name + ".json")
    if os.path.exists(path):
        return name, "cached"
    R = {"machine": spec["m"], "file": spec.get("file", ""), "entry": spec["entry"], "start": spec["start"]}
    t0 = time.time()
    try:
        M = B.load_module(spec["m"], spec.get("file"))
        shapes, sty, rules = extract(M, spec["entry"])
        for shape, mk in spec.get("bad_extra", []):
            rules.append(SRule(shape, shapes[shape], mk([Lin.var(v) for v in shapes[shape]]), {}, "bad", label="halt"))
        orbit, end, _ = B.concrete_orbit(M, spec, 300)
        R["rules"], R["orbit_end"] = len(rules), end
        P, labels = to_prog(shapes, rules, False)
        R["labels"] = sorted(set(labels))
        lab, leaves = orbit[0][0], orbit[0][1]
        env = {v: 0 for v in P.vars}
        env.update(zip(shapes[lab], [int(x) for x in leaves]))
        P.init(env, lab)
        run, ev = P.run(len(orbit), seed=0)
        agree = min(len(run), len(orbit))
        same = all(run[i][0] == orbit[i][0] and [run[i][1][v] for v in shapes[run[i][0]]] == [int(x) for x in orbit[i][1]]
                   for i in range(agree))
        R["run_matches_batch_orbit"] = [bool(same), agree]
        if not same:
            R["status"] = "export-mismatch"
        else:
            R["halt"] = ask(P, seconds)
            if "halt" in labels and set(labels) != {"halt"}:
                P2, _ = to_prog(shapes, rules, True)
                P2.init(env, lab)
                R["domain"] = ask(P2, seconds)
    except Exception as e:  # noqa: BLE001
        R["status"] = "error"
        R["error"] = repr(e)
        R["trace"] = traceback.format_exc()[-800:]
    R["total_seconds"] = round(time.time() - t0, 1)
    tmp = path + ".tmp"
    json.dump(R, open(tmp, "w"), indent=1)
    os.replace(tmp, path)
    return name, R.get("status") or R.get("halt", {}).get("status")


if __name__ == "__main__":
    outdir, seconds = sys.argv[1], int(sys.argv[2])
    j = int(sys.argv[sys.argv.index("-j") + 1]) if "-j" in sys.argv else 3
    only = sys.argv[sys.argv.index("--only") + 1] if "--only" in sys.argv else ""
    try:
        from budgetlp.batch.specs import SPECS
    except ImportError:
        sys.exit("budgetlp.batch is not in this tree yet (it comes with the budgetlp batch patch, item 16)")
    idxs = [i for i, s in enumerate(SPECS) if only in s["m"] + s.get("file", "")]
    os.makedirs(outdir, exist_ok=True)
    from multiprocessing import Pool
    with Pool(j, maxtasksperchild=1) as pool:
        for name, st in pool.imap_unordered(one, [(i, outdir, seconds) for i in idxs]):
            print(name, st, flush=True)
