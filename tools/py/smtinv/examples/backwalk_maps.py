"""Backward walk (smtinv.backwalk) from the halting cases of the Lean counter maps that budgetlp.batch exports.

usage (from tools/py): HOLDOUTS=../../holdouts python3 -m smtinv.examples.backwalk_maps T_INV T_WALK [--mods 3,4,8]
                       [--only SUBSTR] [-j N]
One line per map. Table: holdouts/recent-proofs/followup/smt-backward-walk.md (40 60, and 60 60 --mods 3,4,8).
"""
import os
import sys


def one(args):
    i, t_inv, t_walk, mods = args
    from budgetlp.batch import run as B
    from budgetlp.batch.specs import SPECS
    from budgetlp.batch.symexec import extract, Rule
    from budgetlp.lin import Lin
    from smtinv import synthesize
    from smtinv.backwalk import backwalk, recheck
    from smtinv.examples.lean_maps import to_prog
    B.HOLDOUTS = os.environ["HOLDOUTS"]
    spec = SPECS[i]
    name = spec["m"] + " " + spec.get("file", "")
    try:
        M = B.load_module(spec["m"], spec.get("file"))
        shapes, _, rules = extract(M, spec["entry"])
        for shape, mk in spec.get("bad_extra", []):
            rules.append(Rule(shape, shapes[shape], mk([Lin.var(v) for v in shapes[shape]]), {}, "bad", label="halt"))
        orbit = B.concrete_orbit(M, spec, 300)[0]
        P, _ = to_prog(shapes, rules, False)
        env = {v: 0 for v in P.vars}
        env.update(zip(shapes[orbit[0][0]], [int(x) for x in orbit[0][1]]))
        P.init(env, orbit[0][0])
        run, _ = P.run(len(orbit), seed=0)
        assert [(q, [p[v] for v in shapes[q]]) for q, p in run] == [(o[0], [int(x) for x in o[1]]) for o in orbit], \
            "the exported program does not reproduce the map's run"
        r = synthesize(P, steps=300, seeds=1, time_limit=t_inv, Kmax=0, mods=mods, verbose=False)
        inv = getattr(r, "inv", None)
        b = backwalk(P, inv, depth=40, width=80, time_limit=t_walk)
        s = "%s | %s | %s | %s" % ("invariant" if inv else "no invariant in time", b.status, b.widths(), b.why)
        return name, s + (" | recheck failures: %s" % recheck(P, inv, b) if b.status == "closed" else "")
    except Exception as e:  # noqa: BLE001
        return name, "error: %r" % e


if __name__ == "__main__":
    a = sys.argv[1:]

    def opt(k, d):
        return a[a.index(k) + 1] if k in a else d

    from multiprocessing import Pool
    from budgetlp.batch.specs import SPECS
    mods = tuple(int(x) for x in opt("--mods", "").split(",") if x)
    todo = [(i, int(a[0]), int(a[1]), mods) for i, s in enumerate(SPECS) if opt("--only", "") in s["m"] + s.get("file", "")]
    with Pool(int(opt("-j", "3")), maxtasksperchild=1) as pool:
        for n, s in pool.imap_unordered(one, todo):
            print(n, "|", s, flush=True)
