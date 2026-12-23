"""The validation table of README.md: smtinv and Spacer on PR 158's rule system, the three hand-proved domain
invariants of tools/chc/maps.py, and the ten exact maps there (where no invariant of this shape is expected).

usage (from tools/py): python3 -m smtinv.examples.table [seconds per program, default 60] [--lean DIR] [--from N]
With --lean, writes one Lean file per invariant found into DIR (compile each with plain `lean FILE`).
"""
import os
import sys
import time

from smtinv import synthesize, from_system, from_chc, lean, spacer
from smtinv.prog import _chc_maps


def programs():
    from budgetlp.examples import pr158
    yield "PR158 tail budget", from_system(pr158.S, pr158.bad, pr158.init), dict(steps=400)
    M = _chc_maps()
    for n in M:
        if n.startswith("check:"):
            yield n, from_chc(n, M), dict(steps=3000, seeds=1)
    for n in M:
        if not n.startswith("check:"):
            yield n, from_chc(n, M), dict(steps=3000, seeds=1)


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    T = int(args[0]) if args and args[0].isdigit() else 60
    out = sys.argv[sys.argv.index("--lean") + 1] if "--lean" in sys.argv else None
    first = int(sys.argv[sys.argv.index("--from") + 1]) if "--from" in sys.argv else 0
    for i, (name, P, kw) in enumerate(programs()):
        if i < first:
            continue
        r = synthesize(P, time_limit=T, verbose=False, **kw)
        t0 = time.time()
        sp = spacer.solve(P, T)[0]
        ts = time.time() - t0
        extra = ""
        if r.status == "invariant":
            extra = "%d classes, %d inequalities, new: %s" % (
                sum(len(c) for c in r.inv.cls.values()), r.inv.size(),
                "; ".join(str(d) for d, _ in r.learned) or "none")
            if out:
                src, n = lean.export(P, r.inv, "T%d" % i, header="-- " + name)
                open(os.path.join(out, "T%d.lean" % i), "w").write(src)
                extra += ", %d Lean lemmas in T%d.lean" % (n, i)
        elif r.status == "none":
            extra = r.why + ("; e.g. bad state %s" % r.bad_inside[0][2] if r.bad_inside else "")
        print("%-62s smtinv %-10s %6.1f s | spacer %-10s %6.1f s | %s" % (name, r.status, r.seconds, sp, ts, extra),
              flush=True)
