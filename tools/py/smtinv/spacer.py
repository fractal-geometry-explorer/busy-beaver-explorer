"""The same program as constrained Horn clauses for Z3's Spacer, for comparison (and as a second opinion).

    status, model = spacer.solve(P, seconds)      # 'invariant' (model: {loc: formula}), 'bad-reachable', 'unknown'
"""
import z3


def solve(P, seconds=60):
    s = z3.SolverFor("HORN")
    s.set("timeout", int(seconds * 1000))
    xs = [P.X[v] for v in P.vars]
    inv = {l: z3.Function("Inv_" + l, *([z3.IntSort()] * len(xs) + [z3.BoolSort()])) for l in P.locs}
    for loc, _pt, cond in P.inits:
        s.add(z3.ForAll(xs, z3.Implies(z3.And([cond] + P.assumed(loc)), inv[loc](*xs))))
    for t in P.trans:
        us = [z3.Int(u) for u in t.inputs]
        nx = [t.update.get(v, P.X[v]) for v in P.vars]
        s.add(z3.ForAll(xs + us, z3.Implies(z3.And([inv[t.src](*xs), t.guard] + P.assumed(t.src)), inv[t.dst](*nx))))
    for _name, loc, c in P.bads:
        s.add(z3.ForAll(xs, z3.Implies(z3.And([inv[loc](*xs), c] + P.assumed(loc)), False)))
    r = s.check()
    if r == z3.sat:
        m = s.model()
        return "invariant", {l: m.eval(inv[l](*xs)) for l in P.locs}
    return ("bad-reachable" if r == z3.unsat else "unknown"), None
