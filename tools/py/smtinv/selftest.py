"""Self test (about 30 s). usage: python3 -m smtinv.selftest   (from tools/py; needs z3-solver, numpy, scipy)"""
import z3

from smtinv import Prog, synthesize, from_system, from_chc, check
from smtinv import lean, spacer

# 1. residues and bounds from the fixpoint alone
P = Prog(["x", "y"])
P.init({"x": 0, "y": 0})
P.rule("a", "x < 100", {"x": "x + 2", "y": "y + 1"})
P.rule("b", "x >= 100", {"x": "x - 100", "y": "y - 50"})
P.bad("gap", "x > 2*y + 1")
P.bad("odd", "x % 2 == 1")
r = synthesize(P, steps=300, verbose=False)
assert r.status == "invariant" and not r.learned, r

# 2. two new atoms at once (t = x + y, which neither the guards nor the bad regions mention)
P = Prog(["x", "y", "t"])
P.init({"x": 0, "y": 0, "t": 0})
P.rule("up", True, {"x": "x + 2", "y": "y + 1", "t": "t + 3"})
P.rule("dn", True, {"x": "x + 1", "y": "y + 2", "t": "t + 3"})
P.bad("low", "x >= 10, y >= 10, t <= 19")
P.bad("high", "x <= 10, y <= 10, t >= 21")
r = synthesize(P, steps=200, verbose=False)
assert r.status == "invariant" and len(r.learned) == 2, (r, getattr(r, "learned", None))

# 3. a reachable bad state is reported as such
P = Prog(["x"])
P.init({"x": 0})
P.rule("inc", True, {"x": "x + 3"})
P.bad("hit", "x == 300")
assert synthesize(P, steps=500, verbose=False).status == "bad-reachable"

# 4. busycoq PR 158: the slopes of M + 3g + 2z <= H + phi, with no facts or slopes given
from budgetlp.examples import pr158
P = from_system(pr158.S, pr158.bad, pr158.init)
r = synthesize(P, steps=400, verbose=False)
# usually exactly {"g": -3, "z": -2, "H": 1}; on a busy computer a solver timeout can lead to another valid slope
assert r.status == "invariant" and len(r.learned) == 1, r.learned
assert all(r.learned[0][0].get(v) == x for v, x in (("g", -3), ("z", -2), ("H", 1))), r.learned
src, n = lean.export(P, r.inv, "PR158")
assert n > 100 and "omega" in src

# 5. a domain invariant Lean proves by hand (Good: needs classes for small values), and no claim on the exact map
r = synthesize(from_chc("check:Good:1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA"), steps=3000, seeds=1, verbose=False)
assert r.status == "invariant"

# 6. a candidate from recorded points only
P = Prog(["a", "b"])
P.bad("cross", "b >= 2*a + 1")
pts = [("q", {"a": i, "b": 2 * i - (i % 3)}) for i in range(1, 60)]
r = synthesize(P, samples=pts, verbose=False)
assert r.status == "candidate"

# 7. Spacer agrees on a small one
P = Prog(["x"])
P.init({"x": 0})
P.rule("inc", "x < 10", {"x": "x + 2"})
P.bad("odd", "x % 2 == 1")
assert spacer.solve(P, 20)[0] == "invariant"

# 8. backward walk: closes by dying out, reports a start inside, stays open with a one-region gateway
from smtinv.backwalk import backwalk, recheck
P = Prog(["x", "y"])
P.init({"x": 9, "y": 0})
P.rule("up", "x >= 10", {"x": "x + 1", "y": "y + 1"})
P.rule("jump", "x == 9", {"x": 20})
P.rule("d", "x == 8", {"x": 7})
P.rule("c", "x == 7", {"x": 3})
P.bad("three", "x == 3")
b = backwalk(P)
assert b.status == "closed" and b.widths() == [1, 1, 1] and recheck(P, None, b) == [], b
b.layers.pop()
assert recheck(P, None, b) != []                      # with a layer missing it is not inductive
P.init({"x": 8, "y": 0})
assert backwalk(P).status == "start-inside"
P = Prog(["x"])
P.init({"x": 1})
P.rule("half", "x % 2 == 0", {"x": "x / 2 + 5"})
P.rule("odd", "x % 2 == 1", {"x": "3*x + 1"})
P.bad("seven", "x == 1000003")
b = backwalk(P, depth=6)
assert b.status == "open" and b.widths()[:2] == [1, 1], b
print("smtinv self test ok")
