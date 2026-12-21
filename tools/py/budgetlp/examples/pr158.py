"""Rediscover busycoq PR 158's Tail inequality  M + 3g + 2z <= H + phi(z mod 3, H mod 3)  from the call cases.

Item B z H with the call/return value g just before it. Cases of iCall (PR 158, verify/M_1RB1LE_...v):
  E1  z >= 3g + 13:  return 3g + 4, item becomes B (z - 3g - 10) H
  E2  9 <= z <= 3g - 3, z = 0 mod 3 (e = 4) or 11 <= z <= 3g - 13, z = 2 mod 3 (e = 12):
      open H; the inner call returns g' in {3H + 4, 3H - 4, 3H - 12}; the item becomes B (z + H - go) g'
      after the value go = 3g - e, unless z + H < go + 3 (overflow, the bad case).
Only the slope of M is fixed (-1); the LP chooses the other slopes and the residue offsets.
usage: python3 -m budgetlp.examples.pr158   (from tools/py)
"""
from budgetlp import System, synthesize, verify, explain, key_by, lean

S = System(["M", "g", "z", "H"], mod=3, track=["z", "H"], controls=["item"])
S.fact("M >= 500", assume=True)
S.fact("g >= 92")
S.fact("H >= 4")
S.rule("E1", guard=["z >= 3*g + 13"], update={"g": "3*g + 4", "z": "z - 3*g - 10"})
for e, r, lo, hi in [(4, 0, "z >= 9", "z <= 3*g - 3"), (12, 2, "z >= 11", "z <= 3*g - 13")]:
    for k, ret in enumerate(["3*H + 4", "3*H - 4", "3*H - 12"]):
        S.rule("E2e%d_ret%d" % (e, k), inputs=["gp"],
               guard=[lo, hi, "z + H >= 3*g - %d + 3" % e, "gp == " + ret, "gp >= 92"],
               update={"g": "3*g - %d" % e, "z": "z + H - 3*g + %d" % e, "H": "gp"},
               when=lambda env, r=r: env["z"] == r)
# overflow: the inner return lands before the block's end
bad = [("item", lambda env: env["z"] == 0, ["z >= 9", "z <= 3*g - 3", "z + H <= 3*g - 4 + 2"]),
       ("item", lambda env: env["z"] == 2, ["z >= 11", "z <= 3*g - 13", "z + H <= 3*g - 12 + 2"])]

# start items (PR 158 enters ClA with M >= 500 and huge blocks); one per residue class of (z, H)
init = [(("item", (z % 3, H % 3)), {"M": 500, "g": 92, "z": z, "H": H})
        for z in (507, 508, 509) for H in (2002, 2003, 2004)]

if __name__ == "__main__":
    key = key_by("z", "H", system=S)
    B = synthesize(S, bad=bad, init=init, key=key, fix={"M": -1}, bound=20, cbound=200, tight=0.01)
    if B is None:
        explain(S, bad=bad, init=init, key=key, fix={"M": -1}, bound=20, cbound=200)
    else:
        print(B)
        print("PR 158:  -M - 3g - 2z + H + phi,  phi = 8[H = 0 mod 3] + 8[z = 1 mod 3]")
        verify(S, [B], bad=bad, init=init)
        open("/tmp/pr158_budget.lean", "w").write(lean(S, [B], "PR158Budget"))
