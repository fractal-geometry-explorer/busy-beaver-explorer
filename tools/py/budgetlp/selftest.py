"""Quick self test (about 5 s): exact simplex, PR 158 rediscovery, a toy nested loop in trace mode.
usage: python3 -m budgetlp.selftest   (from tools/py)"""
from budgetlp import exact, synthesize, verify, key_by, ranking
from budgetlp.examples import pr158
from budgetlp.trace import lex_ranking, fit_rules, potential

exact.feasible_nonneg([[1, 1], [1, -1]], [3, 1])
B = synthesize(pr158.S, bad=pr158.bad, init=pr158.init, key=key_by("z", "H", system=pr158.S), fix={"M": -1},
               bound=20, cbound=200, tight=0.01, verbose=False)
assert B is not None and {v: int(x) for v, x in B.a.items()} == {"M": -1, "g": -3, "z": -2, "H": 1}, B
assert verify(pr158.S, [B], bad=pr158.bad, init=pr158.init, quiet=True)[0]
st = []
for i in range(5, 0, -1):
    for j in range(7 * i, 0, -1):
        st.append(("inner", {"i": i, "j": j}, {"i": i, "j": j - 1}))
    st.append(("outer", {"i": i, "j": 0}, {"i": i - 1, "j": 7 * (i - 1)}))
levels, left = lex_ranking(st, ["i", "j"], verbose=False)
assert levels and not left
S, _ = fit_rules(st, ["i", "j"], verbose=False)
assert ranking(S, verbose=False) is not None
w, why = potential(st, ["j"], "<0", verbose=False)
assert w is None and why["certificate"]  # j alone cannot rank: the resets raise it
print("budgetlp self test ok")
