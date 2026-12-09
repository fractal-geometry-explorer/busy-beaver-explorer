"""Writes lean/ManyRules.lean: the round rules of lean/Rules.lean with any list of active defects.

For each rule and each of its rounds, the *gadget* (what the head does left of the first active D, for every tape R
on the right: `G D> 1 R` to `G' 0 D> R`) is found and proved by tools/py/bbtools/symtm.py; `round_lift`
(lean/Many.lean) turns it into a round with the active region `D t^(w1+2) ... D`, any list.  The gadget of the next
round starts from `G' t^2`.  The script checks that with no extra defect the rounds compose to the rule of
Rules.lean.

usage: python3 py/many.py > lean/ManyRules.lean
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/py"))
from bbtools.symtm import (Config, Ctx, Rep, run, prove, left_term, tokens, same_config, canon,  # noqa: E402
                           STATES, Lin)
from bbtools.machine import Machine  # noqa: E402
from many_pieces import pieces  # noqa: E402

M = "1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---"
D = "0 110 110 1 0 1 0"
DST = STATES.index("D")

# (name, gadget-side tape G of the first round, rounds, reservoir offset K, end of the one-defect rule, doc)
RULES = [
    ('drift_one', "L (110)^a+1 1 (110)^b", 1, 2,
     f"L (110)^a+1 0 (110)^b+2 {D} (110)^c+1 E> 0^inf", "Marker drift, first half"),
    ('drift_zero', "L (110)^a+1 0 (110)^b", 1, 2,
     f"L (110)^a 1 (110)^b+3 {D} (110)^c+1 E> 0^inf", "Marker drift, second half"),
    ('generator', "0^inf 1 0 110 1 0 1 0 (110)^x+12", 6, 12,
     f"0^inf 1 0 110 1 0 1 0 (110)^13 {D} (110)^x+12 {D} (110)^c+6 E> 0^inf", "The generator (six rounds)"),
    ('passage', f"L (110)^y+8 {D} 0 (110)^b+10", 9, 18,
     f"L (110)^y 0 (110)^18 {D} (110)^b+18 {D} (110)^c+9 E> 0^inf", "Passage of the marker through a frozen D"),
    ('merge_one_one', "L (110)^a+1 1 1 (110)^b", 1, 2,
     f"L (110)^a+1 1 0 (110)^b+2 {D} (110)^c+1 E> 0^inf", "Merge with a frozen marker 1"),
    ('merge_zero_one', "L (110)^a+1 0 1 (110)^b", 1, 2,
     f"L (110)^a+1 0 0 (110)^b+2 {D} (110)^c+1 E> 0^inf", "Merge with a frozen marker 0, first round"),
    ('merge_zero_zero', "L (110)^a+1 0 0 (110)^b", 1, 2,
     f"L (110)^a+1 1 0 (110)^b+2 {D} (110)^c+1 E> 0^inf", "Merge with a frozen marker 0, second round"),
    ('fast', "L (110)^a+2 1 0 (110)^b", 1, 2,
     f"L (110)^a 1 0 (110)^b+4 {D} (110)^c+1 E> 0^inf", "The fast marker"),
    ('fast_end_odd', f"L (110)^y {D} 110 1 0 (110)^b", 2, 4,
     f"L (110)^y 0 (110)^b+9 {D} (110)^c+2 E> 0^inf", "The fast marker reaches a frozen D with one t left"),
    ('fast_end_even', f"L (110)^y {D} 1 0 (110)^b+8", 4, 8,
     f"L (110)^y 0 0 (110)^8 {D} (110)^b+8 {D} (110)^c+4 E> 0^inf",
     "The fast marker reaches a frozen D with no t left"),
]


def gadget(m, G):
    """Run `G D> 1 R` until the head comes back to R; return the tokens G' with `G' 0 D> R`."""
    start = Config(G, DST, [1, Ctx("R")])
    fin = run(m, start.copy(), lambda c: (not c.steps.is_zero()) and c.right == [Ctx("R")], max_moves=200000)
    if fin.state != DST or fin.left[-1] != 0:
        raise RuntimeError(f"gadget ends in {fin}")
    return start, Config(fin.left, DST, [Ctx("R")]), fin.left[:-1]


# births: (name, wall side G, right end after Mid ws G, nice end G, nice end tokens after Mid, doc)
BIRTHS = [
    ('birth_zero', "L (110)^a+1 0 (110)^b", f"(110)^z+4 {D}", "L (110)^a 0 (110)^b+5", "(110)^z+4 0 110 110",
     "Birth (one round, two sweeps)"),
    ('birth_one', "L (110)^a+1 1 (110)^b", f"(110)^z+4 {D}", "L (110)^a 1 (110)^b+5", "(110)^z+4 0 110 110",
     "Birth with the old marker in its other phase"),
]


def birth(m, name, g0, endstart, nice_g, nice_tail, doc):
    texts, costs, body, hs, fin, G, cur = pieces(m, name, endstart, tokens(g0), gadget)
    vs = sorted(set().union(*[set()] + [Config(tokens(g0), 0, []).vars(), Config(tokens(endstart), 0, []).vars()]))
    ctx = [x for x in Config(tokens(g0), 0, []).contexts()]
    start = left_term([Ctx(f"Mid ws ({left_term(tokens(g0))})")] + tokens(endstart))
    endt = left_term([Ctx(f"Mid ws ({left_term(tokens(nice_g))})")] + tokens(nice_tail))
    # the tape the pieces reach, in the same form
    raw = left_term([Ctx(f"Mid ws ({left_term(G)})")] + fin.left[1:])
    total = " + ".join(costs)
    binders = f"({' '.join(vs)} : Nat) (ws : List Nat)" + (f" ({' '.join(ctx)} : Tape)" if ctx else "")
    chain = hs[-1]
    for h in reversed(hs[:-1]):
        chain = f"steps_seq trans {h} ({chain})"
    lines = texts + [f"/-- {doc}, with any list `ws` of active defects. -/\n"
                     f"theorem {name}_many {binders} :\n"
                     f"    steps ({total})\n      ⟨{start}, blank, .E⟩ =\n      some ⟨{endt}, blank, .E⟩ := by\n"
                     + "\n".join(body) + "\n"
                     f"  have e : {raw} = {endt} := by\n"
                     f"    simp only [tL, rep_succ, rep_zero, app_cons, app_nil, rep_tL_out]\n"
                     f"  have h := {chain}\n  rw [e] at h\n  exact steps_congr trans (by omega) h\n"]
    return "\n".join(lines)


def main():
    m = Machine.parse(M)
    out = []
    for b in BIRTHS:
        out.append(birth(m, *b))
    for name, g0, n, K, end, doc in RULES:
        G = tokens(g0)
        gl, lets = [], []
        costs = []
        for i in range(n):
            start, endc, G2 = gadget(m, G)
            txt, fin = prove(m, f"g_{name}_{i}", start, endc, count_first=True, max_seg=400,
                             doc=f"{doc}: the gadget of round {i + 1} of {n}.")
            gl.append(txt)
            costs.append(fin.steps)
            G = G2 + [Rep((1, 1, 0), Lin(2))]
            if i == 0:
                vs = sorted(start.vars())
                ctx = [x for x in start.contexts() if x != "R"]
                G0term = left_term(start.left)
        # check against the one-defect rule
        Gend = G
        one = Config(Gend + tokens(D) + [Rep((1, 1, 0), Lin("c") + K - n)], STATES.index("E"), tokens("0^inf"))
        if not same_config(one, Config.parse(end)):
            raise RuntimeError(f"{name}: {one} is not {end}")
        suffix = f" {D} (110)^c+{K - n} E> 0^inf"
        assert end.endswith(suffix), end
        nice_end = end[:-len(suffix)]
        args = " ".join(vs)
        cargs = " ".join(ctx)
        total = " + ".join(f"(8 * (c + {K - 2 - i}) + 16 + ({costs[i].lean()}))" for i in range(n))
        lines = gl[:]
        binders = f"({args} c : Nat) (ws : List Nat)" + (f" ({cargs} : Tape)" if cargs else "")
        stmt = (f"theorem {name}_many {binders} :\n"
                f"    steps ({n} * (costL ws + costR ws) + {total})\n"
                f"      ⟨rep (c + {K}) tL (Mid ws ({G0term})), blank, .E⟩ =\n"
                f"      some ⟨rep (c + {K - n}) tL (Mid ws ({left_term(tokens(nice_end))})), blank, .E⟩ := by\n")
        body = []
        for i in range(n):
            gp = f"(G' := {left_term(G2)}) " if i == n - 1 else ""
            body.append(f"  have r{i} := round_lift {gp}(g_{name}_{i} {args} {cargs}".rstrip() + f") ws (c + {K - 2 - i})")
        e_lhs = f"rep 2 tL ({left_term(G2)})"
        body.append(f"  have e : {e_lhs} = {left_term(tokens(nice_end))} := by\n"
                    f"    simp only [tL, rep_succ, rep_zero, app_cons, app_nil, rep_tL_out]")
        body.append(f"  rw [e] at r{n - 1}")
        chain = f"r{n - 1}"
        for i in reversed(range(n - 1)):
            chain = f"steps_seq trans r{i} ({chain})"
        body.append(f"  exact steps_congr trans (by omega) ({chain})")
        lines.append(f"/-- {doc}, with any list `ws` of active defects between the wall and the reservoir. -/\n" + stmt + "\n".join(body) + "\n")
        out.append("\n".join(lines))
    print("import Many\n\n/-! # 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---: the round rules with any number of active "
          "defects\n\nGenerated by `py/many.py`: the gadget of every round by `tools/py/bbtools/symtm.py`, each "
          "round by `round_lift` (`Many.lean`).  `Mid ws G` is `G D t^(w₁+2) … D`. -/\n\nnamespace H162730\n\n"
          "open TM\n\nset_option maxRecDepth 100000\nset_option linter.unusedSimpArgs false\n")
    print("\n".join(out))
    print("end H162730")


if __name__ == "__main__":
    main()
