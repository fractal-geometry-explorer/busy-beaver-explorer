"""Rewrite ../lean/Macro.lean: the base rules of the macro engine, proved by bbtools.symtm.

usage: python3 holdouts/MACHINE/py/macro_rules.py        (from the repository root; then lean/check.sh)

The rules are those of busycoq PR 82 that the engine of lean/Engine.lean needs, restated for this table.  PR 82
proves them for the table 1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---; this machine, mirrored, carries the same
configurations with one more 1 next to the head.  Here they are written in this machine's own orientation:
`Lt` is the tape left of the head (nearest cell first), `Rt` the tape from the head cell on.

  cfgR l r :  state E, Lt = 0 1 0 0 r,  Rt = 1 l        (PR 82's CfgR)
  cfgL l r :  state B, Lt = 1 1 r,      Rt = l          (PR 82's CfgL)
  cfgJ l r :  state C, Lt = 1 1 0 0 r,  Rt = l          (PR 82's CfgJ)

Words, nearest cell first: D n = 1 (11)^n 0 0, S n = 1 (01)^(n+1), PL n = (10)^(n+4) (11)^n 101101.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools import symtm  # noqa: E402
from bbtools.machine import Machine  # noqa: E402

M = "1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA"


def D(e):
    return ["1", "(11)^%s" % e, "0", "0"]


def S(e1):  # e1 is n + 1
    return ["1", "(01)^%s" % e1]


def PL(n, n4):
    return ["(10)^%s" % n4, "(11)^%s" % n] + list("101101")


def revtok(t):
    if t.startswith("("):
        w, e = t[1:].split(")^")
        return "(%s)^%s" % (w[::-1], e)
    return t


def cfg(lt, q, rt):
    """A configuration string for symtm from the two tapes written nearest cell first."""
    return " ".join(["L"] + [revtok(t) for t in reversed(lt)] + [q + ">"] + rt + ["R"])


def R(l, r):
    return cfg(list("0100") + r, "E", ["1"] + l)


def Lc(l, r):
    return cfg(list("11") + r, "B", l)


def J(l, r):
    return cfg(list("1100") + r, "C", l)


RULES = [
    ("r_right0", R([], list("100")), R(list("101"), []), "rule_right for D 0."),
    # stated for D (n+1) with one pair of ones written out, so that the crossing ends where the rule does
    ("r_right", cfg(list("0100") + ["1", "(11)^n", "1", "1", "0", "0"], "E", ["1"]),
     cfg(list("0100"), "E", ["1", "1", "0", "(10)^n", "1", "0", "1"]),
     "rule_right: cfgR l (D (n+1) r) to cfgR (S (n+1) l) r."),
    ("r_left", Lc(S("n+1"), []), Lc([], D("n")), "rule_left: cfgL (S n l) r to cfgL l (D n r)."),
    ("r_pair", R([], list("10") + D("n+2") + D("n+2")), R(PL("n", "n+4"), list("10")),
     "rule_pairR: cfgR l (10 D(n+2) D(n+2) r) to cfgR (PL n l) (10 r)."),
    ("r_restart", Lc(["(10)^b+1"] + list("111"), []), R(["(10)^b+1"], []), "rule_restart."),
    ("r_turnJ", J(["(10)^b"] + list("111"), []), R(["(10)^b+1"], []), "rule_turnJ."),
    ("r_finishP", Lc(["(10)^b+1"] + list("01101"), []), J([], D("b+1")), "rule_finishP."),
    ("r_collide", R([], list("10") + list("100") + list("100")), J([], list("11111") + list("00") + list("10")),
     "rule_collide: cfgR l (10 D0 D0 r) to cfgJ l (D2 10 r)."),
    ("r_leftJ", J(S("n+1"), []), Lc([], D("n+1")), "rule_leftJ: cfgJ (S n l) r to cfgL l (D (n+1) r)."),
    ("r_turnB0", Lc(list("11"), list("100")), R(list("10"), []), "The turn below for D 0."),
    ("r_turnB", Lc(list("11"), ["1", "(11)^n"] + list("1100")), R(["(10)^n+2"], []),
     "A left sweep that meets 11 turns on the D word behind it: cfgL (11 l) (D (n+1) r) to cfgR ((10)^(n+2) l) r.  Not a PR 82 rule."),
    ("r_evenB0", Lc(list("11"), list("1100")), Lc(list("1010"), list("10")), "The even turn below for D 0."),
    ("r_evenB", Lc(list("11"), ["1", "1", "(11)^n"] + list("1100")), Lc(["(10)^n+3"], list("10")),
     "The same turn on an even run of ones: cfgL (11 l) (1 D (n+1) r) to cfgL ((10)^(n+3) l) (10 r).  Not a PR 82 rule."),
    ("r_defect0", R([], list("10") + list("100") + D("m")), J([], D("m+2") + list("10")),
     "rule_defect0D: cfgR l (10 D0 D m r) to cfgJ l (D (m+2) 10 r)."),
    ("r_defect1", R([], list("10") + list("11100") + D("m")), Lc([], list("100") + list("100") + D("m+1") + list("10")),
     "rule_defect1D: cfgR l (10 D1 D m r) to cfgL l (D0 D0 D (m+1) 10 r)."),
    ("r_defect2", R([], list("10") + D("n+2") + D("m")), R(["(10)^m+2", "(11)^n"] + list("101101"), list("10")),
     "rule_defect2D: cfgR l (10 D (n+2) D m r) to cfgR ((10)^(m+2) (11)^n S0 S0 l) (10 r)."),
    ("r_paired0", R([], list("1010") + list("100")), R(list("1101101"), []), "The rule below for D 0."),
    ("r_paired", R([], list("1010") + ["1", "(11)^n"] + list("1100")), R(["(10)^n+1"] + list("1101101"), []),
     "rule_paired for k = 1: cfgR l (1010 D (n+1) r) to cfgR ((10)^(n+1) 1101 S0 l) r."),
    ("r_even", R([], ["1"] + D("n")), Lc([], D("n+1") + list("10")),
     "rule_even: cfgR l (1 D n r) to cfgL l (D (n+1) 10 r)."),
    ("r_collB", Lc(list("001101"), []), J([], list("1111")), "rule_collision: cfgL (001101 l) r to cfgJ l (1111 r)."),
    ("r_end", R([], list("1000")), Lc([], list("100") + list("100") + ["1"]),
     "A call at the 1 that ends this machine's tape: cfgR l (1000 r) to cfgL l (D0 D0 1 r).  Not a PR 82 rule."),
    ("r_Z", cfg(list("100"), "E", ["0"]), cfg([], "E", list("0110")),
     "E, reading 0, eats one reservoir block 100 on its left and leaves 110 on its right.  Not a PR 82 rule."),
    ("r_ZJ", J(list("110"), []), J([], list("100")), "cfgJ (110 l) r to cfgJ l (D0 r).  Not a PR 82 rule."),
]


def main():
    m = Machine.parse(M)
    th = [symtm.prove(m, name, a, b, doc=doc, rotate=True, count_first=True, max_seg=40)[0] for name, a, b, doc in RULES]
    lean = os.path.join(HERE, "..", "lean")
    doc = (f"# {M}: base rules of the macro engine\n\nThe rules of busycoq PR 82 that `Engine.lean` needs, for this table, and three rules of its own "
           "(`r_end`, `r_Z`, `r_ZJ`).  Proved for every count and every tape around them by `tools/py/bbtools/symtm.py` "
           "(the folder's `py/macro_rules.py` rewrites this file and explains the notation).")
    with open(os.path.join(lean, "Macro.lean"), "w") as f:
        f.write(symtm.rules_file("Machine", "H164391", th, doc))


if __name__ == "__main__":
    main()
