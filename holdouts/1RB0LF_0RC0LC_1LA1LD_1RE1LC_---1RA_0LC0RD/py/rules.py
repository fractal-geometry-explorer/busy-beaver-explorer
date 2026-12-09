"""Generate lean/Walls.lean: the local rules of the wall model of 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD,
proved by bbtools.symtm (symbolic runs: rfl steps, TM.cross_l / TM.cross_r and omega).

usage: python3 py/rules.py > lean/Walls.lean

Forms (w = 0101111, c = 0111110):  right-mover  L w^k 010111 B> R ;  left-mover  L w^k F> 0 R.
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
sys.path.insert(0, HERE)
from bbtools.symtm import prove, rules_file  # noqa: E402
from model import WALLS, KIND, NEED, XLIT  # noqa: E402

M = "1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD"
sp = lambda s: " ".join(s)
C = sp("0111110")


def rule_list():
    R = []
    R.append(("right_end", f"L {sp('010111')} B> 0^inf", f"L F> 0 {C} 0^inf",
              "The right end: the head bounces and the tape grows by one cell; one converted block is left."))
    R.append(("lm_cross", "L (0101111)^n F> 0 R", "L F> 0 (0111110)^n R",
              "The left-mover crosses n blocks of w = 0101111, converting them to c = 0111110 (7 steps each)."))
    R.append(("rm_cross", f"L {sp('010111')} B> (0111110)^n R", f"L {sp('010111')} (1010111)^n B> R",
              "The right-mover crosses n converted blocks, turning them back into w (13 steps each)."))
    for s, W in enumerate(WALLS):
        if KIND[s] == "T":
            X = XLIT[s]
            end = f"L F> 0 (0111110)^a {sp(X)} {C} R"
            doc = f"Wall s{s} = {W} transmits: the left-mover passes it and the run on its left; it is left as {X}."
        else:
            end = None
            doc = f"Wall s{s} = {W} reflects: the head turns and leaves as a right-mover; the wall becomes s{(s+1)%10}."
        R.append((f"wall_s{s}", f"L (0101111)^a+{NEED[s]} {sp(W)} F> 0 {C} R", end, doc))
    for s, X in XLIT.items():
        R.append((f"xcross_s{s}", f"L {sp('010111')} B> {sp(X)} {C} R", None,
                  f"The right-mover crosses the converted wall {X} (left by s{s}); the wall becomes s{(s+1)%10}."))
    R.append(("lam_1101", f"0^inf {sp('1101')} F> 0 {C} R", None,
              "The left end 1101 reflects and becomes 111111."))
    R.append(("lam_111101111", f"0^inf {sp('111101111')} F> 0 {C} R", None,
              "The left end 111101111 reflects and becomes 1101."))
    return R


def main():
    from discover import final
    ths = []
    for name, start, end, doc in rule_list():
        if end is None:
            c = final(start)       # the run until it touches the context R
            end = str(c)
        txt, fin = prove(M, name, start, end, doc=doc, rotate=False, count_first=True, max_seg=40)
        ths.append(txt)
    doc = ("# The wall model of 1RB0LF_0RC0LC_1LA1LD_1RE1LC_---1RA_0LC0RD\n\n"
           "Local rules, each proved for every count and every surrounding tape (`L`, `R`).  Written by "
           "`py/rules.py` (bbtools.symtm: a trace of a symbolic run, checked by the kernel).\n\n"
           "w = 0101111 (left tape words are written nearest first in Lean), c = 0111110.  Right-mover: "
           "`L w^k 010111 B> R`; left-mover: `L w^k F> 0 R`.  Walls: s0 01011, s1 01111, s2 0101101, s3 11, s4 01, "
           "s5 1111, s6 0101, s7 011111, s8 1, s9 011; s0, s3, s5 transmit the left-mover, the others reflect it.")
    print(rules_file("Machine", "H66058", ths, doc))


if __name__ == "__main__":
    main()
