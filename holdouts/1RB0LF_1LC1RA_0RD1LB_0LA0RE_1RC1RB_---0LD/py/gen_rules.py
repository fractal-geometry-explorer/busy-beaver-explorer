"""Writes lean/Rules.lean: cell rules of 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD, each proved from a symbolic trace
by bbtools.symtm.prove (Lean checks them).  usage: python3 gen_rules.py > ../lean/Rules.lean ; python3 gen_rules.py list > ../lean/ListRules.lean"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/py"))
from bbtools.symtm import prove, rules_file

M = "1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD"
RULES = [
    ("bounce", "one bounce at the right end: the marker `1 0 0 0` moves one unit left, the right end gains two units",
     "L 1 0 0 1 0 0 1 0 0 0 1 0 0 1 0 0 E> 0 0 (100)^m 1 0^inf",
     "L 1 0 0 1 0 0 0 1 0 0 1 0 0 E> 0 0 1 0 0 1 (001)^m 0 0 1 0^inf"),
]
# the rules behind the map on lists (lean/ListMap.lean): numbers J, N, ... on the left are blocks 0 (001)^J
LIST_RULES = [
    ("lCount", "the last number N on the left drops by one, J grows by 3, one gap 6 is used up",
     "L 0 0 1 0 (001)^J 0 0 1 C> 0 0 0 0 1 0 R",
     "L 0 (001)^J 0 0 1 0 0 1 0 0 1 0 0 1 C> R"),
    ("lPushS", "the run is used up, separator S follows",
     "L 1 C> 0 1 1 0 0 0 0 0 1 0 R",
     "L 1 0 0 0 1 0 0 1 0 0 1 C> R"),
    ("lPushT", "the run is used up, separator T follows",
     "L 1 C> 0 1 1 1 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 R",
     "L 1 0 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 C> R"),
    ("lPopS", "N = 0, J odd: the stretch of J units becomes gaps of 6 and the separator S",
     "L 0 0 (001001)^i 0 0 1 C> 0 0 0 0 1 0 0 0 0 0 1 0 0 0 0 0 1 0 R",
     "L 0 0 0 1 A> 1 1 (000001)^i 0 0 0 0 0 1 0 0 1 1 0 0 0 0 0 1 0 R"),
    ("lPopT", "N = 0, J even: the same with the separator T",
     "L 0 0 (001001)^i 0 0 1 0 0 1 C> 0 0 0 0 1 0 0 0 0 0 1 0 0 0 0 0 1 0 R",
     "L 0 0 0 1 A> 1 1 (000001)^i 0 0 1 1 1 1 1 0 0 1 0 0 1 0 0 1 0 0 1 0 R"),
    ("lTailA", "only the tail a is left",
     "L 1 C> 0 1 0^inf",
     "L 1 0 0 1 0 D> 0 0^inf"),
    ("lTailB", "only the tail b is left",
     "L 1 C> 0 1 1 1 1 1 0 0 1 0 0 1 0^inf",
     "L 1 0 0 0 1 0 0 1 0 0 1 0 0 1 0 D> 0 0^inf"),
    ("lBounce", "one bounce at the right end: N drops by one, J grows by 2",
     "L 0 0 1 0 (001)^m 0 0 1 0 D> 0 0^inf",
     "L 0 (001)^m 0 0 1 0 0 1 0 0 1 0 D> 0 0^inf"),
    ("lEndOdd", "after the bounces, J odd",
     "L 0 0 (001001)^i 0 0 1 0 0 1 0 0 1 0 D> 0 0^inf",
     "L 0 0 0 1 A> 1 1 (000001)^i 0 0 1 1 1 1 1 0 0 1 0 0 1 0^inf"),
    ("lEndEven", "after the bounces, J even",
     "L 0 0 (001001)^i 0 0 1 0 0 1 0 D> 0 0^inf",
     "L 0 0 0 1 A> 1 1 (000001)^i 0 0 0 0 0 1 0 0 1 0^inf"),
    ("lOneOdd", "N = 0, one gap 6 and the tail a are left, J odd",
     "L 0 0 (001001)^i 0 0 1 C> 0 0 0 0 1 0 0 1 0^inf",
     "L 0 0 0 1 A> 1 1 (000001)^i 0 0 1 1 1 1 1 0 0 1 0 0 1 0^inf"),
    ("lOneEven", "the same, J even",
     "L 0 0 (001001)^i 0 0 1 0 0 1 C> 0 0 0 0 1 0 0 1 0^inf",
     "L 0 0 0 1 A> 1 1 (000001)^i 0 0 0 0 0 1 0 0 0 0 0 1 0 0 1 0^inf"),
    ("lPopZ", "end of a pop: the next number on the left is not 0",
     "L 0 0 1 0 0 0 1 A> 1 1 0 R",
     "L 0 0 0 1 0 0 1 0 0 1 C> R"),
    ("lRefZ", "end of a pop: the next number on the left is 0",
     "L 0 0 0 0 1 A> 1 1 0 0 0 0 0 1 0 0 0 0 0 1 0 R",
     "L 0 0 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 0 0 1 C> R"),
]
if __name__ == "__main__":
    lists = sys.argv[1:] == ["list"]
    thms = []
    for name, doc, a, b in (LIST_RULES if lists else RULES):
        txt, fin = prove(M, name, a, b, doc=doc, rotate=True, max_seg=30 if lists else None)
        thms.append(txt)
    print(rules_file("Machine", "H69875", thms,
                     "# 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD: the cell rules" +
                     (" of the map on lists" if lists else "") + "\n\nWritten by `py/gen_rules.py` "
                     "(`bbtools.symtm.prove`); every theorem is a chain of `rfl` steps and shift rules."), end="")
