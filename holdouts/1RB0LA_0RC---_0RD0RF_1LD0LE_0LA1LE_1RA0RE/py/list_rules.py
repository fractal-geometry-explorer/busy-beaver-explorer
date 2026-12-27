"""Writes lean/ListRules.lean: the cell rules behind the map on lists (lean/ListMap.lean), each proved from a symbolic
trace by bbtools.symtm.prove (Lean checks them).  usage: python3 list_rules.py > ../lean/ListRules.lean"""
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/py"))
from bbtools.symtm import prove, rules_file  # noqa: E402

M = "1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE"
RULES = [
    ("mPop0", "a single 1 on the left, first block empty",
     "L 0 (1)^k 0 1 E> 0 0 R", "L E> 0 (1)^k 0 1 1 1 R"),
    ("mPopP", "a single 1 on the left, first block a + 1",
     "L 0 (1)^k 0 1 E> 0 1 (1)^a 0 R", "L E> 0 (1)^k 1 (1)^a 0 1 1 1 R"),
    ("mSplit", "two 1s on the left",
     "L 0 (1)^k 0 1 1 E> 0 R", "L E> 0 (1)^k 0 1 1 1 R"),
    ("mSplit3", "j + 3 1s on the left",
     "L 0 (1)^k 0 1 1 1 (1)^j E> 0 R", "L E> 0 (1)^k 0 1 1 1 0 (0)^j R"),
    ("mOpen", "no 1 on the left: a sweep begins",
     "L 0 E> 0 R", "L 1 0 C> R"),
    ("mPair", "two 1s of a block of at least 3 are swept",
     "L 0 C> 1 1 1 R", "L 0 1 0 C> 1 R"),
    ("mCross", "the last two 1s of a block: the sweep goes on",
     "L 0 C> 1 1 0 R", "L 0 0 1 0 C> R"),
    ("mStop1", "the last single 1 of a block, next block 1: the sweep ends",
     "L 1 0 C> 1 0 1 0 R", "L 1 E> 0 0 1 1 1 R"),
    ("mStop2", "the last single 1 of a block, next block 2: the sweep ends",
     "L 1 0 C> 1 0 1 1 0 R", "L 1 E> 0 1 0 1 1 1 R"),
    ("mStop3", "the last single 1 of a block, next block a + 3: the sweep ends",
     "L 1 0 C> 1 0 (1)^a+3 0 R", "L 1 E> 0 (1)^a+2 0 1 1 1 R"),
    ("mEdge", "the last single 1 of a block, then two empty blocks",
     "L 0 C> 1 0 0 0 R", "L 0 0 1 1 0 C> R"),
    ("mMerge0", "the block is empty, and the next one too",
     "L 0 (1)^x 1 0 C> 0 0 R", "L E> 0 (1)^x 0 1 1 1 R"),
    ("mMergeP", "the block is empty, the next one is a + 1",
     "L 0 (1)^x 1 0 C> 0 1 (1)^a 0 R", "L E> 0 (1)^x 1 (1)^a 0 1 1 1 R"),
]
# runs that are split into the cases 0 and + 1
SPLIT = {"k": ("mPop0", "mSplit"), "x": ("mMerge0",), "a": ("mPopP", "mMergeP"), "j": ("mSplit3",)}


def cases(rules):
    """Where the head would come to rest inside a run that may be empty, the rule is written twice: run 0 (Z) and
    run + 1 (S)."""
    out = [r for r in rules]
    for var, names in SPLIT.items():
        new = []
        for name, doc, a, b in out:
            if not name.startswith(names):
                new.append((name, doc, a, b))
                continue
            run = f"(0)^{var}" if var == "j" else f"(1)^{var}"
            one = f"(1)^{var}"
            new.append((name + "Z", f"{doc} ({var} = 0)", a.replace(one + " ", ""), b.replace(run + " ", "")))
            if var == "a":  # the pair of 0s runs through this block, which is kept as one run of a + 2
                a1, b1 = a.replace("1 (1)^a", "(1)^a+2"), b.replace("(1)^a", "(1)^a+1")
            else:
                a1, b1 = a.replace(one, one + " 1"), b.replace(run, run + " " + run[1])
            new.append((name + "S", f"{doc} ({var} + 1)", a1, b1))
        out = new
    return out


if __name__ == "__main__":
    thms = [prove(M, name, a, b, doc=doc, rotate=True, max_seg=30)[0] for name, doc, a, b in cases(RULES)]
    print(rules_file("Machine", "H25624", thms,
                     f"# {M}: the cell rules of the map on lists\n\nWritten by `py/list_rules.py` "
                     "(`bbtools.symtm.prove`); every theorem is a chain of `rfl` steps and shift rules."), end="")
