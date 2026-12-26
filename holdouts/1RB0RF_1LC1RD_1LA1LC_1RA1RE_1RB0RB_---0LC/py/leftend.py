"""Generate lean/LeftEnd.lean for 1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC: every visit to the left end over a gap of at least
12 cells, as a rule for all lengths (tools/py/bbtools/symtm.py).

usage (from the repository root): python3 holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/py/leftend.py > holdouts/1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC/lean/LeftEnd.lean

A configuration [e; S; t; g] is the tape  1^(3e) 0, then 1^(3k+2) 0 for every k in S, then 1^(3t+1), with the head in state D on the
first of g blanks.  A frame (n, g) is 1^n 0^g.  README.md has the table of the rules.
"""
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
import bbtools.symtm as symtm  # noqa: E402

symtm.MAX_CARRY = 8
M = "1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC"
NS = "H103931"
GAP, LEFT = 12, 14  # blanks written out right of the head and left of the first block

# name, tape left of the head before, after, what stands right of the head after, variables split into 0 and v+1, comment
RULES = [
    ("e1", "111 0 1 (111)^t", "111 0 110 110 (110)^t 1", "0" * 9, "",
     "[1; ; t; g] -> [1; 0^(t+2); 0; g-3]"),
    ("e3", "111111 111 0 1 (111)^t", "111 0 110 110 110 1", "000000 11 (111)^t" + " 0" * 9, "",
     "[3; ; t; g] -> [1; 0,0,0; 0; 6] and the frame (3t+2, g-3)"),
    ("e5", "(111111)^q+2 111 0 1 (111)^t", "111111 111 0 110 110 1", "0000 (000000)^q 1111 (111)^t" + " 0" * 9, "",
     "e = 2q+5: [e; ; t; g] -> [3; 0,0; 0; 3e-11] and the frame (3t+4, g-3)"),
    ("s0", "(111111)^q 111 0 110 1 111 111 (111)^t", "(111111)^q 111111 111 0 110 110 (110)^t 1", "0" * 9, "",
     "e = 2q+1: [e; 0; t+2; g] -> [e+2; 0^(t+2); 0; g-3]"),
    ("e1_s0_t0", "111 0 110 1", "111 0 110 110 110 1", "000000 11" + " 0" * 6, "",
     "[1; 0; 0; g] -> [1; 0,0,0; 0; 6] and the frame (2, g-6)"),
    ("s0_t0", "(111111)^q 111111 111 0 110 1", "111111 111 0 110 110 1", "0000 (000000)^q 1111" + " 0" * 6, "q",
     "e = 2q+3: [e; 0; 0; g] -> [3; 0,0; 0; 3e-5] and the frame (4, g-6)"),
    ("s0_t1", "(111111)^q 111 0 110 1 111", "111111 111 0 110 110 1", "0000 (000000)^q 1111" + " 0" * 3, "q",
     "e = 2q+1: [e; 0; 1; g] -> [3; 0,0; 0; 3e+1] and the frame (4, g-9)"),
    ("e1_s1_t0", "111 0 111110 1", "111 0 110 110 1 111", "00 1111111" + " 0" * 7, "",
     "[1; 1; 0; g] -> [1; 0,0; 1; 2] and the frame (7, g-5)"),
    ("e1_s1_t1", "111 0 111110 1 111", "111 0 110 110 110 1 111", "00000 1111" + " 0" * 7, "",
     "[1; 1; 1; g] -> [1; 0,0,0; 1; 5] and the frame (4, g-5)"),
    ("e1_s1_t2", "111 0 111110 1 111 111", "111 0 110 110 110 110 1 111 111", "00 1111" + " 0" * 7, "",
     "[1; 1; 2; g] -> [1; 0,0,0,0; 2; 2] and the frame (4, g-5)"),
    ("e1_s1", "111 0 111110 1 111 111 111 (111)^t", "111 0 110 110 110 110 111110 (110)^t 1 111", "00 1111" + " 0" * 7, "t",
     "[1; 1; t+3; g] -> [1; 0,0,0,0,1,0^t; 1; 2] and the frame (4, g-5)"),
    ("e1_s2", "111 0 111111110 1 (111)^t", "111 0 110 110 110 1 111", "000 11 (111)^t" + " 0" * 9, "",
     "[1; 2; t; g] -> [1; 0,0,0; 1; 3] and the frame (3t+2, g-3)"),
    ("e1_s3", "111 0 111111111 (111)^m 110 1 (111)^t", "111 0 110 110 110 110 1", "0000 (000)^m 1111 (111)^t" + " 0" * 9, "",
     "k = m+3: [1; k; t; g] -> [1; 0,0,0,0; 0; 3k-5] and the frame (3t+4, g-3)"),
    ("e3_s1", "111111 111 0 111110 1 (111)^t", "111111 111 0 110 110 1", "0000 111111 (111)^t" + " 0" * 9, "",
     "[3; 1; t; g] -> [3; 0,0; 0; 4] and the frame (3t+6, g-3)"),
    ("s1", "(111111)^q 111111 111111 111 0 111110 1 (111)^t", "111 0 110 110 110 (110110)^q 1 111", "0" * 9 + " 11 (111)^t" + " 0" * 9, "q",
     "e = 2q+5: [e; 1; t; g] -> [1; 0^(e-2); 1; 9] and the frame (3t+2, g-3)"),
    ("s2", "(111111)^q 111111 111 0 111 111 (111)^m 110 1 (111)^t", "111 0 110 110 (110110)^q 1 111 111",
     "0000 (000)^m 1111 (111)^t" + " 0" * 9, "q",
     "e = 2q+3, k = m+2: [e; k; t; g] -> [1; 0^(e-1); 2; 3k-2] and the frame (3t+4, g-3)"),
]


def split(text, v, w):
    """The tape with v replaced by 0 (w = 0) or v+1 (w = 1)."""
    out = []
    for p in text.split():
        m = re.match(r"\((\d+)\)\^(.*)$", p)
        e = symtm.parse_lin(m[2]) if m else None
        if e is None or v not in e.vars():
            out.append(p)
        elif w:
            out.append(f"({m[1]})^{v}+{e.k + 1}")
        else:
            out += [m[1]] * e.k
    return " ".join(out)


def length(text):
    n = symtm.Lin(0)
    for t in symtm.tokens(text):
        n = n + (len(t.word) * t.n if isinstance(t, symtm.Rep) else symtm.Lin(1))
    return n


def theorem(name, a, l, r, doc):
    d = length(l) + length(r) - length(a) - symtm.Lin(GAP)  # new cells on the left
    assert not d.vars()
    start = f"L {'0' * LEFT} {a} D> {'0' * GAP} R"
    end = f"L {'0' * (LEFT - d.k)} {l} D> {r} R"
    try:
        return symtm.prove(M, name, start, end, doc=doc, max_seg=40)[0]
    except symtm.ProofError:
        return symtm.prove(M, name, start, end, doc=doc, rotate=True, max_seg=40)[0]


def main():
    ths = []
    for name, a, l, r, v, doc in RULES:
        if not v:
            ths.append(theorem(name, a, l, r, doc))
            continue
        for w in (0, 1):
            ths.append(theorem(name + ("_succ" if w else "_zero"), *(split(x, v, w) for x in (a, l, r)),
                               f"{doc} (case {v} = {'0' if w == 0 else v + '+1'})"))
    ths.append(symtm.prove(M, "lone_one", "L D> 0 1 0 R", "L 1 0 F> 0 R",
                           doc="A gap of one blank before a single 1 leads to the halt F0.")[0])
    sys.stdout.write(symtm.rules_file("Machine", NS, ths, f"The visits to the left end of {M}, generated by `py/leftend.py`; "
                                      "do not edit by hand. A configuration is [first block / 3; list; tail; gap]."))


if __name__ == "__main__":
    main()
