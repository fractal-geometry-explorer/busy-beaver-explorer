"""Generate lean/MapRules.lean for 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: one symbolic rule per step kind of the
phase map (py/phasemap.py, lean/Map.lean).  Notation (tape order): a = 01, b = 0111, M = 0110101 (the sweep
marker), P1 = a^2 1 a^3, P2 = a^3 1 a^4 1 a^3, P3 = a^3 1 a^3 1 a^3 (the patches left between groups of b's).
Each theorem states the end configuration as the symbolic run reaches it (`bbtools.symtm.prove`); lean/Map.lean
rewrites it to the map's encoding.

usage: python3 maprules.py > ../lean/MapRules.lean
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools.machine import Machine  # noqa: E402
from bbtools.symtm import prove  # noqa: E402

M = "1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
NS = "H4905"

a, b, MK = "0 1", "0 1 1 1", "0 1 1 0 1 0 1"
P1 = "0 1 0 1 1 0 1 0 1 0 1"
P2 = "0 1 0 1 0 1 1 0 1 0 1 0 1 0 1 1 0 1 0 1 0 1"
P3 = "0 1 0 1 0 1 1 0 1 0 1 0 1 1 0 1 0 1 0 1"
SEP = "1 1 0"

RULES = [
    # round start, first block x0 (left blank)
    ("rA1o", "0^inf E> 0 1 (0101)^x+1 0 1 1 1 0 R", f"0^inf (0111)^x+1 {MK} D> R",
     "First block x0 = 2x+3, more blocks: the carry starts, b^(x+1) and the marker."),
    ("rA1e", "0^inf E> 0 1 (0101)^x+2 1 1 0 R", f"0^inf (0111)^x+1 {a} {a} {a} {a} 0 F> R",
     "First block x0 = 2x+4, more blocks: no carry, b^(x+1) a^4 and the stopped sweep."),
    ("rA1e2", "0^inf E> 0 1 0 1 0 1 1 1 0 R", f"0^inf {a} {a} {a} {a} 0 F> R",
     "First block 2, more blocks: no carry, a^4 and the stopped sweep."),
    ("rA0o", "0^inf E> 0 1 (0101)^x+2 0 1 0^inf", f"0^inf (0111)^x+3 {a} D> 0^inf",
     "A single block x0 = 2x+5: b^(x+3) a, the head at the right end."),
    ("rA0e", "0^inf E> 0 1 (0101)^x+2 0^inf", f"0^inf (0111)^x+1 {a} {a} 1 {a} 1 {a} D> 0^inf",
     "A single block x0 = 2x+4: b^(x+1) a^2 1 a 1 a, the head at the right end."),
    # the sweep in D-mode: L b M D>
    ("rPe", f"L {b} {MK} D> (0101)^y+2 {SEP} R", f"L {P1} (0111)^y+1 {MK} D> R",
     "Carry through an even block x = 2y+4: P1 b^(y+1), the marker moves on."),
    ("rP2", f"L {b} {MK} D> {a} {a} {SEP} R", f"L {P1} {MK} D> R",
     "Carry through the block 2: P1 and no b before the marker."),
    ("rP0", f"L {b} {MK} D> {SEP} R", f"L {b} {MK} 0 1 1 B> R",
     "An empty block with the carry: the B-mode."),
    ("rPo", f"L {b} {MK} D> (0101)^y+2 {a} {SEP} R", f"L {P1} (0111)^y+1 {a} {a} {a} {a} 0 F> R",
     "An odd block x = 2y+5 stops the carry: P1 b^(y+1) a^4."),
    ("rP3", f"L {b} {MK} D> {a} {a} {a} {SEP} R", f"L {P1} {a} {a} {a} {a} 0 F> R",
     "The block 3 stops the carry: P1 a^7 (a^2 1 a^7)."),
    ("rLe", f"L {b} {MK} D> (0101)^y+2 0^inf", f"L {P1} (0111)^y+2 {a} D> 0^inf",
     "The last block x = 2y+4 with the carry: P1 b^(y+2) a, the head at the right end."),
    ("rLo", f"L {b} {MK} D> (0101)^y+2 {a} 0^inf", f"L {P1} (0111)^y+1 {a} {a} 1 {a} 1 {a} D> 0^inf",
     "The last block x = 2y+5 with the carry: P1 b^(y+1) a^2 1 a 1 a."),
    # the sweep with no b before the marker: L b P1 M D>
    ("rNe", f"L {b} {P1} {MK} D> (0101)^y+3 {SEP} R", f"L {P2} (0111)^y+2 {MK} D> R",
     "Carry through an even block x = 2y+6 with no b before the marker: it borrows the b before P1."),
    ("rNo", f"L {b} {P1} {MK} D> (0101)^y+3 {a} {SEP} R", f"L {P2} (0111)^y+2 {a} {a} {a} {a} 0 F> R",
     "An odd block x = 2y+7 with no b before the marker: borrow, then stop."),
    # B-mode: L b b M 011 B>
    ("rBe", f"L {b} {b} {MK} 0 1 1 B> (0101)^y+3 {SEP} R", f"L {P3} (0111)^y+1 {a} {a} {a} {a} 0 F> R",
     "After an empty block, an even block x = 2y+6 stops the carry: P3 b^(y+1) a^4."),
    ("rBo", f"L {b} {b} {MK} 0 1 1 B> (0101)^y+3 {a} {SEP} R", f"L {P3} (0111)^y+2 {MK} D> R",
     "After an empty block, an odd block x = 2y+7 carries: P3 b^(y+2) and the marker."),
    ("rBLe", f"L {b} {b} {MK} 0 1 1 B> (0101)^y+3 0^inf", f"L {P3} (0111)^y+1 {a} {a} 1 {a} 1 {a} D> 0^inf",
     "After an empty block, the last block x = 2y+6: P3 b^(y+1) a^2 1 a 1 a."),
    ("rBLo", f"L {b} {b} {MK} 0 1 1 B> (0101)^y+3 {a} 0^inf", f"L {P3} (0111)^y+3 {a} D> 0^inf",
     "After an empty block, the last block x = 2y+7: P3 b^(y+3) a."),
    # the stopped sweep: L a^t 0 F>
    ("rFx", f"L 0 F> (01)^x {SEP} R", "L (01)^x 0 1 1 0 F> R",
     "The stopped sweep crosses a block: a^t 0 F> a^x 110  ->  a^(t+x+1) 1 0 F>."),
    ("rFL", "L 0 F> (01)^x 0^inf", "L (01)^x 0 1 D> 0^inf",
     "The stopped sweep crosses the last block: a^t 0 F> a^x  ->  a^(t+x+1) D>."),
    # return
    ("rTm", "L 1 (01)^p+2 E> 1 1 R", "L E> 1 1 (01)^p 1 1 0 0 1 R",
     "The return crosses a block: 1 a^(p+2) E> 11  ->  E> 11 a^p 110 a."),
    ("rTm1", "L 1 (01)^p+2 1 0 1 E> 1 1 R", "L E> 1 1 (01)^p 1 1 0 1 1 0 0 1 R",
     "The return crosses a block and a block 1: 1 a^(p+2) 1 a E> 11  ->  E> 11 a^p 110 110 a."),
    ("rT0e", "0^inf (0101)^p+1 E> 1 1 R", "0^inf E> 0 1 (0101)^p 1 1 0 0 1 R",
     "The return reaches the left end, first block 2p+2."),
    ("rT0o", "0^inf (0101)^p+1 0 1 E> 1 1 R", "0^inf E> 0 1 0 1 (0101)^p 1 1 0 0 1 R",
     "The return reaches the left end, first block 2p+3."),
    ("rT01e", "0^inf (0101)^p+1 1 0 1 E> 1 1 R", "0^inf E> 0 1 (0101)^p 1 1 0 1 1 0 0 1 R",
     "The return reaches the left end, first block 2p+2 and a block 1."),
    ("rT01o", "0^inf (0101)^p+1 0 1 1 0 1 E> 1 1 R", "0^inf E> 0 1 0 1 (0101)^p 1 1 0 1 1 0 0 1 R",
     "The return reaches the left end, first block 2p+3 and a block 1."),
    ("rRz", "L 1 (01)^q+1 D> 0^inf", "L E> 1 1 (01)^q+1 0^inf",
     "The return starts: 1 a^(q+1) D> at the right end  ->  E> 11 a^(q+1)."),
    ("rRzs", "0^inf (01)^x+1 D> 0^inf", "0^inf E> 0 1 (01)^x+1 0^inf",
     "A single block a^(x+1) with blank left: the next round starts."),
]


def main():
    m = Machine.parse(M)
    out = []
    bad = 0
    for name, start, end, doc in RULES:
        try:
            txt, fin = prove(m, name, start, end, doc=doc, max_seg=20)
        except Exception as e:
            print(f"!! {name}: {e}", file=sys.stderr)
            bad += 1
            continue
        print(f"-- {name}: {start}  ==>  {fin}   [{fin.steps}]", file=sys.stderr)
        out.append(txt)
    if bad:
        sys.exit(f"{bad} rules failed")
    head = (f"import Machine\n\n/-! Step rules of the phase map of {M} (generated by `py/maprules.py`; do not edit "
            f"by hand). -/\n\nnamespace {NS}\n\nopen TM\n\n")
    sys.stdout.write(head + "\n".join(out) + f"\nend {NS}\n")


if __name__ == "__main__":
    main()
