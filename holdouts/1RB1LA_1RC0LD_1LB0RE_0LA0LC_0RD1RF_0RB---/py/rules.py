"""Writes lean/Rules.lean: the round rules of 1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---, proved by
tools/py/bbtools/symtm.py (`prove`) for every value of the variables and every tape L to the left.

Notation (README, "Level rules"): t = 110, D = 0 t^2 1 0 1 0, a snapshot is the tape with the head in E on the
blank cell right of it (`E> 0^inf`).  One round = from one snapshot to the next.

usage: python3 py/rules.py > lean/Rules.lean
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/py"))
from bbtools.symtm import prove, rules_file  # noqa: E402

M = "1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---"
NS = "H162730"
D = "0 110 110 1 0 1 0"


def T(v, k=0):
    return f"(110)^{v}+{k}" if k else f"(110)^{v}"


RULES = [
    ('drift_one',
     f"L {T('a', 1)} 1 {T('b')} {D} {T('c', 2)} E> 0^inf",
     f"L {T('a', 1)} 0 {T('b', 2)} {D} {T('c', 1)} E> 0^inf",
     "Marker drift, first half (one round): the marker 1 turns into 0; the defect D moves right by 2 t, "
     "the reservoir loses one t."),
    ('drift_zero',
     f"L {T('a', 1)} 0 {T('b')} {D} {T('c', 2)} E> 0^inf",
     f"L {T('a')} 1 {T('b', 3)} {D} {T('c', 1)} E> 0^inf",
     "Marker drift, second half (one round): the marker eats one t of the frozen run on its left."),
    ('drift_one_nod',
     f"L {T('a', 1)} 1 {T('b')} E> 0^inf",
     f"L {T('a', 1)} 0 {T('b', 1)} E> 0^inf",
     "Marker drift with no defect to its right, first half."),
    ('drift_zero_nod',
     f"L {T('a', 1)} 0 {T('b')} E> 0^inf",
     f"L {T('a')} 1 {T('b', 2)} E> 0^inf",
     "Marker drift with no defect to its right, second half."),
    ('generator',
     f"0^inf 1 0 110 1 0 1 0 {T('x', 12)} {D} {T('c', 12)} E> 0^inf",
     f"0^inf 1 0 110 1 0 1 0 (110)^13 {D} {T('x', 12)} {D} {T('c', 6)} E> 0^inf",
     "The generator (six rounds): a new unit t^13 D at the left end, six t of the reservoir spent."),
    ('passage',
     f"L {T('y', 8)} {D} 0 {T('b', 10)} {D} {T('c', 18)} E> 0^inf",
     f"L {T('y')} 0 (110)^18 {D} {T('b', 18)} {D} {T('c', 9)} E> 0^inf",
     "Passage (nine rounds): the marker crosses a frozen D, which comes out on its right as an active D; "
     "the marker continues 8 t into the next frozen run."),
    ('passage_nod',
     f"L {T('y', 8)} {D} 0 {T('b', 10)} E> 0^inf",
     f"L {T('y')} 0 (110)^18 {D} {T('b', 9)} E> 0^inf",
     "Passage with no active defect on the right (the first one of an epoch): the run on the right becomes "
     "the reservoir."),
    ('birth_zero',
     f"L {T('a', 1)} 0 {T('b')} {D} {T('z', 4)} {D} E> 0^inf",
     f"L {T('a')} 0 {T('b', 5)} {D} {T('z', 4)} 0 110 110 E> 0^inf",
     "Birth (one round, two sweeps): the reservoir is empty, the last D becomes a new marker 0 t^2; the old "
     "marker takes two drift steps and is frozen."),
    ('birth_one',
     f"L {T('a', 1)} 1 {T('b')} {D} {T('z', 4)} {D} E> 0^inf",
     f"L {T('a')} 1 {T('b', 5)} {D} {T('z', 4)} 0 110 110 E> 0^inf",
     "Birth with the old marker in its other phase."),
    ('merge_one_one',
     f"L {T('a', 1)} 1 1 {T('b')} {D} {T('c', 2)} E> 0^inf",
     f"L {T('a', 1)} 1 0 {T('b', 2)} {D} {T('c', 1)} E> 0^inf",
     "Merge: the marker 1 reaches a frozen marker 1 and they become the fast marker 1 0."),
    ('merge_zero_one',
     f"L {T('a', 1)} 0 1 {T('b')} {D} {T('c', 2)} E> 0^inf",
     f"L {T('a', 1)} 0 0 {T('b', 2)} {D} {T('c', 1)} E> 0^inf",
     "Merge with a frozen marker 0, first round."),
    ('merge_zero_zero',
     f"L {T('a', 1)} 0 0 {T('b')} {D} {T('c', 2)} E> 0^inf",
     f"L {T('a', 1)} 1 0 {T('b', 2)} {D} {T('c', 1)} E> 0^inf",
     "Merge with a frozen marker 0, second round: the fast marker 1 0."),
    ('fast',
     f"L {T('a', 2)} 1 0 {T('b')} {D} {T('c', 2)} E> 0^inf",
     f"L {T('a')} 1 0 {T('b', 4)} {D} {T('c', 1)} E> 0^inf",
     "The fast marker eats two t per round."),
    ('fast_end_odd',
     f"L {T('y')} {D} 110 1 0 {T('b')} {D} {T('c', 4)} E> 0^inf",
     f"L {T('y')} 0 {T('b', 9)} {D} {T('c', 2)} E> 0^inf",
     "The fast marker reaches a frozen D with one t left (two rounds): the D is destroyed and a slow marker 0 "
     "goes on into the run on its left."),
    ('fast_end_even',
     f"L {T('y')} {D} 1 0 {T('b', 8)} {D} {T('c', 8)} E> 0^inf",
     f"L {T('y')} 0 0 (110)^8 {D} {T('b', 8)} {D} {T('c', 4)} E> 0^inf",
     "The fast marker reaches a frozen D with no t left (four rounds): the D comes out on the right, active, "
     "and the wall is again a merge 0 0 with the run on the left."),
    ('halt_shape',
     "L B> 0 1 1 1 R",
     "L 1 0 1 F> 1 R",
     "The only way to a halt: F is entered only from E reading 1, E only from C reading 1, and C moving right only "
     "from B reading 0; so a halt is B reading 0 followed by 1 1 1, three steps before F reads the last 1."),
]

if __name__ == "__main__":
    thms = [prove(M, n, s, e, doc=d, count_first=True, max_seg=400)[0] for n, s, e, d in RULES]
    thms.append("/-- F reading a 1 halts (the end of `halt_shape`). -/\n"
                "theorem halt_after_shape (L R : Tape) : step ⟨L, cons true R, .F⟩ = none := rfl\n")
    print(rules_file("Machine", NS, thms,
                     f"# {M}: the round rules of the nested counter\n\n"
                     "Generated by `py/rules.py` with `tools/py/bbtools/symtm.py`; every rule holds for all values of "
                     "the variables and every tape `L`.  t = 110 is the word `[false, true, true]` read leftwards "
                     "(`rep n [false, true, true] L` is L followed by t^n), D = 0 t^2 1 0 1 0.").replace(
        "open TM\n", "open TM\n\nset_option maxRecDepth 100000\n", 1))
