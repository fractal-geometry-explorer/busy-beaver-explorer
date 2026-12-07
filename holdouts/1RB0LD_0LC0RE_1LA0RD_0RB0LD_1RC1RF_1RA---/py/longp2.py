"""Generate lean/LongP2Rules.lean for 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA--- (usage: python3 py/longp2.py > lean/LongP2Rules.lean).

What the head does after a long P2 (C on a 0 at cell a, `1 1` at a+1, a+2, `1 1 0 1` at a-4 .. a-1): it adds 3 to the
low counter (4-cell digits 1000 = 0, 1010 = 1, least significant next to the window), and every wrap of the low
counter adds 3 to H (4-cell digits 0100 = 0, 0101 = 1, behind the marker 0110), the same carry as the overflow
rules of Events.lean.  When the carry stays inside H the head comes back to cell a in state C, on `1 1 1`, with
`1 0` to its left (a Good position, No111.lean).  One rule per residue, each for every number of carried ones:

* low has a 0 digit above the bits that carry (no wrap): 4 rules (low mod 4);
* low wraps once (low = 1^n 01, 1^n 10, 1^n 11, or the one digit 0): H + 3, 4 residues of H mod 4 each;
* low = the one digit 1 (wraps twice): H + 6, 8 residues of H mod 8;
* low empty (each of the three increments wraps): H + 9, 16 residues of H mod 16.

Each rule is proved by `bbtools.symtm.prove` along the symbolic trace (shift rules by `cross_l`/`cross_r`).  The file
ends with `p2Shape` (the disjunction of the start tapes left of the head) and `p2Shape_run` (each of them comes back).
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools.symtm import prove, rules_file, Config, left_term  # noqa: E402

M = "1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---"
D = {0: "1 0 0 0", 1: "1 0 1 0"}       # low digits
H = {0: "0 1 0 0", 1: "0 1 0 1"}       # H digits
MK = "0 1 1 0"
P = "1 1 0 1"                          # cells a-4 .. a-1


def bits(v, b):
    return [(v >> (b - 1 - i)) & 1 for i in range(b)]


def hword(bs):
    return " ".join(H[x] for x in bs)


def lword(bs):
    return " ".join(D[x] for x in bs)


def h_cases(add):
    """(name, start, end) for H + add, by residue of H mod 2^b (2^b > add); the carry case for every j."""
    b = max(1, add.bit_length())
    out = []
    for w in range(2 ** b):
        if w + add < 2 ** b:
            out.append((f"h{w}", hword(bits(w, b)), hword(bits(w + add, b))))
        else:
            out.append((f"h{w}", f"{H[0]} (0101)^j {hword(bits(w, b))}",
                        f"{H[1]} (0100)^j {hword(bits(w + add - 2 ** b, b))}"))
    return out


RULES = []
# no wrap: low has a 0 digit above the carry
RULES.append(("low00", f"{lword([0, 0])}", f"{lword([1, 1])}", None, "low = ...00: +3 inside the two lowest digits"))
for v, name in ((1, "low01"), (2, "low10"), (3, "low11")):
    RULES.append((name, f"{D[0]} (1010)^n {lword(bits(v, 2))}", f"{D[1]} (1000)^n {lword(bits(v + 3 - 4, 2))}", None,
                  f"low = ...0 1^n {v >> 1}{v & 1}: +3 with a carry over n + 2 digits"))
# low wraps once: H + 3
WRAP1 = [("w01", f"(1010)^n {lword([0, 1])}", f"(1000)^n {lword([0, 0])}", "low = 1^n 01"),
         ("w10", f"(1010)^n {lword([1, 0])}", f"(1000)^n {lword([0, 1])}", "low = 1^n 10"),
         ("w11", f"(1010)^n {lword([1, 1])}", f"(1000)^n {lword([1, 0])}", "low = 1^n 11"),
         ("w0", f"{D[0]}", f"{D[1]}", "low = 0 (one digit)")]
for ln, ls, le, ld in WRAP1:
    for hn, hs, he in h_cases(3):
        RULES.append((f"{ln}_{hn}", f"{hs} {MK} {ls}", f"{he} {MK} {le}", "H",
                      f"{ld}: low wraps once, H gets 3 (H = {hn[1:]} mod 4)"))
for hn, hs, he in h_cases(6):
    RULES.append((f"w1_{hn}", f"{hs} {MK} {D[1]}", f"{he} {MK} {D[0]}", "H",
                  f"low = 1 (one digit): low wraps twice, H gets 6 (H = {hn[1:]} mod 8)"))
for hn, hs, he in h_cases(9):
    RULES.append((f"e_{hn}", f"{hs} {MK}", f"{he} {MK}", "H",
                  f"low empty: each increment goes to H, H gets 9 (H = {hn[1:]} mod 16)"))


def build():
    thms, shapes = [], []
    for name, s, e, _, doc in RULES:
        start = f"L {s} {P} C> 0 1 1 R"
        end = f"L {e} {P} C> 1 1 1 R"
        text, fin = prove(M, "t_lp2_" + name, start, end, doc=doc, rotate=True, count_first=True, max_seg=40)
        assert fin.state == Config.parse(end).state
        thms.append(text)
        sc = Config.parse(start)
        vs = sorted(sc.vars())
        shapes.append((name, vs, left_term(sc.left)))
    return thms, shapes


def shape_defs(shapes):
    disj = []
    for name, vs, lt in shapes:
        disj.append(f"(∃ {' '.join(vs + ['L'])}, l = {lt})")
    out = ["/-- The tapes left of the head at a long P2 that the rules above cover. -/",
           "def p2Shape (l : Tape) : Prop :=", "  " + " ∨\n  ".join(disj), ""]
    out.append("/-- From each of them the head comes back to the window's first cell in C, on `1 1 1`, with `1 0` "
               "to its left. -/")
    out.append("theorem p2Shape_run (l R : Tape) (h : p2Shape l) : ∃ k l', 0 < k ∧ "
               "steps k ⟨l, cons false (cons true (cons true R)), .C⟩ = some ⟨l', cons true (cons true (cons true R)), .C⟩"
               " ∧ l' 0 = true ∧ l' 1 = false := by")
    pats = []
    for name, vs, lt in shapes:
        pats.append("⟨" + ", ".join(vs + ["L", "rfl"]) + "⟩")
    out.append("  rcases h with " + " | ".join(pats))
    for name, vs, lt in shapes:
        out.append(f"  · exact ⟨_, _, by omega, t_lp2_{name} {' '.join(vs + ['L', 'R'])}, rfl, rfl⟩")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    thms, shapes = build()
    sys.stdout.write(rules_file(
        "Machine", "H122751", thms + [shape_defs(shapes)],
        f"Long-P2 rules of {M}, generated by `py/longp2.py`; do not edit by hand.  After a long P2 the low counter "
        "gets 3 and each wrap of it gives H 3; while the carry stays inside H the head comes back in C."))
