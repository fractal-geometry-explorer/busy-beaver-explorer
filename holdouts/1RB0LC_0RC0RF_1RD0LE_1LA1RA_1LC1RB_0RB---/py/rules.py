"""Generate ../lean/Rules.lean: the twelve shift rules of the same-table partner
1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC (its `py/rules.py`), carried to this machine, and three rules of this
machine's own sweeps (`OWN_RULES`).

This machine's table is the partner's read in a mirror with the states renamed (partner A, B, C, D, E, F are this
machine's D, A, B, F, C, E; `lean/Mirror.lean`, `is_mirror`).  Each rule below is the partner's rule with left and
right exchanged, the words reversed and the states renamed, and is proved again here for this machine, along a symbolic
run (tools/py/bbtools/symtm.py: single steps by `rfl`, shift rules by `TM.cross_r`/`TM.cross_l`).

usage: python3 rules.py > ../lean/Rules.lean        (python3 rules.py --check simulates every rule for n = 0..6)

Tapes are written left to right: `S>` is the head in state S on the next cell, `(w)^n` the word w repeated n times,
L and R any tape.
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "tools", "py"))
from bbtools.machine import Machine  # noqa: E402
from bbtools.symtm import ProofError, prove, rules_file  # noqa: E402

M = "1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---"
PARTNER = "1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC"
REN = dict(zip("ABCDEF", "DABFCE"))  # partner state -> this machine's state

# The partner's rules: (name, direction, state, word, head cell or None, word written).
PARTNER_RULES = [
    ("shift_E_0001_l", "l", "E", "0001", "0", "0111"),
    ("shift_C_0010_l", "l", "C", "0010", "0", "1110"),
    ("shift_D_01_l", "l", "D", "01", "0", "00"),
    ("shift_F_01_r", "r", "F", "01", None, "10"),
    ("shift_B_0100_l", "l", "B", "0100", "0", "1101"),
    ("shift_D_0110_l", "l", "D", "0110", "0", "0111"),
    ("shift_F_0111_r", "r", "F", "0111", None, "0010"),
    ("shift_C_10_l", "l", "C", "10", "1", "00"),
    ("shift_E_10_r", "r", "E", "10", None, "01"),
    ("shift_A_1000_l", "l", "A", "1000", "1", "1011"),
    ("shift_B_1001_l", "l", "B", "1001", "0", "1101"),
    ("shift_C_1100_l", "l", "C", "1100", "1", "1110"),
]


# Rules of this machine's own sweeps that the partner's list does not give (found with py/coverage.py: the two runs
# use different parts of the common table).
OWN_RULES = [
    ("shift_C_110_l", "L (110)^n C> 1 R", "L C> 1 (100)^n R", "C, on a 1, crosses (110)^n leftwards and leaves (100)^n: 7 steps a word."),
    ("shift_C_1110_l", "L (1110)^n C> 1 R", "L C> 1 (1000)^n R", "C, on a 1, crosses (1110)^n leftwards and leaves (1000)^n: 12 steps a word."),
    ("shift_A_0_l", "L (0)^n A> 1 R", "L A> 1 (1)^n R", "A, on a 1, crosses 0^n leftwards and leaves 1^n: 3 steps a cell."),
]


def all_rules():
    """(name, start, end, doc) of every rule of lean/Rules.lean."""
    return [r[:4] for r in carried()] + OWN_RULES


def carried():
    """This machine's rules: (name, start, end, doc, partner's name)."""
    out = []
    for pname, d, q, w, a, v in PARTNER_RULES:
        s = REN[q]
        if d == "l":  # the partner goes left over w, head cell a travelling along: here s goes right
            w2, v2 = w[::-1], v[::-1]
            name = f"shift_{s}_{a}_{w2}_r"
            out.append((name, f"L {s}> {a} ({w2})^n R", f"L ({v2})^n {s}> {a} R",
                        f"{s}, on a {a}, crosses ({w2})^n rightwards and leaves ({v2})^n.  The partner's `{pname}` in the mirror.", pname))
        else:  # the partner goes right over w: here s goes left, standing on the first cell of the mirrored word
            a2 = w[0]
            w2 = a2 + w[1:][::-1]
            v2 = v[::-1]
            name = f"shift_{s}_{w2}_l"
            out.append((name, f"L ({w2})^n {s}> {a2} R", f"L {s}> {a2} ({v2})^n R",
                        f"{s}, on a {a2}, crosses ({w2})^n leftwards and leaves ({v2})^n.  The partner's `{pname}` in the mirror.", pname))
    return out


def check():
    import random
    m = Machine.parse(M)
    bad = 0
    for name, a, b, _ in all_rules():
        for n in range(7):
            for _ in range(20):
                L = [random.randint(0, 1) for _ in range(6)]
                R = [random.randint(0, 1) for _ in range(6)]

                def cells(s):
                    left, right, st, cur = [], [], None, None
                    for tok in s.split():
                        if tok == "L":
                            cur = left; cur.extend(L)
                        elif tok == "R":
                            cur.extend(R)
                        elif tok.endswith(">"):
                            st = tok[0]; cur = right
                        elif tok.startswith("("):
                            w = tok[1:tok.index(")")]
                            cur.extend(int(c) for c in w * n)
                        else:
                            cur.extend(int(c) for c in tok)
                    return left, right, st
                l0, r0, s0 = cells(a)
                l1, r1, s1 = cells(b)
                tape = dict(enumerate(l0 + r0)); pos = len(l0); st = s0
                goal = (dict(enumerate(l1 + r1)), len(l1), s1)
                ok = False
                for _ in range(20 * n + 1):
                    if (tape, pos, st) == goal:
                        ok = True; break
                    if pos not in tape: break
                    t = m.table["ABCDEF".index(st)][tape[pos]]
                    if t is None: break
                    tape[pos], pos, st = t[0], pos + t[1], "ABCDEF"[t[2]] if isinstance(t[2], int) else t[2]
                if not ok:
                    bad += 1
        print(name, a, "->", b)
    print("mismatches:", bad)
    return bad


def by_induction(name, a, b, doc):
    """`L S> a (w)^n R` to `L (v)^n S> a R` when the head cell a cannot be bracketed into the word (symtm's
    `TM.cross_r` has no travelling cell on the right): one copy by `rfl`, then induction on n."""
    _, s, cell, w, _ = a.split()
    w = w[1:w.index(")")]
    v = b.split()[1]
    v = v[1:v.index(")")]
    m = Machine.parse(M)
    tape, pos, st, k = dict(enumerate(cell + w + "0")), 0, s[0], 0   # steps of one copy
    tape = {i: int(c) for i, c in tape.items()}
    while not (pos == len(w) and st == s[0] and k > 0):
        t = m.table["ABCDEF".index(st)][tape[pos]]
        tape[pos], pos, st, k = t[0], pos + t[1], "ABCDEF"[t[2]], k + 1
    bl = lambda x: "[" + ", ".join("true" if c == "1" else "false" for c in x) + "]"  # noqa: E731
    c, W, V, q = ("true" if cell == "1" else "false"), bl(w), bl(v[::-1]), s[0]
    return f"""/-- {doc} -/
theorem {name} (n : Nat) (L R : Tape) :
    steps ({k} * n) ⟨L, cons {c} (rep (n) {W} (R)), .{q}⟩ = some ⟨rep (n) {V} (L), cons {c} (R), .{q}⟩ := by
  have c0 : ∀ L R : Tape, steps {k} ⟨L, cons {c} (app {W} R), .{q}⟩ = some ⟨app {V} L, cons {c} R, .{q}⟩ := fun _ _ => rfl
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    have h₂ := ih (app {V} L)
    rw [rep_app_comm] at h₂
    exact steps_congr trans (a := {k} + {k} * n) (by omega) (steps_seq trans (c0 L (rep n {W} R)) h₂)
"""


def main():
    if "--check" in sys.argv:
        sys.exit(1 if check() else 0)
    ths = []
    for name, a, b, doc in all_rules():
        try:
            ths.append(prove(M, name, a, b, doc=doc, rotate=True)[0])
        except ProofError:
            ths.append(by_induction(name, a, b, doc))
    sys.stdout.write(rules_file("Machine", "H104920", ths,
                                f"Rules of {M}: the twelve shift rules of its same-table partner {PARTNER}, mirrored, and three more of its own sweeps.  Generated by `py/rules.py`; do not edit by hand."))


if __name__ == "__main__":
    main()
