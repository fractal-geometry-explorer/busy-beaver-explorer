"""Write lean/NeedsWord.lean: a run from blank tape can halt only if one short word stands on its tape at its last visit of
one end.  Checked by the kernel against tools/lean/TM/NeedsWord.lean.

The set is the closure of gen_four_ones.py, started from the end on every tape without the word; the numbers of cells kept
left and right of the head are the ones that give the fewest situations.

usage: python3 tools/foursweep/gen_needs_word.py [MACHINE...]      (all)
"""
import collections
import os
import re
import sys

from gen_four_ones import HOLD, Halts, closure, rules, tree, wrap

# machine: (is the end the right one, state there, symbol under the head, word read from the head on, away from the end)
MACHINES = {
    "1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD": (False, "D", 1, "00001"),
    "1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---": (False, "D", 1, "111"),
    "1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---": (True, "C", 1, "111"),
    "1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---": (True, "A", 0, "110110"),
    "1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---": (True, "A", 0, "01101"),
    "1RB0RD_1LC0RA_1LA0LB_1RE0LC_1LD1RF_0RB---": (True, "B", 1, "1111"),
    "1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE": (False, "C", 0, "010"),
    "1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB": (False, "D", 1, "1111"),
}

TEXT = """import Machine
import TM.NeedsWord

/-! # {tm}: a halt needs {word} on the tape

Written by `tools/foursweep/gen_needs_word.py`: a certificate with {size} situations, checked by the kernel against
`TM.NeedsWord`.  `halt_needs_word`: if the run from blank tape halts, then it visits the {side} end (state {home} on a {head},
blank tape beyond), and at the last visit {word} stands on the tape, read {way}. -/

namespace {ns}

open TM OneSweep
open TM.Untouched (Tree)

{mirror}{defs}

def cert : Cert St where
  a := {a}
  b := {b}
  gl := gramsL
  gr := gramsR
  hd := {hd}
  conf q h := match q, h with
{conf}

/-- The word a halt needs: {word}. -/
def needed : List Bool := [{bits}]

{oks}

theorem cert_ok : ∀ q, cert.check {tab} .{home} q = true
{arms}

{start}
theorem cert_start : cert.start {tab} .{home} {hd} (lacksNear needed {hd}) (lacks needed) = true := by decide +kernel

{start}
theorem cert_blank : cert.start {tab} .A false onlyBlank onlyBlank = true := by decide +kernel

/-- If the run from blank tape halts after `n` steps, then at its last visit of the {side} end, after `m` steps, {word}
stands on the tape, read {way}. -/
theorem halt_needs_word {{n : Nat}} {{d : Config}} (hs : steps n init = some d) (hh : step d = none) :
    ∃ m e, m ≤ n ∧ steps m init = some e ∧ {end_} .{home} {hd} e ∧ Occurs needed {tape} ∧
      ∀ k x, 0 < k → k ≤ n - m → steps k e = some x → ¬ {end_} .{home} {hd} x :=
  {proof}

end {ns}
"""
MIRROR = """/-- The table with left and right exchanged. -/
def mirrored : St → Bool → Option (Bool × Dir × St)
{rows}

theorem mirrored_ok : ∀ q b, trans q b = (mirrored q b).map (fun t => (t.1, t.2.1.flip, t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

"""
RAISE = "set_option maxRecDepth 100000 in"


def smallest(tm, mirror, home, head, word):
    best = None
    for total in range(8, 17):
        for A in range(3, total - 3):
            B = total - A
            if B + 1 < len(word):
                continue
            try:
                seen, far = closure(lambda s: word not in s, lambda s: word not in str(head) + s, True, A, B,
                                    rules(tm, mirror), "ABCDEF".index(home), head)
            except Halts:
                continue
            if best is None or len(seen) < len(best[2]):
                best = A, B, seen, far
        if best:
            return best
    raise SystemExit(f"{tm}: no set found")


def write(tm):
    mirror, home, head, word = MACHINES[tm]
    A, B, seen, far = smallest(tm, mirror, home, head, word)
    lean = os.path.join(HOLD, tm, "lean")
    ns = re.search(r"^namespace (\S+)", open(os.path.join(lean, "Machine.lean")).read(), re.M)[1]
    by = collections.defaultdict(lambda: collections.defaultdict(set))
    for q, h, l, r in seen:
        by[q, h][r].add(l)
    defs, cases = [wrap("gramsL", tree(far[0])), wrap("gramsR", tree(far[1]))], []
    lit = ("false", "true")
    for (q, h), d in sorted(by.items()):
        defs.append(wrap(f"conf{chr(65 + q)}{h}", tree(d)))
        cases.append(f"    | .{chr(65 + q)}, {lit[h]} => conf{chr(65 + q)}{h}")
    rows = [f"  | .{'ABCDEF'[q]}, {lit[h]} => " + (f"some ({lit[r[0]]}, .{r[1]}, .{'ABCDEF'[r[2]]})" if r else "none")
            for q, two in enumerate(rules(tm, mirror)) for h, r in enumerate(two)]
    tab = "mirrored" if mirror else "trans"
    text = TEXT.format(
        tm=tm, word=word, size=f"{len(seen):,}", side="right" if mirror else "left", home=home, head=head,
        way="from the head to the left" if mirror else "from the head to the right", ns=ns,
        mirror=MIRROR.format(rows="\n".join(rows)) if mirror else "", defs="\n\n".join(defs), a=A - 1, b=B - 1,
        hd=lit[head], conf="\n".join(cases + ([] if len(by) == 12 else ["    | _, _ => .e"])),
        bits=", ".join(lit[int(c)] for c in word), tab=tab, start=RAISE,
        oks="\n\n".join(f"{RAISE}\ntheorem ok{q} : cert.check {tab} .{home} .{q} = true := by decide +kernel" for q in "ABCDEF"),
        arms="\n".join(f"  | .{q} => ok{q}" for q in "ABCDEF"), end_="AtRightEnd" if mirror else "AtEnd",
        tape="(leftward e)" if mirror else "e.r",
        proof="OneSweep.halt_needs_word_mirror mirrored_ok cert_ok cert_start cert_blank hs hh" if mirror
        else "OneSweep.halt_needs_word cert_ok cert_start cert_blank hs hh")
    open(os.path.join(lean, "NeedsWord.lean"), "w").write(text)
    print(tm, f"{A} left, {B} right, {len(seen):,} situations, {len(text):,} characters", flush=True)


if __name__ == "__main__":
    for tm in sys.argv[1:] or MACHINES:
        write(tm)
