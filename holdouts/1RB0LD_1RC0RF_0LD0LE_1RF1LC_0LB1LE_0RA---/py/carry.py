"""Rewrite ../lean/Carry.lean: one trip of the base-4 odometer, with a carry chain of any length.

The local sweep lemmas are proved by bbtools.symtm (symbolic runs); the induction over the chain is the fixed Lean
text below.  usage: python3 holdouts/MACHINE/py/carry.py   (from the repository root; then lean/check.sh)
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "..", "..", "tools", "py"))
from bbtools import symtm  # noqa: E402
from bbtools.machine import Machine  # noqa: E402

M = "1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---"

# (name, start, end, doc)
LOCAL = [
    ("start", "L 0 1 0 F> 0^inf", "L 0 1 B> 0 0 0 1 0^inf",
     "The turn at the right end: the last copy of `010` becomes the window `0 1 B> 0 0` and a tail `0 1`."),
    ("zig", "L (010)^n 0 1 B> 0 0 R", "L 0 1 B> 0 0 (010)^n R",
     "Going left, the window `0 1 B> 0 0` passes copies of `010`, five steps per copy."),
    ("passD", "L 0 1 0 0 1 1 0 0 1 B> 0 0 R", "L 0 1 B> 0 0 1 0 1 0 0 1 0 R",
     "The carry: the window passes a digit `0110` and one copy of `010`; behind it they are the digit `1` and two "
     "copies of `010`."),
    ("turnA", "L 1 0 1 B> 0 0 R", "L 0 F> 0 0 1 0 R",
     "The window at a 1 (digit `1`, or the last cell of digit `0111`): the 1 becomes 0 and the head turns right."),
    ("turnB", "L 0 1 0 0 1 0 0 0 1 B> 0 0 R", "L 0 1 1 1 F> 0 0 1 0 0 1 0 R",
     "The window at a digit `0`: the digit and two copies of `010` on its left become the digit `0111` and two copies "
     "of `010` on its right, and the head turns right."),
    ("rr", "L F> (001)^n R", "L (010)^n F> R", "Going right, F shifts copies of `001` to `010`, three steps per copy."),
    ("rrdig", "L F> 0 1 R", "L 1 F> 0 R", "Going right, F passes a digit `1`."),
]

FIXED = r'''
/-! ## One trip of the odometer, with a carry chain of any length

At a visit of the head to the right end the tape is `... (010)^X₂ d₂ (010)^X₁ d₁ (010)^X₀ F>` on blank tape:
blocks of `010` and between them the digits of a base-4 counter, written here as `1` (digit 0), `0` (digit 1),
`0111` (digit 2) and `0110` (digit 3).  One trip adds one to the counter.  Going left the head carries a window
`0 1 B> 0 0` through the blocks; every digit `0110` it meets becomes `1` (the carry); the first other digit is
stepped and the head turns.  Going right every block passed gets back what it had, each block right of a carried
digit gains one copy, and the last block gains one more.

* `trip_A`: the stepped digit ends in 1: `1` becomes `0`, and `0111` becomes `0110`.  Nothing else changes on its left.
* `trip_B`: the stepped digit is `0`: it becomes `0111` and the block on its left loses two copies (the drain); the
  block on its right gains one.

Both hold for any list of carried digits and any block sizes of at least one copy.  Tapes on the left of the head
are written nearest cell first. -/

/-- `c` reaches `c'` in some number of steps. -/
def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.of_steps {n : Nat} {c c' : Config} (h : steps n c = some c') : Reach c c' := ⟨n, h⟩

theorem Reach.refl (c : Config) : Reach c c := ⟨0, rfl⟩

theorem Reach.trans {c₁ c₂ c₃ : Config} (h₁ : Reach c₁ c₂) (h₂ : Reach c₂ c₃) : Reach c₁ c₃ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨a + b, TM.steps_seq H18251.trans ha hb⟩

/-- The carried part of the tape, left of the last block: `(010)^(b+1) 0110` for each `b` of the list, in tape
order (the last one of the list is nearest to the head). -/
def DL : List Nat → Tape → Tape
  | [], L => L
  | b :: bs, L => DL bs (cons false (cons true (cons true (cons false (rep (b + 1) [false, true, false] L)))))

/-- What the carried part looks like on the right of the window: `(010)^b 1 (010)^2` for each `b` of the list. -/
def RD : List Nat → Tape → Tape
  | [], R => R
  | b :: bs, R => rep b [false, true, false] (cons true (rep 2 [false, true, false] (RD bs R)))

/-- The carried part after the trip, with the last block (`x + 1` copies before the trip): the first block gets
`k + b` copies, each later one `b + 2`, each followed by the digit `1`; the last block gets `x + 3` copies, or
`k + x + 1` if the list is empty. -/
def Fin : Nat → List Nat → Nat → Tape → Tape
  | k, [], x, L => rep (k + x + 1) [false, true, false] L
  | k, b :: bs, x, L => Fin 2 bs x (cons true (rep (k + b) [false, true, false] L))

theorem rot3 (n : Nat) (T : Tape) :
    cons false (rep n [false, true, false] T) = rep n [false, false, true] (cons false T) :=
  rep_rotate n [false] [false, true, false] [false, false, true] rfl T

/-- The way left: the window passes every carried digit. -/
theorem descend (bs : List Nat) : ∀ (L R : Tape),
    Reach ⟨cons true (cons false (DL bs L)), cons false (cons false R), .B⟩
      ⟨cons true (cons false L), cons false (cons false (RD bs R)), .B⟩ := by
  induction bs with
  | nil => intro L R; exact Reach.refl _
  | cons b bs ih =>
    intro L R
    have h0 := ih (cons false (cons true (cons true (cons false (rep (b + 1) [false, true, false] L))))) R
    have h1 := passD (rep b [false, true, false] L) (RD bs R)
    have h2 := zig b L (cons true (rep 2 [false, true, false] (RD bs R)))
    exact h0.trans ((Reach.of_steps h1).trans (Reach.of_steps h2))

/-- The way right, to the right end.  `k` is the number of copies of `010` in front of the carried part. -/
theorem ascend (x : Nat) (bs : List Nat) : ∀ (k : Nat) (L : Tape),
    Reach ⟨L, cons false (rep k [false, true, false] (RD bs (rep x [false, true, false] (cons false (cons true blank))))), .F⟩
      ⟨Fin k bs x L, blank, .F⟩ := by
  induction bs with
  | nil =>
    intro k L
    have e : cons false (rep k [false, true, false] (rep x [false, true, false] (cons false (cons true blank))))
        = rep (k + x + 1) [false, false, true] blank := by
      rw [← rep_add, rot3]
      exact rep_app_comm (k + x) [false, false, true] blank
    have h := rr (k + x + 1) L blank
    rw [← e] at h
    exact Reach.of_steps h
  | cons b bs ih =>
    intro k L
    have e : ∀ T : Tape, cons false (rep k [false, true, false] (rep b [false, true, false] (cons true T)))
        = rep (k + b) [false, false, true] (cons false (cons true T)) := by
      intro T
      rw [← rep_add, rot3]
    have h1 := rr (k + b) L (cons false (cons true (rep 2 [false, true, false]
      (RD bs (rep x [false, true, false] (cons false (cons true blank)))))))
    rw [← e] at h1
    have h2 := rrdig (rep (k + b) [false, true, false] L) (rep 2 [false, true, false]
      (RD bs (rep x [false, true, false] (cons false (cons true blank)))))
    exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans (ih 2 _))

/-- From the right end to the first digit that is not carried. -/
theorem to_digit (bs : List Nat) (x : Nat) (L : Tape) :
    Reach ⟨rep (x + 1) [false, true, false] (DL bs L), blank, .F⟩
      ⟨cons true (cons false L),
        cons false (cons false (RD bs (rep x [false, true, false] (cons false (cons true blank))))), .B⟩ := by
  have h1 := start (rep x [false, true, false] (DL bs L))
  rw [cons_false_blank] at h1
  have h2 := zig x (DL bs L) (cons false (cons true blank))
  have h3 := descend bs L (rep x [false, true, false] (cons false (cons true blank)))
  exact (Reach.of_steps h1).trans ((Reach.of_steps h2).trans h3)

/-- **A trip that steps a digit ending in 1.**  From
`L 1 (010)^(b₁+1) 0110 ... (010)^(bⱼ+1) 0110 (010)^(x+1) F>` on blank tape the head comes back to the right end with
`L 0 (010)^(b₁+1) 1 (010)^(b₂+2) 1 ... (010)^(bⱼ+2) 1 (010)^(x+3) F>`, or with `L 0 (010)^(x+2) F>` if there is no
carried digit.  With `L` any tape this is digit `1` becoming `0`; with `L` ending in `011` it is digit `0111`
becoming `0110`. -/
theorem trip_A (bs : List Nat) (x : Nat) (L : Tape) :
    Reach ⟨rep (x + 1) [false, true, false] (DL bs (cons true L)), blank, .F⟩
      ⟨Fin 1 bs x (cons false L), blank, .F⟩ := by
  have h1 := to_digit bs x (cons true L)
  have h2 := turnA L (RD bs (rep x [false, true, false] (cons false (cons true blank))))
  have h3 := ascend x bs 1 (cons false L)
  exact h1.trans ((Reach.of_steps h2).trans h3)

/-- **A trip that steps the digit `0`: the drain.**  From
`L (010)^2 0 (010)^(b₁+1) 0110 ... (010)^(bⱼ+1) 0110 (010)^(x+1) F>` on blank tape the head comes back to the right end
with `L 0111 (010)^(b₁+2) 1 (010)^(b₂+2) 1 ... (010)^(bⱼ+2) 1 (010)^(x+3) F>`, or with `L 0111 (010)^(x+3) F>` if there
is no carried digit: the block left of the digit has lost two copies. -/
theorem trip_B (bs : List Nat) (x : Nat) (L : Tape) :
    Reach ⟨rep (x + 1) [false, true, false] (DL bs (cons false (rep 2 [false, true, false] L))), blank, .F⟩
      ⟨Fin 2 bs x (cons true (cons true (cons true (cons false L)))), blank, .F⟩ := by
  have h1 := to_digit bs x (cons false (rep 2 [false, true, false] L))
  have h2 := turnB L (RD bs (rep x [false, true, false] (cons false (cons true blank))))
  have h3 := ascend x bs 2 (cons true (cons true (cons true (cons false L))))
  exact h1.trans ((Reach.of_steps h2).trans h3)
'''


def main():
    m = Machine.parse(M)
    th = []
    for name, start, end, doc in LOCAL:
        t, _ = symtm.prove(m, name, start, end, doc=doc, rotate=True, count_first=True, max_seg=60)
        th.append(t)
    lean = os.path.join(HERE, "..", "lean")
    doc = (f"# {M}: one trip of the base-4 odometer\n\nThe local sweep lemmas below are proved by symbolic runs "
           "(`tools/py/bbtools/symtm.py`); the induction over the carry chain follows them.  Written by the folder's "
           "`py/carry.py`; do not edit by hand.")
    text = symtm.rules_file("Machine", "H18251", th, doc)
    tail = "\nend H18251\n"
    assert text.rstrip().endswith("end H18251"), text[-200:]
    text = text.rstrip()[: -len("end H18251")].rstrip() + "\n" + FIXED + tail
    with open(os.path.join(lean, "Carry.lean"), "w") as f:
        f.write(text)


if __name__ == "__main__":
    main()
