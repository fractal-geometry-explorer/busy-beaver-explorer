import Device

/-!
# 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA: the words that answer D or E

A trip answers D or E only from the blank left end of the tape.  Here: a single block there answers B if it is even
(`left_even`) and D if it is odd (`left_odd`); and every *overflow word* `o (t o)*` (o odd, t = 2 or 3, blank tape on
its left) answers D or E, leaving an *even word* (blocks of even length; the 0 or `0 1` after it is the head's
trail).  The crossed blocks of 2 and 3 cells have no digit, so the walk of F passes through them (`d_two`, `e_two`,
`d_three`, `e_three`, `e_alt`).

Kernel only.
-/

namespace H133770

open TM

/-- Overflow words, without the last cell (a 1, the head's cell): an odd block at the blank left end, then any number
of `0 1^t 0 1^v` with t = 2 or 3 and v odd. -/
inductive OW : Tape → Prop
  | base (a : Nat) : OW (rep a [true, true] blank)
  | two (j : Nat) {X : Tape} : OW X →
      OW (rep j [true, true] (cons false (cons true (cons true (cons false (cons true X))))))
  | three (j : Nat) {X : Tape} : OW X →
      OW (rep j [true, true] (cons false (cons true (cons true (cons true (cons false (cons true X)))))))

/-- Even words: blocks of even length separated by single 0s, blank tape on the left. -/
inductive EvenW : Tape → Prop
  | base : EvenW (cons true (cons true blank))
  | ext {Q : Tape} : EvenW Q → EvenW (cons true (cons true Q))
  | new {Q : Tape} : EvenW Q → EvenW (cons true (cons true (cons false Q)))

theorem EvenW.rep {Q : Tape} (h : EvenW Q) (j : Nat) : EvenW (rep j [true, true] Q) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [rep_succ]; exact EvenW.ext ih

theorem evenW_block (a : Nat) : EvenW (rep a [true, true] (cons true (cons true blank))) := EvenW.base.rep a

/-- The answer of an overflow word: D over an even word followed by a 0, or E over an even word followed by `0 1`. -/
def AnsDE (P : Tape) : Prop :=
  ∃ Q, EvenW Q ∧ (Run P .D (cons false Q) ∨ Run P .E (cons true (cons false Q)))

theorem ow_ans {P : Tape} (h : OW P) : AnsDE P := by
  induction h with
  | base a => exact ⟨_, evenW_block a, Or.inl fun R => ⟨_, left_odd a R⟩⟩
  | @two j X _ ih =>
    obtain ⟨Q, hQ, hd | he⟩ := ih
    · cases j with
      | zero =>
        refine ⟨_, hQ.ext.ext, Or.inr fun R => ?_⟩
        obtain ⟨s1, h1⟩ := hd (cons true (cons false (cons true (cons false (cons false R)))))
        exact ⟨_, steps_seq trans (steps_seq trans (descend_two 0 X R) h1) (d_two Q R)⟩
      | succ j =>
        refine ⟨_, (hQ.ext.ext.new).rep j, Or.inl fun R => ?_⟩
        obtain ⟨s1, h1⟩ := hd (cons true (cons false (cons true (cons false (cons false (rep (j + 1) [true, false] R))))))
        exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (descend_two (j + 1) X R) h1)
          (d_two Q (rep (j + 1) [true, false] R))) (e_alt j _ R)⟩
    · cases j with
      | zero =>
        refine ⟨_, hQ.new.ext, Or.inr fun R => ?_⟩
        obtain ⟨s1, h1⟩ := he (cons true (cons false (cons true (cons false (cons false R)))))
        exact ⟨_, steps_seq trans (steps_seq trans (descend_two 0 X R) h1) (e_two Q R)⟩
      | succ j =>
        refine ⟨_, (hQ.new.ext.new).rep j, Or.inl fun R => ?_⟩
        obtain ⟨s1, h1⟩ := he (cons true (cons false (cons true (cons false (cons false (rep (j + 1) [true, false] R))))))
        exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (descend_two (j + 1) X R) h1)
          (e_two Q (rep (j + 1) [true, false] R))) (e_alt j _ R)⟩
  | @three j X _ ih =>
    obtain ⟨Q, hQ, hd | he⟩ := ih
    · refine ⟨_, hQ.ext.ext.ext.rep j, Or.inl fun R => ?_⟩
      obtain ⟨s1, h1⟩ := hd (cons true (cons false (cons true (cons false (cons true (cons false (rep j [true, false] R)))))))
      exact ⟨_, steps_seq trans (steps_seq trans (descend_r1 j 0 X R) h1) (d_three j Q R)⟩
    · refine ⟨_, hQ.new.ext.ext.rep j, Or.inl fun R => ?_⟩
      obtain ⟨s1, h1⟩ := he (cons true (cons false (cons true (cons false (cons true (cons false (rep j [true, false] R)))))))
      exact ⟨_, steps_seq trans (steps_seq trans (descend_r1 j 0 X R) h1) (e_three j Q R)⟩

end H133770
