import Safety

/-!
# A long right end is not enough

`py/resets.py` measures that from a reset with a regular list the next list is regular too when the list is like the ones of
the real run.  All lists of the real run end, from about step 2^457 on, in the same runs of gaps 0 next to the head:
9, 2, 3, 8, 9, 3, 5, 6, ... groups of four, with a gap 3 between them (`realEnd`).

* `long_end_fails`: this right end alone does not make the next list regular.  With 45 groups of four gaps 0 and a gap 175
  further left, the reset `A(5)` leads to a reset with an irregular list.  45 is the sum of the eight groups on its right.

So a proof that the lists stay regular has to use the far part of the list as well.

Hand-written.
-/

namespace H5088

open TM

/-- The eight runs of gaps 0 at the right end of the real run, in front of the rest `L` of the list. -/
def realEnd (L : List Nat) : List Nat :=
  3 :: zeros 36 (3 :: zeros 8 (3 :: zeros 12 (3 :: zeros 32 (3 :: zeros 36 (3 :: zeros 12 (3 :: zeros 20 (3 :: zeros 24 (3 :: L))))))))

def heavy : List Nat := realEnd (zeros 180 [175])

theorem Reg.regB {L : List Nat} (h : Reg L) : regB L = true := by
  induction h with
  | nil => rfl
  | bit => rfl
  | zeros _ ih => simpa only [H5088.regB] using ih
  | @gap L d _ ih =>
    rw [H5088.regB]
    · simp only [ih, Bool.and_true, beq_iff_eq]; omega
    · intro h; omega
    · intro _ h; omega

/-- After `k` moves the simulator is at a reset with an irregular list. -/
def irregularAt (k : Nat) (f : Fr) : Bool :=
  match goFr k f 0 with
  | some (.a L p [], _) => decide (7 ≤ p) && p % 2 == 1 && !regB L
  | _ => false

theorem heavy_irregular : irregularAt 5646 (.a heavy 23 []) = true := by decide +kernel

theorem irregular_of_check {k : Nat} {f : Fr} (h : irregularAt k f = true) :
    ∃ n L p, 7 ≤ p ∧ p % 2 = 1 ∧ ¬ Reg L ∧ steps n f.cfg = some (Fr.a L p []).cfg := by
  unfold irregularAt at h
  split at h
  · rename_i L p t hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨h7, h2⟩, hL⟩ := h
    obtain ⟨_, _, n, _, hn⟩ := goFr_sound k hg
    exact ⟨n, L, p, h7, h2, fun hr => by simp [hr.regB] at hL, hn⟩
  · cases h

/-- **The right end of the real run does not make the next list regular.**  The list `heavy` is regular and has that right
end, and from its reset with 23 ones, `A(5)`, the machine reaches a reset with an irregular list. -/
theorem long_end_fails :
    Reg (realEnd (zeros 180 [175])) ∧ ∃ n L p, 7 ≤ p ∧ p % 2 = 1 ∧ ¬ Reg L ∧
      steps n (Fr.a (realEnd (zeros 180 [175])) 23 []).cfg = some (Fr.a L p []).cfg :=
  ⟨reg_of_regB _ (by decide +kernel), irregular_of_check heavy_irregular⟩

end H5088
