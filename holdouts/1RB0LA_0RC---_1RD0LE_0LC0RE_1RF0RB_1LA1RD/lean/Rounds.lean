import Machine

/-!
# The round frame of 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD

At the start of every round the tape is `0^inf 1 0 1 0 1 F> w 0^inf` (`rc w`).  A *call* on a word starts in F with
`0 1` just left of the word and ends when the head steps left of those two cells, in state A, leaving them `0 0`
(`Call`).  It never looks further left, so it is stated for every tape there.  After a call on `w` that leaves `w'`,
25 steps reach the next round with the word `1 0 w'` (`round`).  The run from blank tape is at `rc blank` after 14 steps
(`start`).  So the machine never halts if every round's call returns (`not_halts_of_rounds`), and it halts if a call on
the way halts (`halts_of_round`).  This is the frame of busycoq's `SOC_Long49b.v` (module `SOC20`).
-/

namespace H3919

open TM

/-- A call on `w` returns, leaving `w'`. -/
def Call (w w' : Tape) : Prop := ∀ (b : Bool) (L : Tape), ∃ t,
  steps t ⟨cons true (cons false (cons b L)), w, .F⟩ = some ⟨L, cons b (cons false (cons false w')), .A⟩

/-- A call on `w` halts. -/
def CallH (w : Tape) : Prop := ∀ (b : Bool) (L : Tape), Halts trans ⟨cons true (cons false (cons b L)), w, .F⟩

/-- The start of a round: `0^inf 1 0 1 0 1 F> w`. -/
def rc (w : Tape) : Config := ⟨cons true (cons false (cons true (cons false (cons true blank)))), w, .F⟩

/-- The rounds from blank tape: `k` rounds lead to the word `w`. -/
inductive Orbit : Nat → Tape → Prop
  | zero : Orbit 0 blank
  | succ {k : Nat} {w w' : Tape} : Orbit k w → Call w w' → Orbit (k + 1) (cons true (cons false w'))

theorem blank_eq : blank = cons false blank := by funext n; cases n <;> rfl

theorem start : steps 14 init = some (rc blank) := by
  have e : init = ⟨cons false (cons false (cons false (cons false (cons false (cons false blank))))),
      cons false (cons false (cons false (cons false (cons false (cons false (cons false blank)))))), .A⟩ := by
    simp only [← blank_eq]; rfl
  have h : steps 14 ⟨cons false (cons false (cons false (cons false (cons false (cons false blank))))),
      cons false (cons false (cons false (cons false (cons false (cons false (cons false blank)))))), .A⟩ =
      some ⟨cons true (cons false (cons true (cons false (cons true
        (cons false (cons false (cons false (cons false (cons false blank))))))))),
        cons false (cons false (cons false blank)), .F⟩ := rfl
  rw [e, h]; simp only [rc, ← blank_eq]

theorem after_call (w : Tape) : steps 25 ⟨cons false (cons true blank), cons true (cons false (cons false w)), .A⟩ =
    some (rc (cons true (cons false w))) := by
  have e : (⟨cons false (cons true blank), cons true (cons false (cons false w)), .A⟩ : Config) =
      ⟨cons false (cons true (cons false (cons false blank))), cons true (cons false (cons false w)), .A⟩ := by
    simp only [← blank_eq]
  rw [e]; rfl

/-- **One round.** -/
theorem round {w w' : Tape} (h : Call w w') : ∃ t, steps (t + 1) (rc w) = some (rc (cons true (cons false w'))) := by
  obtain ⟨t, ht⟩ := h true (cons false (cons true blank))
  exact ⟨t + 24, steps_congr trans (by omega) (steps_seq trans ht (after_call w'))⟩

theorem Orbit.reaches {k : Nat} {w : Tape} (o : Orbit k w) : ∃ t, k ≤ t ∧ steps t init = some (rc w) := by
  induction o with
  | zero => exact ⟨14, by omega, start⟩
  | succ _ c ih =>
    obtain ⟨t, hk, ht⟩ := ih
    obtain ⟨s, e⟩ := round c
    exact ⟨t + (s + 1), by omega, steps_seq trans ht e⟩

/-- **If every round's call returns, the machine never halts.** -/
theorem not_halts_of_rounds (H : ∀ k, ∃ w, Orbit k w) : ¬ HaltsFromBlank := by
  refine not_halts_of_forall trans fun m => ?_
  obtain ⟨w, o⟩ := H m
  obtain ⟨t, hk, ht⟩ := o.reaches
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact steps_le trans ht

/-- **If a round's call halts, the machine halts.** -/
theorem halts_of_round {k : Nat} {w : Tape} (o : Orbit k w) (h : CallH w) : HaltsFromBlank := by
  obtain ⟨t, _, ht⟩ := o.reaches
  obtain ⟨m, d, hd, e⟩ := h true (cons false (cons true blank))
  exact ⟨_, d, steps_seq trans ht hd, e⟩

end H3919

#print axioms H3919.not_halts_of_rounds
#print axioms H3919.halts_of_round
