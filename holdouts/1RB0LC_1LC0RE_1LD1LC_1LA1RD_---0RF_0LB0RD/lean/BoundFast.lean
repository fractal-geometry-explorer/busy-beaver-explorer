import Machine
import Fast

/-!
# 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD: no halt in the first 10^32 steps

The memoized wave run (`Fast.lean`) jumps over the first 14 waves that pass all digits: 2,034,818,867,038,832
waves (1.02·10^15 cycles), with at least 1.386·10^32 steps.  The run ends on a cycle start.  `native_decide`
evaluates it in about 5 minutes with compiled code loaded (`check_big.sh`) and about 7 GB of memory (the memo is
cleared at 4,000,000 records).
-/

namespace H100296

open TM

/-- The memo holds at most this many records (then it is cleared). -/
def capF : Nat := 4000000

def fuelF : Nat := 10 ^ 30

def chkF (E B : Nat) : Bool :=
  match evM capF fuelF E [4, 6, 8, 5] false 0 0 ∅ with
  | some (D, false, acc, _) => decide (B ≤ 544 + acc)
  | some (D, true, acc, _) =>
    match fw 0 D with
    | some (_, k) => decide (B ≤ 544 + (acc + k))
    | none => false
  | none => false

theorem steps_ne_le {a b : Nat} (hab : a ≤ b) (h : steps b init ≠ none) : steps a init ≠ none := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  intro h0
  cases hb : steps (a + d) init with
  | none => exact h hb
  | some c =>
    obtain ⟨c', hc'⟩ := TM.steps_le H100296.trans hb
    have : steps a init = some c' := hc'
    rw [h0] at this; cases this

theorem no_halt_of_chkF (E B : Nat) (h : chkF E B = true) : steps B init ≠ none := by
  unfold chkF at h
  cases he : evM capF fuelF E [4, 6, 8, 5] false 0 0 ∅ with
  | none => rw [he] at h; cases h
  | some r =>
    obtain ⟨D, ph, acc, w⟩ := r
    rw [he] at h
    cases ph with
    | false =>
      simp only [decide_eq_true_eq] at h
      exact steps_ne_le h (steps_ne_of_evM capF fuelF E D acc w he)
    | true =>
      simp only at h
      cases h2 : fw 0 D with
      | none => rw [h2] at h; cases h
      | some q =>
        obtain ⟨D2, k⟩ := q
        rw [h2] at h
        simp only [decide_eq_true_eq] at h
        exact steps_ne_le h (steps_ne_of_evM' capF fuelF E D acc w D2 k he h2)

theorem chk_far : chkF 14 (10 ^ 32) = true := by native_decide

/-- **No halt in the first 10^32 steps.** -/
theorem no_halt_far : steps (10 ^ 32) init ≠ none := no_halt_of_chkF 14 _ chk_far

end H100296
