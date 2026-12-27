import FastOk
import Data49669

/-! # The state of round 49,669 is the machine's own

`Data49669.lean` took this state from `py/skip.py`.  Here the proved program of `Fast.lean` runs from blank tape to it (compiled
code, about a second; `check_fast_long.sh`), so `round49669_harmless` speaks about the run of the machine. -/

namespace H40361

open TM

/-- Whether `k` moves of the program lead to the state of round 49,669. -/
def at49669 (k : Nat) : Bool :=
  match frun k start with
  | none => false
  | some s => decide (s.n0 = N0 ∧ s.list = (DX0, X0) :: S0)

theorem link_ok {k : Nat} (h : at49669 k = true) : ∃ t, steps t init = some (ccfg N0 ((DX0, X0) :: S0)) := by
  unfold at49669 at h
  split at h
  · cases h
  · rename_i s e
    obtain ⟨u, hu⟩ := frun_ok k start s ⟨rfl, by decide, trivial⟩ e
    obtain ⟨h1, h2⟩ := of_decide_eq_true h
    rw [h1, h2] at hu
    exact ⟨403 + u, steps_seq trans blank_to_counter hu⟩

/-- From blank tape the machine reaches the counter of round 49,669. -/
theorem reaches_49669 : ∃ t, steps t init = some (ccfg N0 ((DX0, X0) :: S0)) := link_ok (k := 174440) (by native_decide)

/-- The machine halts from blank tape iff the counter model halts from the state of round 49,669. -/
theorem halts_iff_49669 : HaltsFromBlank ↔ ∃ k, runM k (.next N0 ((DX0, X0) :: S0)) = .halt := by
  obtain ⟨t, h⟩ := reaches_49669
  rw [← halts_iff_runM N0 _]
  exact TM.halts_iff_of_steps' trans h

end H40361
