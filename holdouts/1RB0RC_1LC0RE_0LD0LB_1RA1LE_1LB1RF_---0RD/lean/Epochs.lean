import Reset

/-!
# Many epochs

The epoch map of `Reset.lean`, applied from blank tape: by Lean's kernel alone, and further by compiled evaluation.
-/

namespace H145349.Link

open TM

theorem no_halt_of_passes {n N : Nat} (h : passes n N = true) :
    (∃ c, steps N init = some c) ∧ (∃ c, H158007.steps N H158007.init = some c) := by
  unfold passes at h
  split at h
  · cases h
  · rename_i s M hs
    simp only [decide_eq_true_eq] at h
    obtain ⟨_, ⟨c, hT⟩, ⟨d, hU⟩⟩ := runs_of_epochs hs
    have e : M = N + (M - N) := by omega
    rw [e] at hT hU
    refine ⟨steps_le trans hT, ?_⟩
    obtain ⟨d', hd⟩ := steps_le trans hU
    have hr := ren_steps N H158007.init
    have e2 : initU = renC H158007.init := rfl
    rw [e2] at hd
    rw [show steps N (renC H158007.init) = some d' from hd] at hr
    cases hx : H158007.steps N H158007.init with
    | none => rw [hx] at hr; cases hr
    | some x => exact ⟨x, rfl⟩

/-- 24 epochs, by the kernel: neither machine halts in its first 2^857 steps. -/
theorem epochs_kernel : passes 24 (2 ^ 857) = true := by decide +kernel

theorem no_halt_epochs_kernel : (∃ c, steps (2 ^ 857) init = some c) ∧
    (∃ c, H158007.steps (2 ^ 857) H158007.init = some c) := no_halt_of_passes epochs_kernel

/-- 40 epochs, by compiled evaluation: neither machine halts in its first 2^26037 steps. -/
theorem epochs_native : passes 40 (2 ^ 26037) = true := by native_decide

theorem no_halt_epochs_native : (∃ c, steps (2 ^ 26037) init = some c) ∧
    (∃ c, H158007.steps (2 ^ 26037) H158007.init = some c) := no_halt_of_passes epochs_native

end H145349.Link
