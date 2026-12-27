import DigitFast
import TM.KRun

/-!
# No halt in the first 10^355 steps, by Lean's kernel alone

2,000 turns of the proved map from `F 1 1 0`, in 4 parts so that the kernel can drop its memory in between.
`DigitLong.lean` goes much further with compiled code (`native_decide`).
-/

set_option Elab.async false

namespace H133227.LongKernel

open TM DM TM.KRun

/-- `n` turns, with the counts as numerals. -/
def kfar (t n : Nat) (s : Nat × Nat × Nat) : Option (Nat × Nat × Nat) :=
  match far (powers t).1 n s.1 s.2.1 s.2.2 with
  | none => none
  | some (a, b, d) => force a fun a => force b fun b => force d fun d => some (a, b, d)

/-- The run from blank tape gets to `F a b d`. -/
def At (s : Nat × Nat × Nat) : Prop := ∃ n, steps n init = some (enc (.B s.1 0 s.2.1 s.2.2))

theorem at_start : At (1, 1, 0) := start_to

theorem stage {t n : Nat} {s s' : Nat × Nat × Nat} (h : At s) (e : kfar t n s = some s') : At s' := by
  obtain ⟨m, hm⟩ := h
  simp only [kfar, force_eq] at e
  split at e
  · cases e
  next hf =>
  cases e
  obtain ⟨k, hk⟩ := far_sound (powers_good t).1 n _ _ _ hf
  exact ⟨_, steps_seq _ hm hk⟩

/-- Reading b takes at least b² steps. -/
theorem no_halt_of_at {s : Nat × Nat × Nat} {N : Nat} (h : At s) (hN : Nat.ble N (s.2.1 * s.2.1) = true) :
    ∃ c, steps N init = some c := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨u, c, hu, h₂⟩ := time_floor s.1 s.2.1 0 s.2.2
  have h₃ := steps_seq _ hm h₂
  have hN := Nat.ble_eq.mp hN
  obtain ⟨r, hr⟩ : ∃ r, m + u = N + r := ⟨m + u - N, by omega⟩
  rw [hr] at h₃
  exact TM.steps_le trans h₃

def s0 : Nat × Nat × Nat := (1, 1, 0)
def s1 : Nat × Nat × Nat := after% kfar 8 500 s0
def s2 : Nat × Nat × Nat := after% kfar 8 500 s1
def s3 : Nat × Nat × Nat := after% kfar 8 500 s2
def s4 : Nat × Nat × Nat := after% kfar 8 500 s3

theorem h1 : At s1 := stage (t := 8) (n := 500) at_start (by decide +kernel)
theorem h2 : At s2 := stage (t := 8) (n := 500) h1 (by decide +kernel)
theorem h3 : At s3 := stage (t := 8) (n := 500) h2 (by decide +kernel)
theorem h4 : At s4 := stage (t := 8) (n := 500) h3 (by decide +kernel)

/-- **No halt in the first 10^355 steps** (kernel: 2,000 turns). -/
theorem long_run : ∃ c, steps (10 ^ 355) init = some c := no_halt_of_at h4 (by decide +kernel)

end H133227.LongKernel
