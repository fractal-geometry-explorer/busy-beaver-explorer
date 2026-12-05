import Phase

/-!
# 900 and 5000 phases from blank tape, each an instance of `phase_sym`

`runP` iterates `phase`: the stack is a list, z an exact natural number (882 digits after 5000 phases), and the
step count exact.  Each phase is `phase_sym` for the phase's residue, so the only computation per phase is one run of
`drive` on the stack, which does not involve z.  The 900-phase run is evaluated by Lean's kernel, the 5000-phase run by compiled code
(`native_decide`).
-/

namespace H55074

open TM

/-- The state after `i` phases from blank tape: stack, zero block, steps. -/
def after (i : Nat) : Option (List Bool × Nat × Nat) := runP i (List.replicate 14 true, 11, 218)

/-- The run from blank tape reaches the start of phase `i` (if `after i` succeeds). -/
theorem after_ok {i : Nat} {P : List Bool} {z N : Nat} (h : after i = some (P, z, N)) :
    steps N init = some (pc P z) :=
  runP_ok i init_ok h

/-- `after i` succeeds and at least `M` steps are made before phase `i` starts. -/
def reaches (i M : Nat) : Bool := match after i with | some (_, _, N) => decide (M ≤ N) | none => false

theorem no_halt_of {i M : Nat} (h : reaches i M = true) : ∃ c, steps M init = some c := by
  unfold reaches at h
  match e : after i, h with
  | some (P, z, N), h =>
    simp only [decide_eq_true_eq] at h
    have h2 := after_ok e
    rw [show N = M + (N - M) by omega] at h2
    exact steps_le trans h2

/-- No halt in the first 10^319 steps from blank tape: 900 phases, the claim `py/drive.py` made with an unproved
stand-in zero block.  Evaluated by Lean's kernel (about 40 seconds). -/
theorem no_halt_1e319 : ∃ c, steps (10 ^ 319) init = some c := no_halt_of (i := 900) (by decide +kernel)

/-- No halt in the first 10^1763 steps from blank tape: 5000 phases. -/
theorem no_halt_1e1763 : ∃ c, steps (10 ^ 1763) init = some c := no_halt_of (i := 5000) (by native_decide)

end H55074
