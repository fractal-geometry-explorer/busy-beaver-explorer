import Machine

/-!
# 1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF: some counters halt when they end

`epoch_needs_end` (EpochsProof.lean) says that from a round start of the counter's shape a halt comes only after the head has
come to the last block or to a blank stretch.  The converse hope, that such a round start never halts, is false: here are
round starts of that shape, blank tape on the left, that halt.  So a proof has to know more about the run's tape than this
shape.  Kernel only.
-/

namespace H130302

open TM

/-- Blocks of 1s of the given lengths with single 0s between them. -/
def blockList : List Nat → List Bool
  | [] => []
  | [b] => List.replicate b true
  | b :: bs => List.replicate b true ++ false :: blockList bs

/-- The round start: B on a 0, blank tape on the left, the blocks on the right. -/
def roundStart (bs : List Nat) : Config := ⟨blank, app (false :: blockList bs) blank, .B⟩

theorem halts_of_run {bs : List Nat} (n : Nat)
    (h : (match fsteps n ⟨[], false :: blockList bs, .B⟩ with | some c => (fstep c).isNone | none => false) = true) :
    Halts trans (roundStart bs) := by
  have e : steps n (roundStart bs) = (fsteps n ⟨[], false :: blockList bs, .B⟩).map FCfg.toCfg :=
    FCfg.steps_eq trans n ⟨[], false :: blockList bs, .B⟩
  cases hc : fsteps n ⟨[], false :: blockList bs, .B⟩ with
  | none => simp [hc] at h
  | some c =>
    refine ⟨n, c.toCfg, e.trans (by rw [hc]; rfl), ?_⟩
    rw [hc] at h
    have h' : TM.fstep trans c = none := Option.isNone_iff_eq_none.mp h
    rw [FCfg.step_eq, h']
    rfl

/-- Odd blocks 7, 1, 7, 1, 3, 3 and a last block of 4: halts after 409 steps. -/
theorem round_start_halts : Halts trans (roundStart [7, 1, 7, 1, 3, 3, 4]) :=
  halts_of_run 409 (by decide +kernel)

/-- The same with the start 7, 1 of the run's own prefix and a last block of 8. -/
theorem round_start_halts' : Halts trans (roundStart [7, 1, 1, 5, 5, 8]) :=
  halts_of_run 839 (by decide +kernel)

end H130302
