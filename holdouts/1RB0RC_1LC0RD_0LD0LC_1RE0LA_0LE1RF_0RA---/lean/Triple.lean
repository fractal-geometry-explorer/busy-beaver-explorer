import Blank

/-!
# 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---: three walls close together halt

A tape of the shape seen at every sample point (blocks `1000` and walls), but with three walls within five blocks of
each other, halts: `0^inf D> (1000)^3 1001 (1000)^4 10011 1000 1001 (1000)^40 1001 (1000)^40 1001 0^inf` stops after
2,954 steps. So the run from blank tape halts exactly if such a near-triple collision of walls ever happens; the sweep
theorems of `Sweep.lean` show that nothing else can stop it.
-/

namespace H144992

open TM

/-- `n` blocks `1000`. -/
def cs (n : Nat) : List Bool := (List.replicate n [true, false, false, false]).flatten

def T3 : List Bool :=
  cs 3 ++ [true, false, false, true] ++ cs 4 ++ [true, false, false, true, true] ++ cs 1 ++ [true, false, false, true] ++
    cs 40 ++ [true, false, false, true] ++ cs 40 ++ [true, false, false, true]

theorem triple_run : (fsteps 2954 (⟨[], T3, .D⟩ : FCfg St)).isSome = true ∧
    (fsteps 2954 (⟨[], T3, .D⟩ : FCfg St)).bind fstep = none := by
  decide +kernel

/-- **Three walls close together halt.** -/
theorem triple_halts : Halts trans (⟨blank, app T3 blank, .D⟩ : Config) := by
  obtain ⟨h1, h2⟩ := triple_run
  cases h : fsteps 2954 (⟨[], T3, .D⟩ : FCfg St) with
  | none => rw [h] at h1; cases h1
  | some c =>
    rw [h] at h2
    refine ⟨2954, c.toCfg, ?_, ?_⟩
    · show TM.steps trans 2954 (FCfg.toCfg ⟨[], T3, .D⟩) = _
      rw [FCfg.steps_eq]; exact congrArg (Option.map FCfg.toCfg) h
    · rw [FCfg.step_eq]; simp only [Option.bind_some] at h2; exact congrArg (Option.map FCfg.toCfg) h2

end H144992

#print axioms H144992.triple_halts
