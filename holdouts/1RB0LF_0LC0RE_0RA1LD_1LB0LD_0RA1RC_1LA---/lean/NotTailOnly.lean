import ResetMap

/-!
# 1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---: the reachable tail is not safe for every countdown

`never_halts_own` asks that every carry of every phase comes back as `Good` says, from `Reset 40 T0own`, where the
run from blank tape is after 8,577 steps (`reach_own`).  One might hope to get that from a property of the tail
alone, valid for every countdown X.  No such property exists: the same tail `T0own`, the tail of a configuration the
run really reaches, makes the machine **halt** when the countdown 40 is replaced by 58 (`halts_own58`), and the
twin's tail `T0twin` (this table started in D, `reach_twin`) halts with 55 in place of 52 (`halts_twin55`).  So
`∀ k, GoodN k X T` is a property of the pair (X, T) that the 3/2 orbit produces, not of the tail T.

Both are runs of the real machine on the list simulator of `tools/lean/TM/Fin.lean`, evaluated by Lean's kernel.
-/

namespace H129771

open TM

set_option maxHeartbeats 0

/-- If `n` list steps from `c` are possible and the next one is not, the machine halts from `c`. -/
theorem halts_of_check (n : Nat) (c : FCfg St)
    (h : (match TM.fsteps trans n c with | some c' => (TM.fstep trans c').isNone | none => false) = true) : Halts trans c.toCfg := by
  cases e : TM.fsteps trans n c with
  | none => rw [e] at h; cases h
  | some c' =>
    rw [e] at h
    cases e' : TM.fstep trans c' with
    | some _ => simp [e'] at h
    | none =>
      exact ⟨n, c'.toCfg, by rw [FCfg.steps_eq, e]; rfl, by rw [FCfg.step_eq, e']; rfl⟩

theorem app_rep (X : Nat) (w t : List Bool) (s : Tape) :
    app ((List.replicate X w).flatten ++ t) s = rep X w (app t s) := by
  induction X with
  | zero => rfl
  | succ X ih => rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ← app_app, ih]; rfl

/-- `Reset X` in front of the cells `t`, as a list configuration. -/
def rcfg (X : Nat) (t : List Bool) : FCfg St :=
  ⟨[true], true :: false :: ((List.replicate X [true, false]).flatten ++ t), .B⟩

theorem rcfg_toCfg (X : Nat) (t : List Bool) : (rcfg X t).toCfg = Reset X (app t blank) := by
  simp only [rcfg, FCfg.toCfg, Reset, P, app_cons, app_rep, app_nil]

/-- The cells of `T0own` and `T0twin`. -/
def t0own : List Bool := [true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, false, false, true, false, true, false, false, false, true, false, true, false, false, true, false, true, false, false, true, false, true, true, false, true, true, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, true, false]
def t0twin : List Bool := [true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, true, false, false, true, false, true, true, false, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, false, true, false, true, true, false, true, true, false, true, false, true, false]

/-- The run's own tail at step 8,577, with the countdown 58 instead of 40: the machine halts, at step 205,298. -/
theorem halts_own58 : Halts trans (Reset 58 T0own) := by
  have h := halts_of_check 205297 (rcfg 58 t0own) (by decide +kernel)
  rwa [rcfg_toCfg] at h

/-- The twin's tail at its step 14,638 (this table started in D), with the countdown 55 instead of 52: the machine
halts, at step 81,817. -/
theorem halts_twin55 : Halts trans (Reset 55 T0twin) := by
  have h := halts_of_check 81816 (rcfg 55 t0twin) (by decide +kernel)
  rwa [rcfg_toCfg] at h

/-- So no hypothesis on the tail alone gives `Good` in every phase: with `T0own`, the X = 58 run fails it. -/
theorem not_all_good_own58 : ¬ ∀ k, GoodN k 58 T0own := fun h =>
  never_halts_of (c := Reset 58 T0own) (N := 0) (by omega) rfl h halts_own58

end H129771
