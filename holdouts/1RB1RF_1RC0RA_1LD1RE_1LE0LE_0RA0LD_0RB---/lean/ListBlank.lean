import ListRun

/-! No halt for a long time, by the list of counts of `ListRun.lean`: the runs from blank tape in the states `A`, `B`
and `D`, and the same for the two other holdouts with this table.  Here 10^9 steps, by the kernel alone;
`ListLong.lean` has the long runs. -/

namespace H75094

open TM

/-- The program ends, and its count is at least `T`. -/
def longer (T n : Nat) (w : List Bool) (m : Nat) : Bool :=
  match run n w m with
  | some C => T ≤ C
  | none => false

/-- From a state that reaches the word `w` in `k` steps. -/
theorem runs_of {q : St} {k T n m : Nat} {w : List Bool} (h₀ : steps k (blankCfg q) = some (Start (app w blank)))
    (h : longer T n w m = true) : ∃ c, steps T (blankCfg q) = some c := by
  unfold longer at h
  split at h
  · rename_i C e
    obtain ⟨c, hc⟩ := run_sound e
    have hs := steps_seq _ h₀ hc
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show T ≤ k + C by have := of_decide_eq_true h; omega)
    rw [hj] at hs
    exact steps_le _ hs
  · cases h

theorem start_D0 : steps 0 (blankCfg .D) = some (Start (app [] blank)) := congrArg some start_D

/-! ### The other two holdouts -/

/-- Machines that move in step run equally long. -/
theorem runs_map {Q Q' : Type} [DecidableEq Q] {δ : Q → Bool → Option (Bool × Dir × Q)}
    {δ' : Q' → Bool → Option (Bool × Dir × Q')} (f : Cfg Q → Cfg Q') (h : ∀ c, TM.step δ' (f c) = (TM.step δ c).map f)
    (n : Nat) : ∀ {c d : Cfg Q}, TM.steps δ n c = some d → TM.steps δ' n (f c) = some (f d) := by
  induction n with
  | zero => intro c d e; cases e; rfl
  | succ n ih =>
    intro c d e
    simp only [TM.steps, h c] at e ⊢
    cases hc : TM.step δ c with
    | none => rw [hc] at e; cases e
    | some c' => rw [hc] at e; exact ih e

/-- The table of 1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---. -/
def transB : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .R, .E)
  | .B, false => some (true, .L, .C) | .B, true => some (true, .R, .D)
  | .C, false => some (true, .L, .D) | .C, true => some (false, .L, .D)
  | .D, false => some (false, .R, .E) | .D, true => some (false, .L, .C)
  | .E, false => some (true, .R, .A) | .E, true => some (true, .R, .F)
  | .F, false => some (false, .R, .A) | .F, true => none

/-- The table of 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB. -/
def transD : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B) | .A, true => some (false, .R, .B)
  | .B, false => some (false, .L, .C) | .B, true => some (false, .R, .A)
  | .C, false => some (true, .L, .E) | .C, true => some (true, .L, .D)
  | .D, false => some (false, .L, .E) | .D, true => none
  | .E, false => some (true, .L, .F) | .E, true => some (false, .L, .C)
  | .F, false => some (true, .R, .A) | .F, true => some (true, .L, .B)

/-- The new names of the states. -/
def nameB : St → St | .A => .E | .B => .A | .C => .B | .D => .C | .E => .D | .F => .F
def nameD : St → St | .A => .C | .B => .E | .C => .F | .D => .A | .E => .B | .F => .D

theorem runsB {T : Nat} (h : ∃ c, steps T (blankCfg .B) = some c) : ∃ c, TM.steps transB T (blankCfg .A) = some c := by
  obtain ⟨c, h⟩ := h
  exact ⟨_, runs_map (renameCfg nameB) (step_renameCfg trans transB nameB (by intro q b; cases q <;> cases b <;> rfl)) T h⟩

theorem runsD {T : Nat} (h : ∃ c, steps T (blankCfg .D) = some c) : ∃ c, TM.steps transD T (blankCfg .A) = some c := by
  obtain ⟨c, h⟩ := h
  have := runs_map (mirrorCfg nameD) (step_mirrorCfg trans transD nameD (by intro q b; cases q <;> cases b <;> rfl)) T h
  rw [mirrorCfg_blank] at this
  exact ⟨_, this⟩

/-! ### 10^9 steps, kernel only -/

theorem runsA_kernel : ∃ c, steps (10 ^ 9) init = some c := runs_of start_A (n := 10000) (m := 320) (by decide +kernel)
theorem runsB_kernel : ∃ c, TM.steps transB (10 ^ 9) (blankCfg .A) = some c :=
  runsB (runs_of start_B (n := 10000) (m := 320) (by decide +kernel))
theorem runsD_kernel : ∃ c, TM.steps transD (10 ^ 9) (blankCfg .A) = some c :=
  runsD (runs_of start_D0 (n := 10000) (m := 320) (by decide +kernel))

end H75094
