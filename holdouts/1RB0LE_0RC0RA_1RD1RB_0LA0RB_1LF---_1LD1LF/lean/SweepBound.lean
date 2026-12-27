import SweepRule

/-!
# 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: a no-halt bound from the proved sweep rule

`runB k its b` applies the sweep rule `k` times and adds up the step counts that `sweep_steps` proves for each
sweep (at least the cells crossed through the leading units that end with a boundary).  `runs_of_runB` turns a run
of it from `start` into steps of the machine from blank tape.  The run itself is evaluated with `native_decide`.
-/

namespace H72026.Sweep

open TM

/-- `k` sweeps by the rule from `its`, with `b` plus the proved step counts. -/
def runB : Nat → List Item → Nat → Option Nat
  | 0, _, b => some b
  | k + 1, its, b =>
    match sweep its with
    | some x => runB k x (b + idist its)
    | none => none

theorem runB_ok {k : Nat} : ∀ {its : List Item} {b n : Nat} {c : Config}, runB k its b = some n → Rep its c →
    ∃ N c', n ≤ b + N ∧ steps N c = some c' := by
  induction k with
  | zero => intro its b n c h _; cases h; exact ⟨0, c, by omega, rfl⟩
  | succ k ih =>
    intro its b n c h hc
    simp only [runB] at h
    cases hs : sweep its with
    | none => simp [hs] at h
    | some x =>
      rw [hs] at h
      obtain ⟨N, c₁, h0, h1, h2⟩ := sweep_steps hs hc
      obtain ⟨M, c₂, h3, h4⟩ := ih h h2
      exact ⟨N + M, c₂, by omega, steps_seq trans h1 h4⟩

/-- The machine runs at least `n` steps from blank tape when `k` sweeps from `start` give the bound `n`. -/
theorem runs_of_runB {k n : Nat} (h : runB k start 18219 = some n) : ∃ c, steps n init = some c := by
  obtain ⟨c, hc, hr⟩ := start_ok
  obtain ⟨N, c', hN, h1⟩ := runB_ok h hr
  have h2 := steps_seq trans hc h1
  rw [show 18219 + N = n + (18219 + N - n) by omega] at h2
  exact steps_le trans h2

/-- The check that `k` sweeps from `start` give at least the bound `b`. -/
def boundOK (k b : Nat) : Bool :=
  match runB k start 18219 with
  | some n => decide (b ≤ n)
  | none => false

theorem runs_of_boundOK {k b : Nat} (h : boundOK k b = true) : ∃ c, steps b init = some c := by
  unfold boundOK at h
  cases e : runB k start 18219 with
  | none => rw [e] at h; cases h
  | some n =>
    rw [e] at h
    obtain ⟨c, hc⟩ := runs_of_runB e
    exact steps_le trans (by rw [show n = b + (n - b) by simp at h; omega] at hc; exact hc)

end H72026.Sweep
