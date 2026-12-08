import Machine

/-! # The visit function of 1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_0LD0RE

A *visit* of B on a half tape `S` (head on `S 0`, cells to the left untouched) is the run until the head first
steps left of `S 0`; it ends in state C with the half tape `S'` (`Vis S S'`). The seven window rules below are
the only ones the run from blank tape uses (`zvis`); each is checked here against the transition table, for every
half tape behind the window and every tape on the left. `top_step` is the outer loop: with `111` and blank tape on
the left, a visit of `S` with result `S'` is followed, 12 steps later, by a visit of `0 S'` one cell further left.
So the run from blank tape is the orbit of `S ↦ 0 V(S)` from `S = 11`, and `nonhalt_of_visits` says the machine
never halts if every visit of that orbit ends.
-/

namespace H162010

open TM

set_option maxRecDepth 100000

/-- A visit of B on `S` ending in state C with `S'`, for any tape `L` on the left. -/
def Vis (S S' : Tape) : Prop :=
  ∃ n, ∀ L : Tape, steps n ⟨L, S, .B⟩ = some ⟨tail L, cons (L 0) S', .C⟩

theorem seq {a b : Nat} {c0 c1 c2 : Config} (h1 : steps a c0 = some c1) (h2 : steps b c1 = some c2) :
    steps (a + b) c0 = some c2 := TM.steps_seq _ h1 h2

/-- V(01 S) = 00 S -/
theorem v01 {S0 : Tape}  :
    Vis (app [false, true] S0) (app [false, false] S0) := by
  exact ⟨3, fun _ => rfl⟩

/-- V(000 S) = 011 S -/
theorem v000 {S0 : Tape}  :
    Vis (app [false, false, false] S0) (app [false, true, true] S0) := by
  exact ⟨5, fun _ => rfl⟩

/-- V(0010 S) = 0110 V(S) -/
theorem v0010 {S0 S1 : Tape} (h0 : Vis S0 S1) :
    Vis (app [false, false, true, false] S0) (app [false, true, true, false] S1) := by
  obtain ⟨n0, e0⟩ := h0
  refine ⟨4 + n0 + 6, fun L => ?_⟩
  have a0 : steps 4 ⟨L, app [false, false, true, false] S0, .B⟩ = some ⟨app [true, true, false, true] L, S0, .B⟩ := rfl
  have b0 := e0 (app [true, true, false, true] L)
  have a1 : steps 6 ⟨tail (app [true, true, false, true] L), cons ((app [true, true, false, true] L) 0) S1, .C⟩ = some ⟨tail L, cons (L 0) (app [false, true, true, false] S1), .C⟩ := rfl
  have c0 := seq (seq a0 b0) a1
  exact c0

/-- V(1100 S) = 1100 V(V(S)) -/
theorem v1100 {S0 S1 S2 : Tape} (h0 : Vis S0 S1) (h1 : Vis S1 S2) :
    Vis (app [true, true, false, false] S0) (app [true, true, false, false] S2) := by
  obtain ⟨n0, e0⟩ := h0
  obtain ⟨n1, e1⟩ := h1
  refine ⟨6 + n0 + 11 + n1 + 6, fun L => ?_⟩
  have a0 : steps 6 ⟨L, app [true, true, false, false] S0, .B⟩ = some ⟨app [true, true, false, false] L, S0, .B⟩ := rfl
  have b0 := e0 (app [true, true, false, false] L)
  have a1 : steps 11 ⟨tail (app [true, true, false, false] L), cons ((app [true, true, false, false] L) 0) S1, .C⟩ = some ⟨app [true, true, true, false] L, S1, .B⟩ := rfl
  have c0 := seq (seq a0 b0) a1
  have b1 := e1 (app [true, true, true, false] L)
  have a2 : steps 6 ⟨tail (app [true, true, true, false] L), cons ((app [true, true, true, false] L) 0) S2, .C⟩ = some ⟨tail L, cons (L 0) (app [true, true, false, false] S2), .C⟩ := rfl
  have c1 := seq (seq c0 b1) a2
  exact c1

/-- V(00110 S) = 01100 V(S) -/
theorem v00110 {S0 S1 : Tape} (h0 : Vis S0 S1) :
    Vis (app [false, false, true, true, false] S0) (app [false, true, true, false, false] S1) := by
  obtain ⟨n0, e0⟩ := h0
  refine ⟨7 + n0 + 7, fun L => ?_⟩
  have a0 : steps 7 ⟨L, app [false, false, true, true, false] S0, .B⟩ = some ⟨app [true, true, true, false, true] L, S0, .B⟩ := rfl
  have b0 := e0 (app [true, true, true, false, true] L)
  have a1 : steps 7 ⟨tail (app [true, true, true, false, true] L), cons ((app [true, true, true, false, true] L) 0) S1, .C⟩ = some ⟨tail L, cons (L 0) (app [false, true, true, false, false] S1), .C⟩ := rfl
  have c0 := seq (seq a0 b0) a1
  exact c0

/-- V(0011100 S) = 0110110 V(S) -/
theorem v0011100 {S0 S1 : Tape} (h0 : Vis S0 S1) :
    Vis (app [false, false, true, true, true, false, false] S0) (app [false, true, true, false, true, true, false] S1) := by
  obtain ⟨n0, e0⟩ := h0
  refine ⟨9 + n0 + 11, fun L => ?_⟩
  have a0 : steps 9 ⟨L, app [false, false, true, true, true, false, false] S0, .B⟩ = some ⟨app [true, true, false, true, true, false, true] L, S0, .B⟩ := rfl
  have b0 := e0 (app [true, true, false, true, true, false, true] L)
  have a1 : steps 11 ⟨tail (app [true, true, false, true, true, false, true] L), cons ((app [true, true, false, true, true, false, true] L) 0) S1, .C⟩ = some ⟨tail L, cons (L 0) (app [false, true, true, false, true, true, false] S1), .C⟩ := rfl
  have c0 := seq (seq a0 b0) a1
  exact c0

/-- V(11011000110 S) = 11001100011 S -/
theorem v11011000110 {S0 : Tape}  :
    Vis (app [true, true, false, true, true, false, false, false, true, true, false] S0) (app [true, true, false, false, true, true, false, false, false, true, true] S0) := by
  exact ⟨67, fun _ => rfl⟩

/-- The outer loop: with `111` and blank tape on the left, after a visit of `S` the machine starts a visit of `0 S'`
one cell further left, again with `111` and blank tape on its left. -/
theorem top_step {S S' : Tape} (h : Vis S S') :
    ∃ n, 12 ≤ n ∧ steps n ⟨app [true, true, true] blank, S, .B⟩ = some ⟨app [true, true, true] blank, cons false S', .B⟩ := by
  obtain ⟨n, e⟩ := h
  obtain ⟨X, h2, hX⟩ : ∃ X, steps 12 ⟨tail (app [true, true, true] blank), cons (app [true, true, true] blank 0) S', .C⟩
      = some ⟨X, cons false S', .B⟩ ∧ X = app [true, true, true] blank :=
    ⟨_, rfl, by funext i; rcases i with _ | _ | _ | _ | i <;> rfl⟩
  rw [hX] at h2
  exact ⟨n + 12, by omega, seq (e _) h2⟩

/-- From blank tape the first such visit starts at step 16, on `11`. -/
theorem init_top : steps 16 init = some ⟨app [true, true, true] blank, app [true, true] blank, .B⟩ := by
  obtain ⟨X, Y, h, hX, hY⟩ : ∃ X Y, steps 16 init = some ⟨X, Y, .B⟩ ∧ X = app [true, true, true] blank ∧
      Y = app [true, true] blank :=
    ⟨_, _, rfl, by funext i; rcases i with _ | _ | _ | _ | i <;> rfl, by funext i; rcases i with _ | _ | _ | i <;> rfl⟩
  rw [hX, hY] at h
  exact h

/-- The half tapes of the top visits of the run from blank tape (as far as the visits end). -/
inductive TopReach : Tape → Prop
  | start : TopReach (app [true, true] blank)
  | next {S S'} : TopReach S → Vis S S' → TopReach (cons false S')

theorem reach_unbounded (hv : ∀ S, TopReach S → ∃ S', Vis S S') (k : Nat) :
    ∃ m S, k ≤ m ∧ TopReach S ∧ steps m init = some ⟨app [true, true, true] blank, S, .B⟩ := by
  induction k with
  | zero => exact ⟨16, _, by omega, .start, init_top⟩
  | succ k ih =>
    obtain ⟨m, S, hk, hr, hs⟩ := ih
    obtain ⟨S', hS'⟩ := hv S hr
    obtain ⟨n, hn, e⟩ := top_step hS'
    exact ⟨m + n, _, by omega, .next hr hS', seq hs e⟩

/-- If every visit on the orbit `S ↦ 0 V(S)` from `11` ends, the machine never halts from blank tape. -/
theorem nonhalt_of_visits (hv : ∀ S, TopReach S → ∃ S', Vis S S') : ¬ HaltsFromBlank := by
  apply TM.not_halts_of_forall
  intro n
  obtain ⟨m, S, hk, -, hs⟩ := reach_unbounded hv n
  have e : m = n + (m - n) := by omega
  rw [e] at hs
  exact TM.steps_le _ hs

end H162010

