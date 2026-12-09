import Cycle

/-!
# 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA: the steady regime

`X a M b` is the configuration at the start of a sweep to the right in the steady regime: the left-end word `gl`, the
head in state `A`, then the tokens `t_2^3 t_5^a M t_5^b t_2` (a token `t_(3j+2) = (01)^(3j+2) 0` for each entry `j`
of the list; `M` is any list) and blank tape.  One cycle (three round trips) eats one `t_5` at the left end and the
right end appends three (`steady_cycle`, from `cycle` of `Cycle.lean`); so the run goes from `X a M b` to `X 0 M (b + 3a)`
(`steady_run`), whatever `M` is.
-/

namespace H124153

open TM

/-- The left end in the steady regime, nearest cell first (`10111110111110101010101010111011` read left to right). -/
def gl : List Bool := [true, true, false, true, true, true, false, true, false, true, false, true, false, true, false,
  true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true]

/-- `gl A> t_2^3 t_5^a M t_5^b t_2`, blank beyond. -/
def X (a : Nat) (M : List Nat) (b : Nat) : Config :=
  ⟨app gl blank, app (tT ([0, 0, 0] ++ List.replicate a 1 ++ M ++ List.replicate b 1 ++ [0])) blank, .A⟩

theorem tT_append (l₁ l₂ : List Nat) : tT (l₁ ++ l₂) = tT l₁ ++ tT l₂ := by
  induction l₁ with
  | nil => rfl
  | cons j l ih => simp [tT, ih]

theorem rcost_append (l₁ l₂ : List Nat) : rcost (l₁ ++ l₂) = rcost l₁ + rcost l₂ := by
  induction l₁ with
  | nil => simp [rcost]
  | cons j l ih => simp [rcost, ih]; omega

theorem lcost_append (l₁ l₂ : List Nat) : lcost (l₁ ++ l₂) = lcost l₁ + lcost l₂ := by
  induction l₁ with
  | nil => simp [lcost]
  | cons j l ih => simp [lcost, ih]; omega

theorem rcost_rep (n : Nat) : rcost (List.replicate n 1) = 37 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, rcost, ih]; omega

theorem lcost_rep (n : Nat) : lcost (List.replicate n 1) = 11 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, lcost, ih]; omega

theorem rep_add3 (b : Nat) : List.replicate (b + 3) (1 : Nat) = List.replicate b 1 ++ [1, 1, 1] := by
  induction b with
  | zero => rfl
  | succ b ih => rw [show b + 1 + 3 = (b + 3) + 1 by omega, List.replicate_succ, ih]; rfl

/-- One cycle of the steady regime: `X (a+1) M b` reaches `X a M (b+3)`, for every `a`, `b` and token list `M`. -/
theorem steady_cycle (a : Nat) (M : List Nat) (b : Nat) :
    steps (1389 + 144 * (a + b) + 3 * (rcost M + lcost M)) (X (a + 1) M b) = some (X a M (b + 3)) := by
  have h := cycle (List.replicate a 1 ++ M ++ List.replicate b 1)
  have l1 : [0, 0, 0] ++ List.replicate (a + 1) 1 ++ M ++ List.replicate b 1 ++ [0]
      = [0, 0, 0, 1] ++ (List.replicate a 1 ++ M ++ List.replicate b 1) ++ [0] := by
    simp [List.replicate_succ]
  have l2 : [0, 0, 0] ++ List.replicate a 1 ++ M ++ List.replicate (b + 3) 1 ++ [0]
      = [0, 0, 0] ++ (List.replicate a 1 ++ M ++ List.replicate b 1) ++ [1, 1, 1, 0] := by
    rw [rep_add3]; simp
  have e1 : X (a + 1) M b = (⟨app gl blank, app (tT [0, 0, 0, 1]) (app (tT (List.replicate a 1 ++ M ++
      List.replicate b 1)) (app (tT [0]) blank)), .A⟩ : Config) := by
    unfold X; rw [l1, tT_append, tT_append, ← app_app, ← app_app]
  have e2 : X a M (b + 3) = (⟨app gl blank, app (tT [0, 0, 0]) (app (tT (List.replicate a 1 ++ M ++
      List.replicate b 1)) (app (tT [1, 1, 1, 0]) blank)), .A⟩ : Config) := by
    unfold X; rw [l2, tT_append, tT_append, ← app_app, ← app_app]
  rw [e1, e2]
  rw [rcost_append, rcost_append, lcost_append, lcost_append, rcost_rep, rcost_rep, lcost_rep, lcost_rep] at h
  exact steps_congr trans (by omega) h

/-- The steady regime runs until the block of `t_5` in front is eaten: `X a M b` reaches `X 0 M (b + 3a)`. -/
theorem steady_run (a : Nat) (M : List Nat) (b : Nat) : ∃ n, steps n (X a M b) = some (X 0 M (b + 3 * a)) := by
  induction a generalizing b with
  | zero => exact ⟨0, rfl⟩
  | succ a ih =>
    obtain ⟨n, hn⟩ := ih (b + 3)
    have e : b + 3 + 3 * a = b + 3 * (a + 1) := by omega
    rw [e] at hn
    exact ⟨_, steps_seq trans (steady_cycle a M b) hn⟩

end H124153
