import ListMachine

/-!
# 1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF: a way never to halt, at the right end

A trip to the right that reaches the blank right end in state E never comes back (`never_back`): if this happens once in the run from
blank tape, the machine never halts (`not_halts_of_E`). `E_happens`: it does happen after a turn at the right end, whatever stands
further left, if the runs of 1s next to the right end are 2, 6, 6, 2, 7, 2, 7. Nothing is claimed about the run from blank tape, where it has not been
seen.
-/

namespace H13552

open TM

theorem orbit_E (t : Two) {n m : Nat} {L : List Nat} (h : orbit next t n = some (.r .E m L [])) :
    ∀ k, orbit next t (n + k) = some (.r .E (m + k) L [])
  | 0 => h
  | k + 1 => by
    show (orbit next t (n + k)).bind next = _
    rw [orbit_E t h k]; rfl

/-- **A trip that reaches the right end in state E goes on for ever.** -/
theorem never_back {t : Two} {n m : Nat} {L : List Nat} (h : orbit next t n = some (.r .E m L [])) (k : Nat) :
    orbit next t k ≠ none := by
  intro hk
  have keep : ∀ j, orbit next t (k + j) = none := fun j => by
    induction j with
    | zero => exact hk
    | succ j ih => show (orbit next t (k + j)).bind next = none; rw [ih]; rfl
  have h₁ := orbit_E t h k
  rw [Nat.add_comm, keep n] at h₁
  cases h₁

/-- **One arrival at the right end in state E, and the machine never halts from blank tape.** -/
theorem not_halts_of_E {n m : Nat} {L : List Nat} (h : orbit next start n = some (.r .E m L [])) : ¬HaltsFromBlank := by
  rw [halts_iff]
  rintro ⟨k, s, R, hk, hs⟩
  refine never_back h (k + 1) ?_
  show (orbit next start k).bind next = none
  rw [hk]; rcases hs with rfl | rfl <;> rfl

set_option maxRecDepth 20000 in
/-- **Such an arrival is possible**: the head has just turned at the right end, and the next runs of 1s are 2, 6, 6, 2, 7, 2, 7 (the list holds the
lengths less one), with any list behind them. -/
theorem E_happens (L : List Nat) : ∃ m L', orbit next (.l .A (1 :: 5 :: 5 :: 1 :: 6 :: 1 :: 6 :: L) [.b, .a]) 165 = some (.r .E m L' []) :=
  ⟨_, _, rfl⟩

end H13552
