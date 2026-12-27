import TM.PairBlocks
import TM.KRun

/-!
# The maps of `TM.PairBlocks` in Lean's kernel, round by round

`round` is `PairBlocks.next` on natural numbers, written for a long run in the kernel (`TM/KRun.lean`): about 0.6 ms for a
round.  `PairBlocks.far` goes much further with compiled code (`native_decide`).
-/

namespace TM.PairRun

open TM.KRun

/-- A round start with its counts as numerals. -/
def emit (j : Bool) (u v : Nat) : Option (Bool × Nat × Nat) :=
  force u fun u => force v fun v => bif j then some (true, u, v) else some (false, u, v)

theorem emit_eq (j : Bool) (u v : Nat) : emit j u v = some (j, u, v) := by
  cases j <;> simp only [emit, force_eq] <;> rfl

/-- One round with the constants `k₀, k₁` and `b₀ - 1, b₁ - 1`; `none` when it halts (or when `u` would become -1). -/
def round (k₀ k₁ b₀ b₁ : Nat) : Bool × Nat × Nat → Option (Bool × Nat × Nat)
  | (j, u, v) =>
    bif Nat.blt u v then emit j (3 * u + bif j then k₁ else k₀) (v - u - 1)
    else bif Nat.blt (v + 1) u then
      force (3 * v + bif j then b₁ else b₀) fun x => bif x == 0 then none else emit (!j) (x - 1) (u - v - 2)
    else none

theorem round_cases {k₀ k₁ b₀ b₁ u v : Nat} {j : Bool} {t : Bool × Nat × Nat} (h : round k₀ k₁ b₀ b₁ (j, u, v) = some t) :
    (u < v ∧ t = (j, 3 * u + (if j then k₁ else k₀), v - u - 1)) ∨
    (v + 2 ≤ u ∧ 1 ≤ 3 * v + (if j then b₁ else b₀) ∧ t = (!j, 3 * v + (if j then b₁ else b₀) - 1, u - v - 2)) := by
  simp only [round, emit_eq, force_eq, cond_eq_ite, beq_iff_eq] at h
  generalize (if j = true then k₁ else k₀) = k at h ⊢
  generalize (if j = true then b₁ else b₀) = b at h ⊢
  split at h
  · rename_i h1; cases h; exact Or.inl ⟨blt_lt h1, rfl⟩
  · split at h
    · rename_i h1
      have := blt_lt h1
      split at h
      · cases h
      · cases h; exact Or.inr ⟨by omega, by omega, rfl⟩
    · cases h

def toInt (s : Bool × Nat × Nat) : PairBlocks.St := (s.1, s.2.1, s.2.2)

theorem round_next (P : PairBlocks.Par) {k₀ k₁ b₀ b₁ : Nat} (hP : P.κ₀ = k₀ ∧ P.κ₁ = k₁ ∧ P.β₀ + 1 = b₀ ∧ P.β₁ + 1 = b₁)
    {s t : Bool × Nat × Nat} (h : round k₀ k₁ b₀ b₁ s = some t) : PairBlocks.next P (toInt s) = some (toInt t) := by
  obtain ⟨j, u, v⟩ := s
  rw [show toInt (j, u, v) = (j, (u : Int), (v : Int)) from rfl]
  simp only [PairBlocks.next, PairBlocks.Par.κ, PairBlocks.Par.β]
  rcases round_cases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩
  · rw [ite_eq_right (show ¬((u : Int) = v ∨ (u : Int) = v + 1) by omega), ite_eq_left (show (u : Int) < v by omega)]
    simp only [toInt, Option.some.injEq, Prod.mk.injEq, true_and]
    cases j <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  · rw [ite_eq_right (show ¬((u : Int) = v ∨ (u : Int) = v + 1) by omega), ite_eq_right (show ¬(u : Int) < v by omega)]
    simp only [toInt, Option.some.injEq, Prod.mk.injEq, true_and]
    cases j <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h2 ⊢ <;> omega

/-- A run in the kernel is a run of the plain map. -/
theorem iter_orbit (P : PairBlocks.Par) {k₀ k₁ b₀ b₁ : Nat} (hP : P.κ₀ = k₀ ∧ P.κ₁ = k₁ ∧ P.β₀ + 1 = b₀ ∧ P.β₁ + 1 = b₁)
    {s t : Bool × Nat × Nat} {n : Nat} (h : iter (round k₀ k₁ b₀ b₁) n s = some t) :
    PairBlocks.orbit P (toInt s) n = some (toInt t) := by
  have := KRun.iter_orbit (o := PairBlocks.orbit P (toInt s)) (g := toInt)
    (fun k r t ho hr => by simp only [PairBlocks.orbit, ho, Option.bind, round_next P hP hr]) n 0 s t rfl h
  rwa [Nat.zero_add] at this

end TM.PairRun
