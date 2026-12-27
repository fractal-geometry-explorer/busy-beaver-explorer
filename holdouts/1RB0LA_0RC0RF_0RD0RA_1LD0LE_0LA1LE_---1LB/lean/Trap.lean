import Atm
import Cross4
/-! A second way for 1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB to be decided: an endless descent.

With the frame off on blocks `[5, 6]` over any non-empty stack, two moves give back the blocks `[5, 6]` over a stack
with one more run (`trap_step`).  So the machine never halts from there (`trap`): it is a translated cycle.  The
state arises exactly when a sweep crosses a last block of 6 cells (`cross_last6`). -/
namespace H77933
open TM

theorem trap_step (n : Nat) (sp : Sep) (S : List (Nat × Sep)) :
    next ⟨(n + 1, sp) :: S, false, [5, 6]⟩ = some ⟨(1, .mark) :: (3, .seam) :: (n, sp) :: S, true, [4, 3]⟩ ∧
    next ⟨(1, .mark) :: (3, .seam) :: (n, sp) :: S, true, [4, 3]⟩ = some ⟨(3, .seam) :: (n, sp) :: S, false, [5, 6]⟩ := by
  constructor
  · rw [show ([5, 6] : List Nat) = (4 + 1) :: [6] from rfl, next_open]; rfl
  · rfl

/-- From blocks `[5, 6]` with the frame off over a non-empty stack the rules apply for ever. -/
theorem trap : ∀ (k n : Nat) (sp : Sep) (S : List (Nat × Sep)),
    (∃ a, iterA k ⟨(n + 1, sp) :: S, false, [5, 6]⟩ = some a) ∧
    (∃ a, iterA k ⟨(1, .mark) :: (3, .seam) :: (n, sp) :: S, true, [4, 3]⟩ = some a) := by
  intro k
  induction k with
  | zero => intro n sp S; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  | succ k ih =>
    intro n sp S
    obtain ⟨h1, h2⟩ := trap_step n sp S
    constructor
    · obtain ⟨a, ha⟩ := (ih n sp S).2
      exact ⟨a, by simp only [iterA, h1]; exact ha⟩
    · obtain ⟨a, ha⟩ := (ih 2 .seam ((n, sp) :: S)).1
      exact ⟨a, by simp only [iterA, h2]; exact ha⟩

/-- A sweep that goes on into a last block of 6 cells ends one move before the endless descent. -/
theorem cross_last6 (t s : Nat) (sp : Sep) (X : List (Nat × Sep)) (hs : s % 2 = 1) :
    sweepA t sp X s [6] = some ⟨(1, .mark) :: (t + s / 2, sp) :: X, true, [4, 3]⟩ := by
  simp [sweepA, hs]

theorem iterA_split : ∀ (j k : Nat) (a b : AState), iterA j a = some b → iterA (j + k) a = iterA k b := by
  intro j
  induction j with
  | zero => intro k a b h; simp only [iterA, Option.some.injEq] at h; subst h; simp
  | succ j ih =>
    intro k a b h
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [iterA] at h ⊢
    cases e : next a with
    | none => rw [e] at h; cases h
    | some a' => rw [e] at h; exact ih k a' b h

theorem iterA_take : ∀ (k m : Nat) (a a' : AState), iterA (k + m) a = some a' → ∃ a₁, iterA k a = some a₁ := by
  intro k
  induction k with
  | zero => intro m a a' _; exact ⟨a, rfl⟩
  | succ k ih =>
    intro m a a' h
    rw [show k + 1 + m = (k + m) + 1 by omega] at h
    simp only [iterA] at h ⊢
    cases e : next a with
    | none => rw [e] at h; cases h
    | some b => rw [e] at h; exact ih m b a' h

/-- If the run from blank tape ever comes to blocks `[5, 6]` with the frame off over a non-empty stack, the Turing
machine does not halt. -/
theorem no_halt_of_trap (j n : Nat) (sp : Sep) (S : List (Nat × Sep))
    (h : iterA j start = some ⟨(n + 1, sp) :: S, false, [5, 6]⟩) : ¬ HaltsFromBlank := by
  apply no_halt_of_atm
  intro k
  obtain ⟨a, ha⟩ := (trap k n sp S).1
  have := iterA_split j k _ _ h
  rw [ha, Nat.add_comm] at this
  exact iterA_take k j _ _ this

/-- An example: from the round start `[2q + 1, 6]` the next opening is on blocks `[5, 6]`, so the round never ends. -/
theorem odd6_endless (q k : Nat) : ∃ a, iterA (k + 2) ⟨[], false, [2 * q + 1, 6]⟩ = some a := by
  have e1 : next ⟨[], false, [2 * q + 1, 6]⟩ = some ⟨(1, .mark) :: [(1 + (2 * q + 1) / 2, .bot)], true, [4, 3]⟩ :=
    cross_last6 1 (2 * q + 1) .bot [] (by omega)
  have e2 : next ⟨(1, .mark) :: [(1 + (2 * q + 1) / 2, .bot)], true, [4, 3]⟩ =
      some ⟨[(q + 1, .bot)], false, [5, 6]⟩ := by
    have : 1 + (2 * q + 1) / 2 = q + 1 := by omega
    rw [this]; rfl
  obtain ⟨a, ha⟩ := (trap k q .bot []).1
  exact ⟨a, by simp only [iterA, e1, e2]; exact ha⟩

end H77933
