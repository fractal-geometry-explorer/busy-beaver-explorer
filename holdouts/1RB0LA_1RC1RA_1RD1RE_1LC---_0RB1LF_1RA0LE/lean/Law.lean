import Replay
import Blank

/-!
# The machine can halt only after one shape has come up

The parity law of `Tokens.lean`, now about the Turing machine itself.  As long as the run from blank tape has not reached a *danger*
(C on a chain that touches a lone 1 with a gap behind it), every closed block is even, every gap is even and there is always a next move.  So if that
shape never comes, the machine never halts (`no_halt_without_danger`).
-/

namespace H124869

open TM

/-- Even gaps, and a last chain with blank tape behind it. -/
def GoodG : G → Prop
  | .nil => False
  | .last _ => True
  | .ch _ z r => z % 2 = 0 ∧ GoodG r

def Good (x : X) : Prop :=
  (∀ b ∈ x.L, b % 2 = 0) ∧
  if x.isD then 2 ≤ x.c ∧ ((x.g = 0 ∧ x.R = .nil) ∨ (x.g % 2 = 1 ∧ GoodG x.R))
  else x.c % 2 = 1 ∧ GoodG x.R

/-- C on a chain of two or more ones that touches a lone 1 with a gap behind it. -/
def Danger (x : X) : Prop := x.isD = false ∧ ∃ p z r, x.R = .ch (p + 1) 0 (.ch 0 z r)

theorem hd_even {L : List Nat} (h : ∀ b ∈ L, b % 2 = 0) : hd L % 2 = 0 := by
  cases L with
  | nil => rfl
  | cons b L => exact h b List.mem_cons_self

theorem tl_even {L : List Nat} (h : ∀ b ∈ L, b % 2 = 0) : ∀ b ∈ tl L, b % 2 = 0 := by
  cases L with
  | nil => exact h
  | cons b L => exact fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem cons_even {L : List Nat} {c : Nat} (h : ∀ b ∈ L, b % 2 = 0) (hc : c % 2 = 1) : ∀ b ∈ (c + 1) :: L, b % 2 = 0 := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · omega
  · exact h b hb

theorem push_good {p g : Nat} {R : G} (h : (g = 0 ∧ R = .nil) ∨ (g % 2 = 1 ∧ GoodG R)) : ∃ R', push p g R = some R' ∧ GoodG R' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hg, hR⟩
  · exact ⟨_, rfl, trivial⟩
  · match g, hg with
    | 1, _ => cases R with
      | nil => exact hR.elim
      | last q => exact ⟨_, rfl, rfl, hR⟩
      | ch q z r => exact ⟨_, rfl, rfl, hR⟩
    | g + 3, hg => cases R with
      | nil => exact hR.elim
      | last q => exact ⟨_, rfl, by omega, hR⟩
      | ch q z r => exact ⟨_, rfl, by omega, hR⟩

local macro "nums" : tactic => `(tactic| first | omega | (dsimp only; omega))

/-- **From a good configuration there is a next move, to a good one, unless it is a danger.** -/
theorem next_good {x : X} (h : Good x) (hd' : ¬ Danger x) : ∃ y t, next x = some (y, t) ∧ 1 ≤ t ∧ Good y := by
  obtain ⟨d, L, c, g, R⟩ := x
  obtain ⟨hL, h⟩ := h
  have e₁ : hd L % 2 = 0 := hd_even hL
  have e₂ : ∀ b ∈ tl L, b % 2 = 0 := tl_even hL
  cases d with
  | true =>
    simp only [ite_true] at h
    obtain ⟨hc, hg⟩ := h
    simp only [next, ite_true]
    by_cases ho : c % 2 = 1
    · obtain ⟨R', hp, hR'⟩ := push_good (p := c / 2) hg
      simp only [ho, ite_true, hp]
      exact ⟨_, _, rfl, by nums, hL, rfl, hR'⟩
    · obtain ⟨R', hp, hR'⟩ := push_good (p := c / 2 - 1) hg
      simp only [ho, ite_false, show c ≠ 0 by nums, hp]
      exact ⟨_, _, rfl, by nums, tl_even e₂, by nums, Or.inr ⟨by nums, hR'⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨hc, hR⟩ := h
    simp only [next, Bool.false_eq_true, ite_false]
    cases R with
    | nil => exact hR.elim
    | last p => exact ⟨_, _, rfl, by nums, cons_even hL hc, by nums, Or.inl ⟨rfl, rfl⟩⟩
    | ch p z r =>
      obtain ⟨hz, hr⟩ := hR
      match z, hz with
      | 0, _ =>
        cases r with
        | nil => exact hr.elim
        | last q =>
          cases p with
          | zero => simp only [hc, ite_true]; exact ⟨_, _, rfl, by nums, tl_even e₂, by nums, Or.inr ⟨by nums, trivial⟩⟩
          | succ p =>
            cases q with
            | zero => exact ⟨_, _, rfl, by nums, hL, by nums, Or.inl ⟨rfl, rfl⟩⟩
            | succ q => exact ⟨_, _, rfl, by nums, hL, by nums, Or.inr ⟨by nums, trivial⟩⟩
        | ch q z r =>
          cases p with
          | zero => simp only [hc, ite_true]; exact ⟨_, _, rfl, by nums, tl_even e₂, by nums, Or.inr ⟨by nums, hr⟩⟩
          | succ p =>
            cases q with
            | zero => exact (hd' ⟨rfl, p, z, r, rfl⟩).elim
            | succ q => exact ⟨_, _, rfl, by nums, hL, by nums, Or.inr ⟨by nums, hr⟩⟩
      | 2, _ =>
        cases r with
        | nil => exact hr.elim
        | last q => exact ⟨_, _, rfl, by nums, cons_even hL hc, by nums, hr⟩
        | ch q z r => exact ⟨_, _, rfl, by nums, cons_even hL hc, by nums, hr⟩
      | z + 4, hz =>
        cases r with
        | nil => exact hr.elim
        | last q => exact ⟨_, _, rfl, by nums, cons_even hL hc, by nums, Or.inr ⟨by nums, hr⟩⟩
        | ch q z r => exact ⟨_, _, rfl, by nums, cons_even hL hc, by nums, Or.inr ⟨by nums, hr⟩⟩

/-- The block machine reaches `y` from `x`. -/
inductive Reach : X → X → Prop
  | refl (x : X) : Reach x x
  | next {x y z : X} {t : Nat} (h : Reach x y) (n : next y = some (z, t)) : Reach x z

theorem start_good : Good start :=
  ⟨fun _ h => (nomatch h), by simp [start]⟩

/-- **If the run from blank tape never comes to a danger, the machine never halts.** -/
theorem no_halt_without_danger (h : ∀ x, Reach start x → ¬ Danger x) : ¬ HaltsFromBlank := by
  have run : ∀ n, ∃ m y, n ≤ m ∧ steps m init = some y.cfg ∧ Reach start y ∧ Good y := by
    intro n
    induction n with
    | zero => exact ⟨3, start, by omega, start_cfg, .refl _, start_good⟩
    | succ n ih =>
      obtain ⟨m, y, hm, hs, hr, hg⟩ := ih
      obtain ⟨z, t, hz, ht, hg'⟩ := next_good hg (h y hr)
      exact ⟨m + t, z, by omega, steps_seq trans hs (next_sound hz), .next hr hz, hg'⟩
  refine not_halts_of_forall trans fun n => ?_
  obtain ⟨m, y, hm, hs, -, -⟩ := run n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact steps_le trans hs

#print axioms no_halt_without_danger

end H124869
