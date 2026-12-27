import Sweep
import TM.History
import TM.MapOrbit

/-!
# Few starts lead to a halt

The frames `Ph.f x y` are the tapes `B(x, y) = 0^∞ 1^(2x) F> 1^y 0^∞`.  From one of them to the next the frame map of `Phases.lean` makes a sweep and
one of a few turns, added up here to `turn` (`turn_iter`, for every `x` and `y`).  It is the wiki's rule map (`Tent.lean`), where a visit with `y = 0`
is passed over.

Two states are comparable (`Ord`) if one of them has the smaller or equal `x` and the larger or equal `y`, and they differ.  Take two comparable starts
whose runs make the same kinds of turns (`kind`, six kinds).  They stay comparable, and a halt needs `y = 2 x + 1`, which cannot hold in both runs
(`ord_step`).

`few`: for every `y`, of all `x`, fewer than `7^(R + 1)` halt within `R + 1` turns.  `halts` and `runs` say what this means for the machine.  The run
from blank tape comes to `x = 2`, `y = 2`.
-/

set_option autoImplicit false

namespace H151878.Few

open TM TM.History

/-! ## Turns -/

/-- The next visit from `B(x, y)`, `X = 2 x`. -/
def go (X y : Nat) : Option (Nat × Nat) :=
  if y = X + 1 then none
  else if y = X then some (2, 2 * y + 4)
  else if y = X + 2 then some (2, 2 * X + 2)
  else if y = X + 3 then some (2, 2 * X + 4)
  else if X = y + 1 then some (2, 2 * X - 2)
  else if X = y + 3 then some (2, 2 * y + 6)
  else if X < y then some (X + 2, y - X - 3)
  else if y % 2 = 0 then some (y + 2, X - y)
  else some (y + 3, X - y - 3)

def turn (p : Nat × Nat) : Option (Nat × Nat) := go (2 * p.1) p.2

def fr (p : Nat × Nat) : Ph := .f p.1 p.2

/-- After some frames, at least one, comes the outcome `o`. -/
def To (p : Ph) (o : Option (Nat × Nat)) : Prop := ∃ j, iter (j + 1) p = o.map fr

theorem To.cons {p q : Ph} {o : Option (Nat × Nat)} (h : next p = some q) (t : To q o) : To p o := by
  obtain ⟨j, t⟩ := t
  exact ⟨j + 1, by rw [iter, h]; exact t⟩

theorem To.of {p : Ph} (j : Nat) (x y X Y : Nat) (h : iter (j + 1) p = some (.f x y)) (e : go X Y = some (x, y)) : To p (go X Y) :=
  ⟨j, by rw [h, e]; rfl⟩

theorem go_eq (X : Nat) : go X X = some (2, 2 * X + 4) := by unfold go; rw [ite_eq_right (by omega), ite_eq_left rfl]
theorem go_two (X : Nat) : go X (X + 2) = some (2, 2 * X + 2) := by
  unfold go; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
theorem go_three (X : Nat) : go X (X + 3) = some (2, 2 * X + 4) := by
  unfold go; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
theorem go_big (X r : Nat) : go X (X + 4 + r) = some (X + 2, r + 1) := by
  unfold go
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), show X + 4 + r - X - 3 = r + 1 by omega]
theorem go_one (y : Nat) : go (y + 1) y = some (2, 2 * y) := by
  unfold go
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
    show 2 * (y + 1) - 2 = 2 * y by omega]
theorem go_low (y : Nat) : go (y + 3) y = some (2, 2 * y + 6) := by
  unfold go
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]
theorem go_even (y i : Nat) (h : y % 2 = 0) : go (y + 2 * i + 2) y = some (y + 2, 2 * i + 2) := by
  unfold go
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h, show y + 2 * i + 2 - y = 2 * i + 2 by omega]
theorem go_odd (y i : Nat) (h : y % 2 = 1) : go (y + 2 * i + 5) y = some (y + 3, 2 * i + 2) := by
  unfold go
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show y + 2 * i + 5 - y - 3 = 2 * i + 2 by omega]

theorem To.cast {p : Ph} {X Y X' Y' : Nat} (h : To p (go X Y)) (e : X = X') (e' : Y = Y') : To p (go X' Y') := e ▸ e' ▸ h

/-- Two 1-blocks left of the gap, nothing between: `e (l + 1) 0 (r + 1)`. -/
theorem e_zero (l : Nat) : ∀ r, To (.e (l + 1) 0 (r + 1)) (go (l + 1) (l + 1 + 2 + r))
  | 0 => .of 1 _ _ _ _ rfl (go_two _)
  | 1 => .of 1 _ _ _ _ rfl (go_three _)
  | r + 2 => .cast (.of 0 _ _ _ _ rfl (go_big (l + 1) r)) rfl (by omega)

theorem next_one (l : Nat) : next (.e l 1 1) = some (.k (l + 2) 2) := by cases l <;> rfl
theorem next_h (l r : Nat) : next (.e l 1 (r + 2)) = some (.h (l + 2) 0 (r + 1)) := by cases l <;> rfl

/-- The end of a sweep at a last 1. -/
theorem e_one (l : Nat) (hl : l % 2 = 0) : ∀ j, To (.e l (j + 1) 1) (go (2 * j + 2 + l) (l + 2))
  | 0 => .cons (next_one l) (.cast (.of 2 _ _ _ _ rfl (go_eq (l + 2))) (by omega) rfl)
  | j + 1 => .cast (.of 2 _ _ _ _ rfl (go_even (l + 2) j (by omega))) (by omega) rfl

/-- **From inside a sweep to the next visit.** -/
theorem e_go : ∀ J l r, l % 2 = 0 → 1 ≤ J + l → To (.e l J (r + 1)) (go (2 * J + l) (r + 2 + l))
  | 0, l, r, _, h => by
    obtain ⟨l, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
    exact (e_zero l r).cast (by omega) (by omega)
  | J + 1, l, 0, hl, _ => (e_one l hl J).cast (by omega) (by omega)
  | 1, l, 1, _, _ => ⟨1, by unfold go; rw [ite_eq_left (by omega), iter, next_h]; rfl⟩
  | 1, l, r + 2, _, _ => .cons (next_h l (r + 1)) (.cons (q := .e (l + 2) 0 (r + 1)) rfl
      ((e_zero (l + 1) r).cast (by omega) (by omega)))
  | 2, l, 1, _, _ => .cons (q := .h (l + 2) 1 1) rfl (.cons (q := .e (l + 2) 0 1) rfl
      (.cast (.of 1 _ _ _ _ rfl (go_one (l + 3))) (by omega) (by omega)))
  | 3, l, 1, _, _ => .cons (q := .h (l + 2) 2 1) rfl (.cons (q := .e (l + 2) 1 1) rfl
      (.cast (.of 3 _ _ _ _ rfl (go_low (l + 3))) (by omega) (by omega)))
  | j + 4, l, 1, _, _ => .cons (q := .h (l + 2) (j + 3) 1) rfl (.cons (q := .e (l + 2) (j + 2) 1) rfl
      (.cast (.of 2 _ _ _ _ rfl (go_odd (l + 3) j (by omega))) (by omega) (by omega)))
  | J + 2, l, r + 2, hl, _ => .cons (q := .h (l + 2) (J + 1) (r + 2)) rfl (.cons (q := .e (l + 2) (J + 1) (r + 1)) rfl
      ((e_go (J + 1) (l + 2) r (by omega) (by omega)).cast (by omega) (by omega)))

/-- **The turn, from the frame map.** -/
theorem turn_iter (p : Nat × Nat) : To (fr p) (turn p) := by
  obtain ⟨x, y⟩ := p
  show To (.f x y) (go (2 * x) y)
  match x, y with
  | 0, 0 => exact ⟨2, rfl⟩
  | x + 1, 0 => exact .cast (.of 1 _ _ _ _ rfl (go_even 0 x rfl)) (by omega) rfl
  | 0, 1 => exact ⟨0, rfl⟩
  | 1, 1 => exact ⟨3, rfl⟩
  | 2, 1 => exact ⟨4, rfl⟩
  | x + 3, 1 => exact .cast (.of 3 _ _ _ _ rfl (go_odd 1 x rfl)) (by omega) rfl
  | 0, 2 => exact ⟨3, rfl⟩
  | 0, 3 => exact ⟨3, rfl⟩
  | 0, y + 4 => exact .cast (.of 2 _ _ _ _ rfl (go_big 0 y)) rfl (by omega)
  | x + 1, y + 2 => exact .cons (q := .e 0 (x + 1) (y + 1)) rfl ((e_go (x + 1) 0 y rfl (by omega)).cast (by omega) (by omega))

theorem reach : ∀ k p p', iter k p = some p' → ∃ n, k ≤ n ∧ steps n p.cfg = some p'.cfg := reach_iter

theorem link {p q : Nat × Nat} (e : turn p = some q) : ∃ n, 0 < n ∧ steps n (fr p).cfg = some (fr q).cfg := by
  obtain ⟨j, h⟩ := turn_iter p
  rw [e] at h
  obtain ⟨n, l, h⟩ := reach_iter _ _ _ h
  exact ⟨n, by omega, h⟩

theorem stop : ∀ (j : Nat) (p : Ph), iter j p = none → Halts trans p.cfg
  | 0, _, h => by cases h
  | j + 1, p, h => by
    cases e : next p with
    | none => exact none_halts p e
    | some q =>
      rw [iter, e] at h
      obtain ⟨n, -, s⟩ := next_sound p q e
      exact Halts.pre ⟨n, s⟩ (stop j q h)

/-- A start that ends halts on the machine. -/
theorem halts : ∀ (R : Nat) (p : Nat × Nat), Ends turn R p → Halts trans (fr p).cfg
  | 0, p, h => by
    obtain ⟨j, e⟩ := turn_iter p
    rw [show turn p = none from h] at e
    exact stop _ _ e
  | R + 1, p, h => by
    rcases h with h | ⟨q, e, h⟩
    · exact halts 0 p h
    · obtain ⟨n, -, s⟩ := link e
      exact Halts.pre ⟨n, s⟩ (halts R q h)

/-! ## The order -/

/-- `p` has at most the `x` and at least the `y` of `q`, and they differ. -/
def Low (p q : Nat × Nat) : Prop := p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧ (p.1 < q.1 ∨ q.2 < p.2)

def Ord (p q : Nat × Nat) : Prop := Low p q ∨ Low q p

/-- The kind of a turn.  The label of a halt does not matter. -/
def kind (p : Nat × Nat) : Nat :=
  if p.2 = 2 * p.1 + 2 ∨ p.2 = 2 * p.1 + 3 then 3
  else if p.2 = 2 * p.1 ∨ 2 * p.1 = p.2 + 1 then 4
  else if 2 * p.1 = p.2 + 3 then 5
  else if 2 * p.1 < p.2 then 2
  else p.2 % 2

theorem kind_lt (p : Nat × Nat) : kind p < 6 := by
  unfold kind; repeat' split
  all_goals omega

theorem ord_irr {p : Nat × Nat} : ¬ Ord p p := by
  rintro (⟨-, -, h⟩ | ⟨-, -, h⟩) <;> omega

/-- The turns by kind. -/
theorem rows (x y : Nat) : (y = 2 * x + 1 ∧ turn (x, y) = none) ∨
    (kind (x, y) = 4 ∧ y = 2 * x ∧ turn (x, y) = some (2, 4 * x + 4)) ∨
    (kind (x, y) = 3 ∧ y = 2 * x + 2 ∧ turn (x, y) = some (2, 4 * x + 2)) ∨
    (kind (x, y) = 3 ∧ y = 2 * x + 3 ∧ turn (x, y) = some (2, 4 * x + 4)) ∨
    (kind (x, y) = 4 ∧ 2 * x = y + 1 ∧ turn (x, y) = some (2, 2 * y)) ∨
    (kind (x, y) = 5 ∧ 2 * x = y + 3 ∧ turn (x, y) = some (2, 2 * y + 6)) ∨
    (kind (x, y) = 2 ∧ 2 * x + 4 ≤ y ∧ turn (x, y) = some (2 * x + 2, y - 2 * x - 3)) ∨
    (kind (x, y) = 0 ∧ y + 2 ≤ 2 * x ∧ turn (x, y) = some (y + 2, 2 * x - y)) ∨
    (kind (x, y) = 1 ∧ y + 5 ≤ 2 * x ∧ turn (x, y) = some (y + 3, 2 * x - y - 3)) := by
  simp only [turn, kind]
  by_cases h₁ : y = 2 * x + 1
  · exact .inl ⟨h₁, ite_eq_left h₁⟩
  by_cases h₂ : y = 2 * x
  · subst h₂
    refine .inr (.inl ⟨?_, rfl, by rw [go_eq, show 2 * (2 * x) = 4 * x by omega]⟩)
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  by_cases h₃ : y = 2 * x + 2
  · subst h₃
    exact .inr (.inr (.inl ⟨ite_eq_left (.inl rfl), rfl, by rw [go_two, show 2 * (2 * x) = 4 * x by omega]⟩))
  by_cases h₄ : y = 2 * x + 3
  · subst h₄
    exact .inr (.inr (.inr (.inl ⟨ite_eq_left (.inr rfl), rfl, by rw [go_three, show 2 * (2 * x) = 4 * x by omega]⟩)))
  rw [ite_eq_right (by omega)]
  by_cases h₅ : 2 * x = y + 1
  · refine .inr (.inr (.inr (.inr (.inl ⟨ite_eq_left (.inr h₅), h₅, ?_⟩))))
    rw [h₅, go_one]
  rw [ite_eq_right (by omega)]
  by_cases h₆ : 2 * x = y + 3
  · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨ite_eq_left h₆, h₆, ?_⟩)))))
    rw [h₆, go_low]
  rw [ite_eq_right h₆]
  by_cases h₇ : 2 * x < y
  · obtain ⟨r, rfl⟩ : ∃ r, y = 2 * x + 4 + r := ⟨y - 2 * x - 4, by omega⟩
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨ite_eq_left h₇, by omega, ?_⟩))))))
    rw [go_big, show 2 * x + 4 + r - 2 * x - 3 = r + 1 by omega]
  rw [ite_eq_right h₇]
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, by omega, ?_⟩)))))))
    obtain ⟨i, e⟩ : ∃ i, 2 * x = y + 2 * i + 2 := ⟨(2 * x - y - 2) / 2, by omega⟩
    rw [e, go_even y i h, show y + 2 * i + 2 - y = 2 * i + 2 by omega]
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h, by omega, ?_⟩)))))))
    obtain ⟨i, e⟩ : ∃ i, 2 * x = y + 2 * i + 5 := ⟨(2 * x - y - 5) / 2, by omega⟩
    rw [e, go_odd y i h, show y + 2 * i + 5 - y - 3 = 2 * i + 2 by omega]

theorem low_step {p q : Nat × Nat} (o : Low p q) (hk : kind p = kind q) :
    (turn p = none → turn q = none → False) ∧ ∀ p' q', turn p = some p' → turn q = some q' → Ord p' q' := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  obtain ⟨o₁, o₂, o₃⟩ := o
  dsimp only at o₁ o₂ o₃
  constructor
  · intro h h'
    rcases rows x y with r | r | r | r | r | r | r | r | r <;> rcases rows x' y' with r' | r' | r' | r' | r' | r' | r' | r' | r' <;>
      first | omega | (simp only [h, h', reduceCtorEq, and_false] at r r')
  · intro p' q' h h'
    rcases rows x y with r | r | r | r | r | r | r | r | r <;> rcases rows x' y' with r' | r' | r' | r' | r' | r' | r' | r' | r' <;>
      first
      | omega
      | (simp only [h, h', reduceCtorEq, and_false] at r r'; done)
      | (simp only [h, h', Option.some.injEq, Prod.ext_iff] at r r'
         simp only [Ord, Low]
         omega)

/-- **One turn keeps the starts comparable, and not both runs halt.** -/
theorem ord_step {p q : Nat × Nat} (o : Ord p q) (hk : kind p = kind q) :
    (turn p = none → turn q = none → False) ∧ ∀ p' q', turn p = some p' → turn q = some q' → Ord p' q' := by
  rcases o with o | o
  · exact low_step o hk
  · obtain ⟨a, b⟩ := low_step o hk.symm
    exact ⟨fun h h' => a h' h, fun p' q' h h' => (b q' p' h' h).symm⟩

/-! ## Few starts -/

/-- **Few starts halt.**  For every `y`: of all `x`, fewer than `7^(R + 1)` halt from `B(x, y)` within `R + 1` turns. -/
theorem few (y R : Nat) : ∃ L : List Nat, L.length < 7 ^ (R + 1) ∧ ∀ x, Ends turn R (x, y) → x ∈ L := by
  obtain ⟨l, hl, L, a, b⟩ := count_all (turn := turn) Ord ord_irr kind_lt ord_step R (fun p => ∃ x, p = (x, y)) (by
    rintro p q ⟨x, rfl⟩ ⟨z, rfl⟩
    simp only [Ord, Low]
    rcases Nat.lt_trichotomy x z with h | h | h
    · exact .inr (.inl (by omega))
    · exact .inl (by rw [h])
    · exact .inr (.inr (by omega)))
  refine ⟨L.map (·.1), by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, fun x h => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨x, rfl⟩, h⟩, rfl⟩

/-- **From every other start the machine runs on.** -/
theorem runs (R : Nat) (p : Nat × Nat) (h : ¬ Ends turn R p) : ∃ n c, R ≤ n ∧ steps n (fr p).cfg = some c :=
  runs_all (δ := trans) (enc := fun p => (fr p).cfg) (fun e => link e) R p h

#print axioms few
#print axioms halts
#print axioms runs

end H151878.Few
