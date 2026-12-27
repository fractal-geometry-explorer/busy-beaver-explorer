import DMMap
import TM.History

/-!
# Few starts halt

DeepMind's map `DM.next` from `A 2 b`, for any `b`.  Every start of a level of the real run is of this form (`Levels.lean`).

Take two starts `b < b'` whose runs make the same kinds of moves.  They stay in order (`Lt`): in a state `A a b` the first run has the
smaller `b` and at least as large an `a`, in a state `B a b c` it has the same `a`, the larger `b` and the smaller `c`.  A halt needs
`a = b`, which then cannot hold in both runs.

A round is a row of doublings (`a < b`) and the move after it, which is of one of three kinds.  `few`: of the `b` with `b + 6 < 2^m`
fewer than `(3 (m + 2 R) + 1)^(R + 1)` halt within `R + 1` rounds.  `runs`: from all others the machine makes at least `R` steps.
-/

set_option autoImplicit false

namespace H113170.Few

open TM TM.History DM

/-- A doubling: the marker moves right. -/
def Dbl : State → Prop
  | .A a b => a < b
  | .B a b _ => a < b

instance (x : State) : Decidable (Dbl x) := by cases x <;> simp only [Dbl] <;> infer_instance

/-- The kind of a move that is not a doubling: 0 for `a = b`, else 1 or 2 by the parity of `a - b`. -/
def kind : State → Nat
  | .A a b => if a = b then 0 else 1 + (a - b) % 2
  | .B a b _ => if a = b then 0 else 1

def size : State → Nat
  | .A a b => a + b + 4
  | .B a b c => a + b + 2 * c + 4

/-! ## The moves -/

theorem A_dbl {a b : Nat} (h : a < b) : next (.A a b) = some (.A (2 * a + 2) (b - a - 1)) := ite_eq_left h
theorem B_dbl {a b c : Nat} (h : a < b) : next (.B a b c) = some (.B (2 * a + 2) (b - a - 1) c) := ite_eq_left h
theorem A_halt (a : Nat) : next (.A a a) = none := by
  simp only [next]; rw [ite_eq_right (Nat.lt_irrefl a), ite_eq_left trivial]
theorem A_even (b i : Nat) : next (.A (b + 2 * i + 1) b) = some (.A (2 * i + 2) (2 * b + 2)) := by
  simp only [next]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (b + 2 * i + 1 - b - 1) / 2 = i by omega]
theorem A_odd (b i : Nat) : next (.A (b + 2 * i + 2) b) = some (.B 2 (2 * i + 1) (b + 1)) := by
  simp only [next]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show (b + 2 * i + 2 - b - 1) / 2 = i by omega]
theorem B_eq (a c : Nat) : next (.B a a c) = some (.A 2 (4 * a + 2 * c + 6)) := by
  simp only [next]; rw [ite_eq_right (Nat.lt_irrefl a), ite_eq_left trivial]
theorem B_gt {a b : Nat} (c : Nat) (h : b < a) : next (.B a b c) = some (.A 2 (2 * a + 2 * c + 2)) := by
  simp only [next]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The moves, as cases. -/
theorem A_cases (a b : Nat) : a < b ∨ a = b ∨ (∃ i, a = b + 2 * i + 1) ∨ ∃ i, a = b + 2 * i + 2 := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · rcases Nat.mod_two_eq_zero_or_one (a - b) with e | e
    · exact .inr (.inr (.inr ⟨(a - b) / 2 - 1, by omega⟩))
    · exact .inr (.inr (.inl ⟨(a - b) / 2, by omega⟩))

/-! ## The order that moves keep -/

/-- The first state comes from the smaller start. -/
inductive Lt : State → State → Prop
  | A {a b a' b'} : a' ≤ a → b < b' → Lt (.A a b) (.A a' b')
  | B {a b b' c c'} : b' < b → c < c' → Lt (.B a b c) (.B a b' c')

def Ord (x y : State) : Prop := Lt x y ∨ Lt y x

theorem lt_dbl {x y x' y' : State} (l : Lt x y) (d : Dbl x) (d' : Dbl y) (e : next x = some x') (e' : next y = some y') : Lt x' y' := by
  cases l <;> simp only [Dbl] at d d'
  · rw [A_dbl d] at e; rw [A_dbl d'] at e'; cases e; cases e'; exact .A (by omega) (by omega)
  · rw [B_dbl d] at e; rw [B_dbl d'] at e'; cases e; cases e'; exact .B (by omega) (by omega)

theorem lt_turn {x y x' y' : State} (l : Lt x y) (d : ¬ Dbl x) (d' : ¬ Dbl y) (k : kind x = kind y) (e : next x = some x')
    (e' : next y = some y') : Lt x' y' := by
  cases l with
  | @A a b a' b' h₁ h₂ =>
    simp only [Dbl] at d d'
    simp only [kind] at k
    rcases A_cases a b with h | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact absurd h d
    · omega
    · rcases A_cases a' b' with h | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact absurd h d'
      · rw [A_halt] at e'; cases e'
      · rw [A_even] at e e'; cases e; cases e'; exact .A (by omega) (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at k; omega
    · rcases A_cases a' b' with h | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact absurd h d'
      · rw [A_halt] at e'; cases e'
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at k; omega
      · rw [A_odd] at e e'; cases e; cases e'; exact .B (by omega) (by omega)
  | @B a b b' c c' h₁ h₂ =>
    simp only [Dbl] at d d'
    simp only [kind] at k
    rcases Nat.lt_or_ge b a with h | h
    · rw [B_gt _ h] at e; rw [B_gt _ (by omega)] at e'; cases e; cases e'; exact .A (Nat.le_refl _) (by omega)
    · obtain rfl : a = b := by omega
      rw [ite_eq_left rfl, ite_eq_right (by omega)] at k; omega

theorem lt_halt {x y : State} (l : Lt x y) (e : next x = none) (e' : next y = none) : False := by
  cases l with
  | @A a b a' b' h₁ h₂ =>
    have t : ∀ a b, next (.A a b) = none → a = b := by
      intro a b e
      rcases A_cases a b with h | h | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [A_dbl h] at e; cases e
      · exact h
      · rw [A_even] at e; cases e
      · rw [A_odd] at e; cases e
    have := t _ _ e; have := t _ _ e'; omega
  | @B a b b' c c' _ _ =>
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · rw [B_dbl h] at e; cases e
    · rw [B_eq] at e; cases e
    · rw [B_gt _ h] at e; cases e

/-! ## Rows of doublings -/

/-- The number `a` of a state. -/
def fst : State → Nat
  | .A a _ => a
  | .B a _ _ => a

/-- After `r` doublings `a + 2` is `2^r` times larger, and the size has grown by `r`. -/
theorem run_size {r : Nat} {x y : State} (h : Run next Dbl r x y) : fst y + 2 = 2 ^ r * (fst x + 2) ∧ size y = size x + r ∧ ¬ Dbl y := by
  induction h with
  | stop d => exact ⟨by simp, rfl, d⟩
  | @go r x y z d e _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    have s : fst y + 2 = 2 * (fst x + 2) ∧ size y = size x + 1 := by
      cases x <;> simp only [Dbl] at d
      · rw [A_dbl d] at e; cases e; simp only [fst, size]; omega
      · rw [B_dbl d] at e; cases e; simp only [fst, size]; omega
    exact ⟨by rw [h₁, s.1, Nat.pow_succ, Nat.mul_assoc], by omega, h₃⟩

theorem run_lt {r m : Nat} {x y : State} (h : Run next Dbl r x y) (hm : size x < 2 ^ m) : r < m := by
  obtain ⟨h₁, h₂, _⟩ := run_size h
  have f : fst y + 2 ≤ size y := by cases y <;> simp only [fst, size] <;> omega
  apply Classical.byContradiction; intro hr
  have p : 2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  have q := Nat.mul_le_mul_left (2 ^ r) (show 2 ≤ fst x + 2 by omega)
  have l : r < 2 ^ r := Nat.lt_two_pow_self
  omega

theorem turn_size {x y : State} (d : ¬ Dbl x) (h : next x = some y) : size y ≤ 2 * size x + 4 := by
  cases x with
  | A a b =>
    rcases A_cases a b with h' | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact absurd h' d
    · rw [A_halt] at h; cases h
    · rw [A_even] at h; cases h; simp only [size]; omega
    · rw [A_odd] at h; cases h; simp only [size]; omega
  | B a b c =>
    rcases Nat.lt_trichotomy a b with h' | rfl | h'
    · exact absurd h' d
    · rw [B_eq] at h; cases h; simp only [size]; omega
    · rw [B_gt _ h'] at h; cases h; simp only [size]; omega

theorem run_ex (w : Nat) : ∀ x : State, size x ≤ fst x + w → ∃ r y, Run next Dbl r x y := by
  induction w with
  | zero => intro x h; cases x <;> simp only [fst, size] at h <;> omega
  | succ w ih =>
    intro x h
    by_cases d : Dbl x
    · have g : ∃ y, next x = some y ∧ size y ≤ fst y + w := by
        cases x <;> simp only [Dbl] at d <;> simp only [fst, size] at h
        · exact ⟨_, A_dbl d, by simp only [fst, size]; omega⟩
        · exact ⟨_, B_dbl d, by simp only [fst, size]; omega⟩
      obtain ⟨y, e, hy⟩ := g
      obtain ⟨r, z, h'⟩ := ih y hy
      exact ⟨r + 1, z, .go d e h'⟩
    · exact ⟨0, x, .stop d⟩

theorem walk : Walk next Dbl (fun _ => True) Ord size kind 3 2 where
  good _ _ := trivial
  irr h := by rcases h with h | h <;> cases h <;> omega
  kind_lt {x} := by cases x <;> simp only [kind] <;> split <;> omega
  halt _ _ l _ e e' := l.elim (fun l => lt_halt l e e') (fun l => lt_halt l e' e)
  dbl _ _ l d d' e e' := l.imp (fun l => lt_dbl l d d' e e') (fun l => lt_dbl l d' d e' e)
  keep _ _ l d d' k e e' := l.imp (fun l => lt_turn l d d' k e e') (fun l => lt_turn l d' d k.symm e' e)
  row _ hm h := run_lt h hm
  grow {r m x y z} _ hm h e := by
    obtain ⟨_, s, d⟩ := run_size h
    have a := turn_size d e
    have c := run_lt h hm
    have l : m < 2 ^ m := Nat.lt_two_pow_self
    rw [Nat.pow_add]; omega

/-! ## Few starts -/

/-- **Few starts halt.**  Of the `b` with `b + 6 < 2^m`, fewer than `(3 (m + 2 R) + 1)^(R + 1)` halt from `A 2 b` within `R + 1` rounds. -/
theorem few (R m : Nat) : ∃ L : List Nat, L.length < (3 * (m + 2 * R) + 1) ^ (R + 1) ∧
    ∀ b, b + 6 < 2 ^ m → Stops next Dbl R (.A 2 b) → b ∈ L := by
  have H : Chain (fun _ => True) Ord size (fun x => ∃ b, b + 6 < 2 ^ m ∧ x = .A 2 b) m := by
    refine ⟨fun _ _ => trivial, ?_, ?_⟩
    · rintro x ⟨b, h, rfl⟩; simp only [size]; omega
    · rintro x x' ⟨b, _, rfl⟩ ⟨b', _, rfl⟩
      rcases Nat.lt_trichotomy b b' with l | l | l
      · exact .inr (.inl (.A (Nat.le_refl _) l))
      · exact .inl (by rw [l])
      · exact .inr (.inr (.A (Nat.le_refl _) l))
  obtain ⟨l, hl, L, a, b⟩ := count walk R m _ H
  refine ⟨L.map fun | .A _ b => b | _ => 0, by simp only [List.length_map]; omega, fun k h h₂ => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨k, h, rfl⟩, h₂⟩, rfl⟩

/-- **All others run on.** -/
theorem runs (R b : Nat) (h : ¬ Stops next Dbl R (.A 2 b)) : ∃ n c, R ≤ n ∧ steps n (enc (.A 2 b)) = some c :=
  History.runs (δ := trans) (enc := enc) (Good := fun _ => True) (Dbl := Dbl) (turn := next)
    (fun {x y} _ e => by
      have s := step_rel x _ rfl; rw [e] at s
      obtain ⟨c, ⟨n, hn⟩, rfl⟩ := s
      exact ⟨trivial, _, Nat.succ_pos _, hn⟩)
    (fun x _ => run_ex (size x) x (by omega)) R _ trivial h

#print axioms few
#print axioms runs

end H113170.Few
