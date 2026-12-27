import TM.History

/-!
# A walk on pairs `(n, k)` with doublings: few starts halt

One turn, for odd `n` and `k ≥ 1`: a doubling `(2n + 7, k - (n+5)/2)`, a failed doubling `(n + 6 - 2k, 2k)` with the other letter, or the end
of an epoch, after which the next one starts from `(1, k')` or `(3, k')`, where `k'` is `2k` or `2k + 2`.  `k = 1` is the halt.

Take two states with the same letter, where the first has the smaller `k` and at least as large an `n` (`Lt`).  If both make the same kind of
turn, this order is kept (`lt_turn`), and they cannot both halt, since a halt needs `k = 1`.  A row of doublings from D counts as one entry of
the history; below the size `2^m` it is shorter than `m` (`run_lt`).  So this is a walk of `TM/History.lean` (`walk`).

`few`: of the starts `(D, c, k)` with `c + 2k < 2^m`, `c` a fixed odd number, fewer than `(3 (m + 3R) + 1)^(R + 1)` halt within `R + 1` rounds.

Used by `lean/Few.lean` of 1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB and 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD, two machines
with this walk on their left-end or right-end tapes.
-/

namespace TM.PairWalk

open TM.History

/-- `(d, n, k)`: `d` tells the two letters apart, `true` is the one with rows of doublings (called D). -/
abbrev Pt := Bool × Nat × Nat

/-! ## Turns -/

/-- A doubling from `D`. -/
def Dbl (x : Pt) : Prop := x.1 = true ∧ x.2.1 + 5 < 2 * x.2.2

instance (x : Pt) : Decidable (Dbl x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The states of the walk. -/
def Odd (x : Pt) : Prop := x.2.1 % 2 = 1 ∧ 1 ≤ x.2.2

/-- One turn of the walk, for odd `n` and `k ≥ 1`; `none` is the halt. -/
def turn : Pt → Option Pt
  | (s, n, k) =>
    if k = 1 then none
    else if 2 * k < n + 5 then some (!s, n + 6 - 2 * k, 2 * k)
    else match s with
      | true => if 2 * k = n + 5 then some (true, 1, 2 * k + 2) else some (true, 2 * n + 7, k - (n + 5) / 2)
      | false => if (k - (n + 5) / 2) % 2 = 0 then some (true, 1, 2 * k) else some (true, 3, 2 * k)

theorem turnD (n k : Nat) : turn (true, n, k) = if k = 1 then none else if 2 * k < n + 5 then some (false, n + 6 - 2 * k, 2 * k)
    else if 2 * k = n + 5 then some (true, 1, 2 * k + 2) else some (true, 2 * n + 7, k - (n + 5) / 2) := rfl

theorem turnA (n k : Nat) : turn (false, n, k) = if k = 1 then none else if 2 * k < n + 5 then some (true, n + 6 - 2 * k, 2 * k)
    else if (k - (n + 5) / 2) % 2 = 0 then some (true, 1, 2 * k) else some (true, 3, 2 * k) := rfl

theorem turn_odd {x y : Pt} (hx : Odd x) (h : turn x = some y) : Odd y := by
  obtain ⟨s, n, k⟩ := x
  obtain ⟨h₁, h₂⟩ := hx
  simp only at h₁ h₂
  cases s
  case' false => rw [turnA] at h
  case' true => rw [turnD] at h
  all_goals
    repeat' split at h
    all_goals first | contradiction | (cases h; refine ⟨?_, ?_⟩ <;> simp only <;> omega)

/-! ## The order that turns keep -/

/-- The first state has the smaller `k` and at least as large an `n`. -/
def Lt (x y : Pt) : Prop := x.1 = y.1 ∧ x.2.2 < y.2.2 ∧ y.2.1 ≤ x.2.1

/-- In order, one way or the other. -/
def Ord (x y : Pt) : Prop := Lt x y ∨ Lt y x

/-- The kind of a turn that is not a doubling from `D`: 0 for a failed doubling, 1 and 2 for the end of an epoch. -/
def kind : Pt → Nat
  | (_, n, k) => if 2 * k < n + 5 then 0 else 1 + (k - (n + 5) / 2) % 2

theorem kind_lt (x : Pt) : kind x < 3 := by unfold kind; repeat' split
                                            all_goals omega

theorem lt_turn {x y x' y' : Pt} (hx : Odd x) (hy : Odd y) (h : Lt x y) (dx : ¬ Dbl x) (dy : ¬ Dbl y) (hk : kind x = kind y)
    (ex : turn x = some x') (ey : turn y = some y') : Lt x' y' := by
  obtain ⟨s, n, k⟩ := x
  obtain ⟨s', n', k'⟩ := y
  obtain ⟨rfl, h₁, h₂⟩ := h
  obtain ⟨o₁, o₂⟩ := hx
  obtain ⟨o₃, o₄⟩ := hy
  have hk' : (if 2 * k < n + 5 then 0 else 1 + (k - (n + 5) / 2) % 2) = (if 2 * k' < n' + 5 then 0 else 1 + (k' - (n' + 5) / 2) % 2) := hk
  simp only at h₁ h₂ o₁ o₂ o₃ o₄
  cases s
  case' false => rw [turnA] at ex ey
  case' true =>
    replace dx : ¬ n + 5 < 2 * k := fun h => dx ⟨rfl, h⟩
    replace dy : ¬ n' + 5 < 2 * k' := fun h => dy ⟨rfl, h⟩
    rw [turnD] at ex ey
  all_goals
    repeat' split at ex
    all_goals repeat' split at ey
    all_goals first
      | contradiction
      | (exfalso; simp (disch := omega) only [ite_eq_right, ite_eq_left] at hk'; omega)
      | (cases ex; cases ey; refine ⟨rfl, ?_, ?_⟩ <;> simp only <;> omega)

theorem lt_halt {x y : Pt} (h : Lt x y) (hx : Odd x) (ex : turn x = none) (ey : turn y = none) : False := by
  obtain ⟨s, n, k⟩ := x
  obtain ⟨s', n', k'⟩ := y
  obtain ⟨rfl, h₁, h₂⟩ := h
  obtain ⟨_, o₂⟩ := hx
  have t : ∀ s n k, turn (s, n, k) = none → k = 1 := by
    intro s n k e
    cases s
    case' false => rw [turnA] at e
    case' true => rw [turnD] at e
    all_goals
      repeat' split at e
      all_goals first | assumption | cases e
  have := t _ _ _ ex; have := t _ _ _ ey
  simp only at h₁; omega

/-! ## Rows of doublings -/

theorem dbl_turn {x : Pt} (h : Dbl x) (hx : Odd x) : ∃ n k, x = (true, n, k) ∧ turn x = some (true, 2 * n + 7, k - (n + 5) / 2) ∧ n + 5 < 2 * k ∧ n % 2 = 1 := by
  obtain ⟨s, n, k⟩ := x
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨o, _⟩ := hx
  simp only at h₁ h₂ o; subst h₁
  refine ⟨n, k, rfl, ?_, h₂, o⟩
  rw [turnD, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem run_ex (w : Nat) : ∀ x : Pt, Odd x → x.2.2 ≤ w → ∃ r y, Run turn Dbl r x y := by
  induction w with
  | zero => intro x hx h; have := hx.2; omega
  | succ w ih =>
    intro x hx h
    by_cases d : Dbl x
    · obtain ⟨n, k, rfl, e, h₁, h₂⟩ := dbl_turn d hx
      obtain ⟨r, y, h'⟩ := ih _ (turn_odd hx e) (by simp only at h ⊢; omega)
      exact ⟨r + 1, y, .go d e h'⟩
    · exact ⟨0, x, .stop d⟩

/-- The size of a state. -/
def size (x : Pt) : Nat := x.2.1 + 2 * x.2.2

/-- After `r` doublings `n + 7` is `2^r` times larger, and the size has grown by `2 r`. -/
theorem run_size {r : Nat} {x y : Pt} (h : Run turn Dbl r x y) (hx : Odd x) :
    y.2.1 + 7 = 2 ^ r * (x.2.1 + 7) ∧ size y = size x + 2 * r ∧ Odd y ∧ ¬ Dbl y := by
  induction h with
  | stop d => exact ⟨by simp, by simp, hx, d⟩
  | @go r x y z d e _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (turn_odd hx e)
    obtain ⟨n, k, rfl, e', h₄, h₅⟩ := dbl_turn d hx
    rw [e'] at e; cases e
    refine ⟨?_, ?_, h₃⟩
    · rw [h₁, Nat.pow_succ, Nat.mul_assoc]; congr 1
    · rw [h₂]; simp only [size]; omega

theorem run_lt {r m : Nat} {x y : Pt} (h : Run turn Dbl r x y) (hx : Odd x) (hm : size x < 2 ^ m) : r < m := by
  obtain ⟨h₁, h₂, h₃, _⟩ := run_size h hx
  have := h₃.2
  have := hx.1
  apply Classical.byContradiction; intro hr
  have p : 2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  have q := Nat.mul_le_mul_left (2 ^ r) (show 8 ≤ x.2.1 + 7 by omega)
  have l : r < 2 ^ r := Nat.lt_two_pow_self
  unfold size at h₂ hm; omega

theorem turn_size {x y : Pt} (hx : Odd x) (d : ¬ Dbl x) (h : turn x = some y) : size y ≤ 2 * size x + 4 := by
  obtain ⟨s, n, k⟩ := x
  obtain ⟨o₁, o₂⟩ := hx
  simp only at o₁ o₂
  unfold size
  cases s
  case' false => rw [turnA] at h
  case' true =>
    replace d : ¬ n + 5 < 2 * k := fun h => d ⟨rfl, h⟩
    rw [turnD] at h
  all_goals
    repeat' split at h
    all_goals first | contradiction | (cases h; simp only; omega) | (exfalso; omega)

theorem lt_dbl {x y x' y' : Pt} (ox : Odd x) (oy : Odd y) (l : Lt x y) (d : Dbl x) (d' : Dbl y) (e : turn x = some x')
    (e' : turn y = some y') : Lt x' y' := by
  obtain ⟨n, k, rfl, t, h₁, h₂⟩ := dbl_turn d ox
  obtain ⟨n', k', rfl, t', h₁', h₂'⟩ := dbl_turn d' oy
  rw [t] at e; rw [t'] at e'; cases e; cases e'
  obtain ⟨_, l₁, l₂⟩ := l
  simp only at l₁ l₂
  exact ⟨rfl, by simp only; omega, by simp only; omega⟩

theorem walk : Walk turn Dbl Odd Ord size kind 3 3 where
  good h e := turn_odd h e
  irr h := by rcases h with h | h <;> exact Nat.lt_irrefl _ h.2.1
  kind_lt := kind_lt _
  halt ox oy l _ e e' := l.elim (fun l => lt_halt l ox e e') (fun l => lt_halt l oy e' e)
  dbl ox oy l d d' e e' := l.imp (fun l => lt_dbl ox oy l d d' e e') (fun l => lt_dbl oy ox l d' d e' e)
  keep ox oy l d d' k e e' := l.imp (fun l => lt_turn ox oy l d d' k e e') (fun l => lt_turn oy ox l d' d k.symm e' e)
  row ox hm h := run_lt h ox hm
  grow {r m x y z} ox hm h e := by
    obtain ⟨_, s, o, d⟩ := run_size h ox
    have a := turn_size o d e
    have c := run_lt h ox hm
    have l : m < 2 ^ m := Nat.lt_two_pow_self
    rw [Nat.pow_add]; omega

/-! ## The starts of an epoch -/

/-- **Few starts halt.**  Of the `k ≥ 1` with `c + 2k < 2^m`, fewer than `(3 (m + 3R) + 1)^(R + 1)` halt from `(D, c, k)` within `R + 1` rounds. -/
theorem few {c : Nat} (hc : c % 2 = 1) (R m : Nat) : ∃ L : List Nat, L.length < (3 * (m + 3 * R) + 1) ^ (R + 1) ∧
    ∀ k, 1 ≤ k → c + 2 * k < 2 ^ m → Stops turn Dbl R (true, c, k) → k ∈ L := by
  have H : Chain Odd Ord size (fun x => ∃ k, 1 ≤ k ∧ c + 2 * k < 2 ^ m ∧ x = (true, c, k)) m := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨k, h, _, rfl⟩; exact ⟨hc, h⟩
    · rintro x ⟨k, _, h, rfl⟩; exact h
    · rintro x x' ⟨k, _, _, rfl⟩ ⟨k', _, _, rfl⟩
      rcases Nat.lt_trichotomy k k' with l | l | l
      · exact .inr (.inl ⟨rfl, l, Nat.le_refl _⟩)
      · exact .inl (by rw [l])
      · exact .inr (.inr ⟨rfl, l, Nat.le_refl _⟩)
  obtain ⟨l, hl, L, a, b⟩ := count walk R m _ H
  exact ⟨L.map fun x => x.2.2, by simp; omega, fun k h h₁ h₂ => List.mem_map.2 ⟨_, b _ ⟨⟨k, h, h₁, rfl⟩, h₂⟩, rfl⟩⟩

#print axioms few

end TM.PairWalk
