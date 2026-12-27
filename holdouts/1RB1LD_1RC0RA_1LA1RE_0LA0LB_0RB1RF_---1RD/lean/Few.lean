import Model
import TM.History

/-!
# Few starting lengths `N` lead to a halt

The tape `X(0,0,N) = 1 D> 0 1^N` starts a round, as in the real run.  One `turn` here is a whole stay in the shape `X`, with the `Y` and `Z`
after it, up to the next `X(a,b,c)` with `b ≤ 1`.  There are 17 kinds of turns (`kind`): what is left of the left block when the right block
runs out, or what is left of the right block when the others do.  When `a` is 1 more than a multiple of 3, `b = 0` and `c ≥ a + 7`, the turn is a doubling:
`(a, 0, c)` goes to `(2a + 8, 0, c - a - 6)`.

Take two states with the same `b`, where one has the larger `c` and at most as large an `a` (`Ord`).  If both make the same kind of turn, this
order is kept, one way or the other (`ord_turn`), and they cannot both halt (`turn_none`).  So this is a walk of `TM/History.lean` (`walk`):
two starts with the same history cannot both halt.

`few`: of the lengths `N` with `N + 1 < 2^m`, fewer than `(17 (m + 3R) + 1)^(R + 1)` halt within `R + 1` rounds, where a round is a row of
doublings and the turn after it.  `runs`: from all others the machine makes at least `R` steps.
-/

namespace H28830.Few

open TM TM.History

/-- `(a, b, c)` stands for the tape `X(a, b, c)`. -/
abbrev St := Nat × Nat × Nat

def enc (x : St) : Config := Xc x.1 x.2.1 x.2.2

def Good (x : St) : Prop := 1 ≤ x.1 ∧ x.2.1 ≤ 1 ∧ 1 ≤ x.2.2

/-! ## Turns -/

/-- What follows `Z(a, e)`. -/
def zed (a e : Nat) : Option St :=
  if e = 2 then none
  else if e = 1 then some (a, 1, 1)
  else if e = 3 then some (a, 0, 5)
  else if e = 4 then some (a + 2, 0, 3)
  else if e = 5 then some (a + 2, 0, 5)
  else some (a + 4, 0, e - 5)

/-- What follows `X(d, b, 1)`; a new round `X(0, 0, N)` goes on to `X(7, 0, N - 6)`. -/
def xed (d b : Nat) : St :=
  if 6 ≤ d then (d - 5, 0, 2 * b + 9)
  else if d = 4 then (4, 0, 2 * b + 7)
  else if d = 3 then (4, 0, 2 * b + 5)
  else if d = 1 then (1, 0, 2 * b + 5)
  else (7, 0, 2 * b + 3)

/-- What follows `Y(3, b, d)`. -/
def yed (b d : Nat) : Option St := if d ≤ b + 1 then some (3 * d, 1, 2 * b + 5 - 2 * d) else zed (6 + 3 * b) (d - b - 1)

/-- One turn; `none` is the halt. -/
def turn : St → Option St
  | (a, b, c) =>
    if c ≤ (a - 1) / 3 + 1 then some (xed (a - 3 * (c - 1)) (b + 2 * (c - 1)))
    else if a % 3 = 2 then some (7, 0, 2 * (b + 2 * (c - 1)) + 3)
    else if a % 3 = 1 then yed (b + 2 * ((a - 1) / 3)) (c - (a - 1) / 3 - 1)
    else if c = (a - 1) / 3 + 2 then some (1, 0, 2 * (b + 2 * ((a - 1) / 3)) + 7)
    else yed (b + 2 * ((a - 1) / 3) + 1) (c - (a - 1) / 3 - 2)

theorem turn_eq (a b c : Nat) : turn (a, b, c) =
    if c ≤ (a - 1) / 3 + 1 then some (xed (a - 3 * (c - 1)) (b + 2 * (c - 1)))
    else if a % 3 = 2 then some (7, 0, 2 * (b + 2 * (c - 1)) + 3)
    else if a % 3 = 1 then yed (b + 2 * ((a - 1) / 3)) (c - (a - 1) / 3 - 1)
    else if c = (a - 1) / 3 + 2 then some (1, 0, 2 * (b + 2 * ((a - 1) / 3)) + 7)
    else yed (b + 2 * ((a - 1) / 3) + 1) (c - (a - 1) / 3 - 2) := rfl

/-- The kinds of what follows `Y(3, b, d)`. -/
def ykind (b d : Nat) : Nat := if d ≤ b + 1 then 0 else if d = b + 2 then 1 else min (d - b - 1) 6 - 1

/-- The kind of a turn. -/
def kind : St → Nat
  | (a, b, c) =>
    if c ≤ (a - 1) / 3 + 1 then min ((a - 3 * (c - 1) - 1) / 3) 2
    else if a % 3 = 2 then 3
    else if a % 3 = 1 then 4 + ykind (b + 2 * ((a - 1) / 3)) (c - (a - 1) / 3 - 1)
    else if c = (a - 1) / 3 + 2 then 10
    else 11 + ykind (b + 2 * ((a - 1) / 3) + 1) (c - (a - 1) / 3 - 2)

theorem kind_eq (a b c : Nat) : kind (a, b, c) =
    if c ≤ (a - 1) / 3 + 1 then min ((a - 3 * (c - 1) - 1) / 3) 2
    else if a % 3 = 2 then 3
    else if a % 3 = 1 then 4 + ykind (b + 2 * ((a - 1) / 3)) (c - (a - 1) / 3 - 1)
    else if c = (a - 1) / 3 + 2 then 10
    else 11 + ykind (b + 2 * ((a - 1) / 3) + 1) (c - (a - 1) / 3 - 2) := rfl

theorem ykind_lt (b d : Nat) : ykind b d < 6 := by unfold ykind; repeat' split
                                                   all_goals omega

theorem kind_lt (x : St) : kind x < 17 := by
  obtain ⟨a, b, c⟩ := x
  have h₁ := ykind_lt (b + 2 * ((a - 1) / 3)) (c - (a - 1) / 3 - 1)
  have h₂ := ykind_lt (b + 2 * ((a - 1) / 3) + 1) (c - (a - 1) / 3 - 2)
  rw [kind_eq]; repeat' split
  all_goals omega

/-- A doubling. -/
def Dbl (x : St) : Prop := x.1 % 3 = 1 ∧ x.2.1 = 0 ∧ x.1 + 7 ≤ x.2.2

instance (x : St) : Decidable (Dbl x) := inferInstanceAs (Decidable (_ ∧ _))

/-! ## The machine makes the turns -/

/-- In some number of steps, maybe none. -/
def Go (c c' : Config) : Prop := ∃ n, steps n c = some c'
/-- In at least one step. -/
def Go1 (c c' : Config) : Prop := ∃ n, 0 < n ∧ steps n c = some c'

theorem go_refl (c : Config) : Go c c := ⟨0, rfl⟩
theorem Go.trans {a b c : Config} (h : Go a b) (h' : Go b c) : Go a c := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'; exact ⟨n + m, steps_seq _ h h'⟩
theorem Go.one {a b c : Config} (h : Go a b) (h' : Go1 b c) : Go1 a c := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, p, h'⟩ := h'; exact ⟨n + m, by omega, steps_seq _ h h'⟩
theorem Go1.go {a b : Config} (h : Go1 a b) : Go a b := by obtain ⟨n, _, h⟩ := h; exact ⟨n, h⟩
theorem go1 {n : Nat} {a b : Config} (h : steps n a = some b) (p : 0 < n) : Go1 a b := ⟨n, p, h⟩

theorem x_many (a c : Nat) : ∀ t b, Go (cfg (.X (a + 1 + 3 * t) b (c + t))) (cfg (.X (a + 1) (b + 2 * t) c))
  | 0, b => go_refl _
  | t + 1, b => by
    have h := (go1 (r_x_bulk (a + 3 * t) b (c + t)) (by omega)).go.trans (by
      have := x_many a c t (b + 2); rwa [show a + 1 + 3 * t = a + 3 * t + 1 by omega] at this)
    rw [show a + 1 + 3 * (t + 1) = a + 3 * t + 4 by omega, show b + 2 * (t + 1) = b + 2 + 2 * t by omega]; exact h

theorem x_two_many : ∀ c b, Go (cfg (.X 2 b c)) (cfg (.X 2 (b + 2 * c) 0))
  | 0, b => go_refl _
  | c + 1, b => by
    have h := (go1 (r_x_two b c) (by omega)).go.trans (x_two_many c (b + 2))
    rwa [show b + 2 + 2 * c = b + 2 * (c + 1) by omega] at h

theorem y_many (b c : Nat) : ∀ t a, Go (cfg (.Y a (b + t) (c + t))) (cfg (.Y (a + 3 * t) b c))
  | 0, a => go_refl _
  | t + 1, a => by
    have h := (go1 (r_y_bulk a (b + t) (c + t)) (by omega)).go.trans (y_many b c t (a + 3))
    rwa [show a + 3 + 3 * t = a + 3 * (t + 1) by omega] at h

theorem round (n : Nat) : Go1 (Xc 0 0 (n + 7)) (enc (7, 0, n + 1)) :=
  (go1 (r_x_zero0 (n + 5)) (by omega)).go.one (go1 (r_z_big 0 n) (by omega))

theorem xed_go {d b : Nat} (hd : 1 ≤ d) : Go1 (cfg (.X d b 0)) (enc (xed d b)) := by
  unfold xed
  split
  · obtain ⟨a, rfl⟩ : ∃ a, d = a + 5 := ⟨d - 5, by omega⟩
    exact go1 (r_xe_big a b) (by omega)
  split
  · next h => subst h; exact go1 (r_xe_4 b) (by omega)
  split
  · next h => subst h; exact go1 (r_xe_3 b) (by omega)
  split
  · next h => subst h; exact go1 (r_xe_1 b) (by omega)
  · have e := round (2 * b + 2)
    rcases (by omega : d = 5 ∨ d = 2) with rfl | rfl
    · exact (go1 (r_xe_big 0 b) (by omega)).go.one e
    · exact (go1 (r_xe_2 b) (by omega)).go.one e

theorem zed_go {a e : Nat} (ha : 3 ≤ a) (he : 1 ≤ e) {y : St} (h : zed a e = some y) : Go1 (cfg (.Z (a - 3) (e - 1))) (enc y) := by
  obtain ⟨a, rfl⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ b, e = b + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold zed at h
  split at h
  · cases h
  split at h
  · next h' => cases h; obtain rfl : e = 0 := by omega
               exact go1 (r_z_1 a) (by omega)
  split at h
  · next h' => cases h; obtain rfl : e = 2 := by omega
               exact go1 (r_z_3 a) (by omega)
  split at h
  · next h' => cases h; obtain rfl : e = 3 := by omega
               exact go1 (r_z_4 a) (by omega)
  split at h
  · next h' => cases h; obtain rfl : e = 4 := by omega
               exact go1 (r_z_5 a) (by omega)
  · cases h; obtain ⟨e, rfl⟩ : ∃ b, e = b + 5 := ⟨e - 5, by omega⟩
    rw [show e + 5 + 1 - 5 = e + 1 by omega]
    exact go1 (r_z_big a e) (by omega)

theorem yed_go {b d : Nat} (hd : 1 ≤ d) {y : St} (h : yed b d = some y) : Go1 (cfg (.Y 0 b (d - 1))) (enc y) := by
  unfold yed at h
  split at h
  · cases h
    obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, b = r + t := ⟨b - t, by omega⟩
    have a := y_many r 0 t 0
    rw [Nat.zero_add] at a
    have b := go1 (r_ye (0 + 3 * t) r) (by omega)
    rw [show 2 * (r + t) + 5 - 2 * (t + 1) = 2 * r + 2 + 1 by omega, show 3 * (t + 1) = 0 + 3 * t + 3 by omega]
    exact a.one b
  · obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 + b := ⟨d - b - 2, by omega⟩
    have a := y_many 0 (r + 1) b 0
    have c := go1 (r_y_zero (0 + 3 * b) r) (by omega)
    have z := zed_go (by omega) (by omega) h
    rw [show 6 + 3 * b - 3 = 0 + 3 * b + 3 by omega, show r + 2 + b - b - 1 - 1 = r by omega] at z
    rw [Nat.zero_add] at a
    rw [show r + 2 + b - 1 = r + 1 + b by omega]
    exact a.one (c.go.one z)

theorem turn_go {x y : St} (hx : Good x) (h : turn x = some y) : Go1 (enc x) (enc y) := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨h₁, _, h₃⟩ := hx
  simp only at h₁ h₃
  obtain ⟨c, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  show Go1 (cfg (.X a b c)) _
  rw [turn_eq] at h
  split at h
  · cases h
    have g := x_many (a - 3 * c - 1) 0 c b
    rw [show a - 3 * c - 1 + 1 + 3 * c = a by omega, Nat.zero_add] at g
    rw [show a - 3 * (c + 1 - 1) = a - 3 * c - 1 + 1 by omega, Nat.add_sub_cancel]
    exact g.one (xed_go (by omega))
  next h₄ =>
  obtain ⟨t, r, e₁, e₂, e₃⟩ : ∃ t r, (a - 1) / 3 = t ∧ a = r + 1 + 3 * t ∧ r < 3 := ⟨(a - 1) / 3, a - 1 - 3 * ((a - 1) / 3), rfl, by omega, by omega⟩
  obtain ⟨k, e₄⟩ : ∃ k, c = k + 1 + t := ⟨c - t - 1, by omega⟩
  have g := x_many r (k + 1) t b
  rw [← e₂, ← e₄] at g
  rw [e₁] at h
  split at h
  · cases h
    obtain rfl : r = 1 := by omega
    refine g.one ((x_two_many (k + 1) (b + 2 * t)).one ?_)
    have x := xed_go (d := 2) (b := b + 2 * t + 2 * (k + 1)) (by omega)
    rw [show xed 2 (b + 2 * t + 2 * (k + 1)) = (7, 0, 2 * (b + 2 * (c + 1 - 1)) + 3) from by
      show (7, 0, _) = _; congr 2; omega] at x
    exact x
  split at h
  · obtain rfl : r = 0 := by omega
    rw [show c + 1 - t - 1 = k + 1 by omega] at h
    exact g.one ((go1 (r_x_one (b + 2 * t) k) (by omega)).go.one (yed_go (by omega) h))
  obtain rfl : r = 2 := by omega
  have g' := g.one (go1 (r_x_three (b + 2 * t) k) (by omega))
  split at h
  · cases h
    obtain rfl : k = 0 := by omega
    exact g'.go.one (go1 (r_xe_1 _) (by omega))
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show c + 1 - t - 2 = k + 1 by omega] at h
    exact g'.go.one ((go1 (r_x_one (b + 2 * t + 1) k) (by omega)).go.one (yed_go (by omega) h))

theorem zed_good {a e : Nat} {y : St} (ha : 1 ≤ a) (he : 1 ≤ e) (h : zed a e = some y) : Good y := by
  unfold zed at h
  repeat' split at h
  all_goals first | contradiction | (cases h; refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega)

theorem yed_good {b d : Nat} {y : St} (hd : 1 ≤ d) (h : yed b d = some y) : Good y := by
  unfold yed at h
  split at h
  · cases h; refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega
  · exact zed_good (by omega) (by omega) h

theorem xed_good (d b : Nat) : Good (xed d b) := by
  unfold xed
  repeat' split
  all_goals (refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega)

theorem turn_good {x y : St} (hx : Good x) (h : turn x = some y) : Good y := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨h₁, _, h₃⟩ := hx
  simp only at h₁ h₃
  rw [turn_eq] at h
  split at h
  · cases h; exact xed_good _ _
  split at h
  · cases h; refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega
  split at h
  · exact yed_good (by omega) h
  split at h
  · cases h; refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega
  · exact yed_good (by omega) h

/-! ## The order that turns keep -/

/-- The same `b`, a larger `c` on one side, and no larger an `a` there. -/
def Ord (x y : St) : Prop := x.2.1 = y.2.1 ∧ ((x.2.2 < y.2.2 ∧ y.1 ≤ x.1) ∨ (y.2.2 < x.2.2 ∧ x.1 ≤ y.1))

/-- The order in front of `Y(3, b, d)`: with `D` for the difference, `D d - D b` and `D b` have opposite signs. -/
theorem yed_ord {b d b' d' : Nat} (h : (d < d' ∧ b' ≤ b) ∨ (d' < d ∧ b ≤ b')) (k : ykind b d = ykind b' d') :
    (yed b d = none → yed b' d' = none → False) ∧ ∀ y y', yed b d = some y → yed b' d' = some y' → Ord y y' := by
  unfold ykind at k
  unfold yed zed
  by_cases c₁ : d ≤ b + 1
  · have c₂ : d' ≤ b' + 1 := by
      apply Classical.byContradiction; intro c₂
      rw [ite_eq_left c₁, ite_eq_right c₂] at k; split at k <;> omega
    rw [ite_eq_left c₁, ite_eq_left c₂]
    refine ⟨fun h => (by cases h), fun y y' e e' => ?_⟩
    cases e; cases e'
    refine ⟨rfl, ?_⟩; simp only; omega
  · have c₂ : ¬ d' ≤ b' + 1 := by
      intro c₂
      rw [ite_eq_right c₁, ite_eq_left c₂] at k; split at k <;> omega
    rw [ite_eq_right c₁, ite_eq_right c₂] at k
    rw [ite_eq_right c₁, ite_eq_right c₂]
    have k' : (6 ≤ d - b - 1 ∧ 6 ≤ d' - b' - 1) ∨ (d = b + 2 ∧ d' = b' + 3) ∨ (d = b + 3 ∧ d' = b' + 2) := by
      split at k <;> split at k <;> omega
    rcases k' with k' | k' | k'
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨fun h => (by cases h), fun y y' e e' => ?_⟩
      cases e; cases e'
      refine ⟨rfl, ?_⟩; simp only; omega
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (show d' - b' - 1 = 2 by omega)]
      exact ⟨fun h => (by cases h), fun y y' e e' => (by cases e')⟩
    · rw [ite_eq_left (show d - b - 1 = 2 by omega)]
      refine ⟨fun h h' => ?_, fun y y' e e' => (by cases e)⟩
      rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h'; cases h'

theorem ord_turn {x y : St} (hx : Good x) (hy : Good y) (h : Ord x y) (k : kind x = kind y) :
    (turn x = none → turn y = none → False) ∧ ∀ x' y', turn x = some x' → turn y = some y' → Ord x' y' := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  obtain ⟨h₁, h₂, h₃⟩ := hx
  obtain ⟨h₄, h₅, h₆⟩ := hy
  obtain ⟨e, h⟩ := h
  simp only at h₁ h₂ h₃ h₄ h₅ h₆ e h
  subst e
  rw [kind_eq, kind_eq] at k
  rw [turn_eq, turn_eq]
  have y₁ := ykind_lt (b + 2 * ((a - 1) / 3)) (c - (a - 1) / 3 - 1)
  have y₂ := ykind_lt (b + 2 * ((a' - 1) / 3)) (c' - (a' - 1) / 3 - 1)
  by_cases c₁ : c ≤ (a - 1) / 3 + 1
  · rw [ite_eq_left c₁] at k ⊢
    have c₂ : c' ≤ (a' - 1) / 3 + 1 := by
      apply Classical.byContradiction; intro c₂
      rw [ite_eq_right c₂] at k; repeat' split at k
      all_goals omega
    rw [ite_eq_left c₂] at k ⊢
    refine ⟨fun h => (by cases h), fun x' y' e e' => ?_⟩
    cases e; cases e'
    unfold xed
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    refine ⟨rfl, ?_⟩; simp only; omega
  rw [ite_eq_right c₁] at k ⊢
  have c₂ : ¬ c' ≤ (a' - 1) / 3 + 1 := by
    intro c₂
    rw [ite_eq_left c₂] at k; repeat' split at k
    all_goals omega
  rw [ite_eq_right c₂] at k ⊢
  by_cases d₁ : a % 3 = 2
  · rw [ite_eq_left d₁] at k ⊢
    have d₂ : a' % 3 = 2 := by
      apply Classical.byContradiction; intro d₂
      rw [ite_eq_right d₂] at k; repeat' split at k
      all_goals omega
    rw [ite_eq_left d₂]
    refine ⟨fun h => (by cases h), fun x' y' e e' => ?_⟩
    cases e; cases e'
    refine ⟨rfl, ?_⟩; simp only; omega
  rw [ite_eq_right d₁] at k ⊢
  have d₂ : ¬ a' % 3 = 2 := by
    intro d₂
    rw [ite_eq_left d₂] at k; repeat' split at k
    all_goals omega
  rw [ite_eq_right d₂] at k ⊢
  by_cases e₁ : a % 3 = 1
  · rw [ite_eq_left e₁] at k ⊢
    have e₂ : a' % 3 = 1 := by
      apply Classical.byContradiction; intro e₂
      rw [ite_eq_right e₂] at k; repeat' split at k
      all_goals omega
    rw [ite_eq_left e₂] at k ⊢
    exact yed_ord (by omega) (by omega)
  rw [ite_eq_right e₁] at k ⊢
  have e₂ : ¬ a' % 3 = 1 := by
    intro e₂
    rw [ite_eq_left e₂] at k; repeat' split at k
    all_goals omega
  rw [ite_eq_right e₂] at k ⊢
  by_cases f₁ : c = (a - 1) / 3 + 2
  · rw [ite_eq_left f₁] at k
    have f₂ : c' = (a' - 1) / 3 + 2 := by
      apply Classical.byContradiction; intro f₂
      rw [ite_eq_right f₂] at k; omega
    omega
  · rw [ite_eq_right f₁] at k ⊢
    have f₂ : ¬ c' = (a' - 1) / 3 + 2 := by
      intro f₂
      rw [ite_eq_left f₂] at k; omega
    rw [ite_eq_right f₂] at k ⊢
    exact yed_ord (by omega) (by omega)

/-! ## Rows of doublings and sizes -/

theorem dbl_turn {x : St} (h : Dbl x) : ∃ a c, x = (a, 0, c) ∧ turn x = some (2 * a + 8, 0, c - a - 6) ∧ a % 3 = 1 ∧ a + 7 ≤ c := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only at h₁ h₂ h₃; subst h₂
  refine ⟨a, c, rfl, ?_, h₁, h₃⟩
  rw [turn_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h₁]
  unfold yed zed
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  congr 2
  · omega
  · congr 1; omega

/-- The size of a state. -/
def size (x : St) : Nat := x.1 + x.2.2

theorem ends (w : Nat) : ∀ x : St, Good x → x.2.2 ≤ w → ∃ r y, Run turn Dbl r x y := by
  induction w with
  | zero => intro x hx h; have := hx.2.2; omega
  | succ w ih =>
    intro x hx h
    by_cases d : Dbl x
    · obtain ⟨a, c, rfl, e, h₁, h₂⟩ := dbl_turn d
      obtain ⟨r, y, h'⟩ := ih _ (turn_good hx e) (by simp only at h ⊢; omega)
      exact ⟨r + 1, y, .go d e h'⟩
    · exact ⟨0, x, .stop d⟩

/-- After `r` doublings `a + 8` is `2^r` times larger, and the size has grown by `2 r`. -/
theorem run_size {r : Nat} {x y : St} (h : Run turn Dbl r x y) (hx : Good x) :
    y.1 + 8 = 2 ^ r * (x.1 + 8) ∧ size y = size x + 2 * r ∧ Good y := by
  induction h with
  | stop d => exact ⟨by simp, by simp, hx⟩
  | @go r x y z d e _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (turn_good hx e)
    obtain ⟨a, c, rfl, e', h₄, h₅⟩ := dbl_turn d
    rw [e'] at e; cases e
    refine ⟨?_, ?_, h₃⟩
    · rw [h₁, Nat.pow_succ, Nat.mul_assoc]; congr 1
    · rw [h₂]; simp only [size]; omega

theorem run_lt {r m : Nat} {x y : St} (h : Run turn Dbl r x y) (hx : Good x) (hm : size x < 2 ^ m) : r < m := by
  obtain ⟨h₁, h₂, h₃⟩ := run_size h hx
  have := h₃.2.2
  have := hx.1
  apply Classical.byContradiction; intro hr
  have p : 2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  have q := Nat.mul_le_mul_left (2 ^ r) (show 9 ≤ x.1 + 8 by omega)
  have l : r < 2 ^ r := Nat.lt_two_pow_self
  unfold size at h₂ hm; omega

theorem zed_size {a e : Nat} {y : St} (h : zed a e = some y) : size y ≤ a + e + 4 ∧ (1 ≤ e → size y ≤ a + e + 2) := by
  unfold zed at h; unfold size
  repeat' split at h
  all_goals first | contradiction | (cases h; simp only; omega)

theorem yed_size {b d : Nat} {y : St} (h : yed b d = some y) : size y ≤ 2 * b + d + 7 := by
  unfold yed at h
  split at h
  · cases h; unfold size; simp only; omega
  · have := (zed_size h).2 (by omega); omega

theorem xed_size (d b : Nat) : size (xed d b) ≤ d + 2 * b + 10 ∧ (1 ≤ d → size (xed d b) ≤ d + 2 * b + 8) ∧ (d = 1 → size (xed d b) = 2 * b + 6) := by
  unfold xed size
  repeat' split
  all_goals (simp only; omega)

theorem turn_size {x y : St} (hx : Good x) (h : turn x = some y) : size y ≤ 4 * size x := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨h₁, h₂, h₃⟩ := hx
  simp only at h₁ h₂ h₃
  rw [turn_eq] at h
  show size y ≤ 4 * (a + c)
  split at h
  · cases h
    obtain ⟨_, s₁, s₂⟩ := xed_size (a - 3 * (c - 1)) (b + 2 * (c - 1))
    by_cases e : a - 3 * (c - 1) = 1
    · have := s₂ e; omega
    · have := s₁ (by omega); omega
  split at h
  · cases h; unfold size; simp only; omega
  split at h
  · have := yed_size h; omega
  split at h
  · cases h; unfold size; simp only; omega
  · have := yed_size h; omega

/-- **Where a turn halts**: at `X(a, b, a + b + 3)`. -/
theorem turn_none {a b c : Nat} (hx : Good (a, b, c)) (h : turn (a, b, c) = none) : c = a + b + 3 := by
  obtain ⟨h₁, _, _⟩ := hx
  simp only at h₁
  have z : ∀ a e, zed a e = none → e = 2 := by
    intro a e h; unfold zed at h
    repeat' split at h
    all_goals first | assumption | cases h
  have y : ∀ b d, yed b d = none → d = b + 3 := by
    intro b d h; unfold yed at h
    split at h
    · cases h
    · have := z _ _ h; omega
  rw [turn_eq] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · have := y _ _ h; omega
  split at h
  · cases h
  · have := y _ _ h; omega

theorem walk : Walk turn Dbl Good Ord size kind 17 3 where
  good := turn_good
  irr h := by rcases h.2 with h | h <;> exact Nat.lt_irrefl _ h.1
  kind_lt := kind_lt _
  halt {x y} hx hy h _ e e' := by
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    have h₁ := turn_none hx e
    have h₂ := turn_none hy e'
    obtain ⟨h₃, h⟩ := h
    simp only at h₃ h; omega
  dbl {x y x' y'} hx hy h d d' e e' := by
    obtain ⟨a, c, rfl, t, h₁, h₂⟩ := dbl_turn d
    obtain ⟨a', c', rfl, t', h₁', h₂'⟩ := dbl_turn d'
    rw [t] at e; rw [t'] at e'; cases e; cases e'
    have h := h.2
    simp only at h
    refine ⟨rfl, ?_⟩; simp only; omega
  keep hx hy h _ _ k e e' := (ord_turn hx hy h k).2 _ _ e e'
  row hx hm h := run_lt h hx hm
  grow {r m x y z} hx hm h e := by
    obtain ⟨_, s, o⟩ := run_size h hx
    have a := turn_size o e
    have c := run_lt h hx hm
    have l : 2 * m ≤ 2 ^ m := by
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have : n < 2 ^ n := Nat.lt_two_pow_self
      rw [Nat.pow_succ]; omega
    rw [Nat.pow_add]; omega

/-! ## Solid blocks -/

/-- The walk from `X(0, 0, N)`, after its first two steps. -/
def start (N : Nat) : St := (7, 0, N - 6)

/-- **Few starting lengths halt.**  Of the lengths `N ≥ 7` with `N + 1 < 2^m`, fewer than `(17 (m + 3R) + 1)^(R + 1)` halt within `R + 1`
rounds. -/
theorem few (R m : Nat) : ∃ L : List Nat, L.length < (17 * (m + 3 * R) + 1) ^ (R + 1) ∧
    ∀ N, 7 ≤ N → N + 1 < 2 ^ m → Stops turn Dbl R (start N) → N ∈ L := by
  have H : Chain Good Ord size (fun x => ∃ N, 7 ≤ N ∧ N + 1 < 2 ^ m ∧ x = start N) m := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨N, _, _, rfl⟩; exact ⟨by simp [start], by simp [start], by simp only [start]; omega⟩
    · rintro x ⟨N, _, h, rfl⟩; simp only [start, size]; omega
    · rintro x x' ⟨N, h, _, rfl⟩ ⟨N', h', _, rfl⟩
      rcases Nat.lt_trichotomy N N' with l | l | l
      · exact .inr ⟨rfl, .inl ⟨by simp only [start]; omega, Nat.le_refl _⟩⟩
      · exact .inl (by rw [l])
      · exact .inr ⟨rfl, .inr ⟨by simp only [start]; omega, Nat.le_refl _⟩⟩
  obtain ⟨l, hl, L, a, b⟩ := count walk R m _ H
  refine ⟨L.map fun x => x.2.2 + 6, by simp; omega, fun N h h₁ h₂ => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨N, h, h₁, rfl⟩, h₂⟩, by simp only [start]; omega⟩

/-- **All others run on.** -/
theorem runs (R N : Nat) (h : 7 ≤ N) (hs : ¬ Stops turn Dbl R (start N)) : ∃ n c, R ≤ n ∧ steps n (Xc 0 0 N) = some c := by
  obtain ⟨n₁, _, s₁⟩ := round (N - 7)
  rw [show N - 7 + 7 = N by omega, show N - 7 + 1 = N - 6 by omega] at s₁
  obtain ⟨n, c, l, s₂⟩ := TM.History.runs (δ := trans) (enc := enc) (Good := Good) (fun h e => ⟨turn_good h e, turn_go h e⟩)
    (fun x h => ends _ x h (Nat.le_refl _)) R (start N) ⟨by simp [start], by simp [start], by simp only [start]; omega⟩ hs
  exact ⟨n₁ + n, c, by omega, steps_seq trans s₁ s₂⟩

#print axioms few
#print axioms runs

end H28830.Few
