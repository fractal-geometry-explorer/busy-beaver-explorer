import TM.History

/-!
# A walk on two numbers that doubles one and halves the other

Five open machines come down to the same kind of walk (`turn`).  A state is a pair `(m, t)`, with a mark `s` that is 0 or 1.

* `t ≥ 2 m + 6`: a **doubling**, `(m, t) → (2 m + a + z s, t - 2 m - b)`.
* `1 ≤ t ≤ 2 m - 2`: an **exchange**.  With `t = 2 n + 1` or `t = 2 n + 2`, `(m, t) → (m - n - u, 4 n + v + w s)`.
* otherwise, that is for `2 m - 1 ≤ t ≤ 2 m + 5` and for `t = 0`, a **close call**.  Every halt is one.  Here the walk stops (`none`).

The numbers `a`, `b`, `z`, `u`, `v`, `w` and the new marks depend on the machine (`Par`).

Take two states with the same mark, the first with the smaller `t` and at least as large an `m` (`Lt`).  A turn of the same kind keeps this,
and `t - 2 m` is always smaller in the first, so both cannot have a close call with the same `t - 2 m`.  With `TM/History.lean`: of the
starts `(m, t)` with fixed `m` and `m + t + a < 2^e`, fewer than `(10 (e + 2 R) + 1)^(R + 1)` come to a close call within `R + 1` rounds
(`few`).  A round is a row of doublings and the turn after it.

Used by `lean/Few.lean` of 1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE, 1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE,
1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE, 1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE and
1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD.
-/

namespace TM.HalvingWalk

open TM.History

/-- The mark `s`, then `m`, then `t`. -/
abbrev Pt := Nat × Nat × Nat

/-- The numbers of a machine: `a`, `b`, `z` for a doubling, and mark, `u`, `v`, `w` for an exchange with odd (1) and even (2) `t`. -/
structure Par where
  a : Nat
  b : Nat
  z : Nat
  r₁ : Nat
  u₁ : Nat
  v₁ : Nat
  w₁ : Nat
  r₂ : Nat
  u₂ : Nat
  v₂ : Nat
  w₂ : Nat

/-- What the proof needs of the numbers. -/
structure Par.Ok (P : Par) : Prop where
  a : 1 ≤ P.a ∧ P.a < P.b ∧ P.b ≤ 6
  r : P.r₁ ≤ 1 ∧ P.r₂ ≤ 1
  u : P.u₁ ≤ 2 ∧ P.u₂ ≤ 2
  v : P.v₁ ≤ 8 ∧ P.v₂ ≤ 8
  w : P.w₁ ≤ 2 ∧ P.w₂ ≤ 2
  z : P.z ≤ 1

variable (P : Par)

/-- One turn of the walk; `none` is a close call. -/
def turn : Pt → Option Pt
  | (s, m, t) =>
    if 2 * m + 6 ≤ t then some (0, 2 * m + P.a + P.z * s, t - 2 * m - P.b)
    else if t = 0 ∨ 2 * m ≤ t + 1 then none
    else if t % 2 = 1 then some (P.r₁, m - (t - 1) / 2 - P.u₁, 4 * ((t - 1) / 2) + P.v₁ + P.w₁ * s)
    else some (P.r₂, m - (t - 2) / 2 - P.u₂, 4 * ((t - 2) / 2) + P.v₂ + P.w₂ * s)

/-- A doubling. -/
def Dbl : Pt → Prop | (_, m, t) => 2 * m + 6 ≤ t

instance (x : Pt) : Decidable (Dbl x) := inferInstanceAs (Decidable (2 * x.2.1 + 6 ≤ x.2.2))

/-- The mark is 0 or 1. -/
def Good (x : Pt) : Prop := x.1 ≤ 1

theorem turn_dbl {s m t : Nat} (h : 2 * m + 6 ≤ t) : turn P (s, m, t) = some (0, 2 * m + P.a + P.z * s, t - 2 * m - P.b) := ite_eq_left h
theorem turn_close {s m t : Nat} (h : ¬ 2 * m + 6 ≤ t) (h' : t = 0 ∨ 2 * m ≤ t + 1) : turn P (s, m, t) = none := by
  simp only [turn]; rw [ite_eq_right h, ite_eq_left h']
theorem turn_odd {s m n : Nat} (h : n + 2 ≤ m) : turn P (s, m, 2 * n + 1) = some (P.r₁, m - n - P.u₁, 4 * n + P.v₁ + P.w₁ * s) := by
  simp only [turn]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (2 * n + 1 - 1) / 2 = n by omega]
theorem turn_even {s m n : Nat} (h : n + 2 ≤ m) : turn P (s, m, 2 * n + 2) = some (P.r₂, m - n - P.u₂, 4 * n + P.v₂ + P.w₂ * s) := by
  simp only [turn]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show (2 * n + 2 - 2) / 2 = n by omega]

/-- The turns, as cases. -/
theorem cases (m t : Nat) : 2 * m + 6 ≤ t ∨ (¬ 2 * m + 6 ≤ t ∧ (t = 0 ∨ 2 * m ≤ t + 1)) ∨ (∃ n, t = 2 * n + 1 ∧ n + 2 ≤ m) ∨
    ∃ n, t = 2 * n + 2 ∧ n + 2 ≤ m := by
  by_cases h : 2 * m + 6 ≤ t
  · exact .inl h
  by_cases h' : t = 0 ∨ 2 * m ≤ t + 1
  · exact .inr (.inl ⟨h, h'⟩)
  rcases Nat.mod_two_eq_zero_or_one t with e | e
  · exact .inr (.inr (.inr ⟨t / 2 - 1, by omega, by omega⟩))
  · exact .inr (.inr (.inl ⟨t / 2, by omega, by omega⟩))

/-! ## The order that turns keep -/

/-- The first state has the smaller `t` and at least as large an `m`. -/
def Lt (x y : Pt) : Prop := x.1 = y.1 ∧ y.2.1 ≤ x.2.1 ∧ x.2.2 < y.2.2

def Ord (x y : Pt) : Prop := Lt x y ∨ Lt y x

/-- The kind of a turn that is not a doubling: the value of `t - 2 m` or `t = 0` for a close call, the parity of `t` for an exchange. -/
def kind : Pt → Nat
  | (_, m, t) => if t = 0 then 0 else if 2 * m ≤ t + 1 then 1 + min (t + 1 - 2 * m) 6 else 8 + t % 2

theorem kind_lt (x : Pt) : kind x < 10 := by
  simp only [kind]; repeat' split
  all_goals omega

variable {P}

theorem lt_dbl {x y x' y' : Pt} (O : P.Ok) (gx : Good x) (l : Lt x y) (d : Dbl x) (d' : Dbl y) (e : turn P x = some x') (e' : turn P y = some y') :
    Lt x' y' := by
  obtain ⟨s, m, t⟩ := x
  obtain ⟨s', m', t'⟩ := y
  obtain ⟨rfl, h₁, h₂⟩ := l
  have := O.a
  have z : P.z * s ≤ 1 := Nat.mul_le_mul O.z gx
  rw [turn_dbl P d] at e; rw [turn_dbl P d'] at e'; cases e; cases e'
  simp only [Dbl] at d d' h₁ h₂
  exact ⟨rfl, by simp only; omega, by simp only; omega⟩

theorem lt_turn {x y x' y' : Pt} (O : P.Ok) (l : Lt x y) (d : ¬ Dbl x) (d' : ¬ Dbl y) (k : kind x = kind y)
    (e : turn P x = some x') (e' : turn P y = some y') : Lt x' y' := by
  obtain ⟨s, m, t⟩ := x
  obtain ⟨s', m', t'⟩ := y
  obtain ⟨rfl, h₁, h₂⟩ := l
  have := O.u
  simp only at h₁ h₂
  rcases cases m t with h | ⟨h, h'⟩ | ⟨n, rfl, h⟩ | ⟨n, rfl, h⟩
  · exact absurd h d
  · rw [turn_close P h h'] at e; cases e
  all_goals
    rcases cases m' t' with g | ⟨g, g'⟩ | ⟨n', rfl, g⟩ | ⟨n', rfl, g⟩
    · exact absurd g d'
    · rw [turn_close P g g'] at e'; cases e'
  · rw [turn_odd P h] at e; rw [turn_odd P g] at e'; cases e; cases e'
    exact ⟨rfl, by simp only; omega, by simp only; omega⟩
  · simp only [kind] at k; simp (disch := omega) only [ite_eq_right] at k; omega
  · simp only [kind] at k; simp (disch := omega) only [ite_eq_right] at k; omega
  · rw [turn_even P h] at e; rw [turn_even P g] at e'; cases e; cases e'
    exact ⟨rfl, by simp only; omega, by simp only; omega⟩

theorem close {x : Pt} (e : turn P x = none) : ¬ 2 * x.2.1 + 6 ≤ x.2.2 ∧ (x.2.2 = 0 ∨ 2 * x.2.1 ≤ x.2.2 + 1) := by
  obtain ⟨s, m, t⟩ := x
  rcases cases m t with h | h | ⟨n, rfl, h⟩ | ⟨n, rfl, h⟩
  · rw [turn_dbl P h] at e; cases e
  · exact h
  · rw [turn_odd P h] at e; cases e
  · rw [turn_even P h] at e; cases e

theorem lt_halt {x y : Pt} (l : Lt x y) (k : kind x = kind y) (e : turn P x = none) (e' : turn P y = none) : False := by
  have h := close e
  have h' := close e'
  obtain ⟨s, m, t⟩ := x
  obtain ⟨s', m', t'⟩ := y
  obtain ⟨rfl, h₁, h₂⟩ := l
  simp only [kind] at k
  simp only at h h' h₁ h₂
  repeat' split at k
  all_goals omega

/-! ## Rows of doublings -/

/-- The size of a state. -/
def size (P : Par) (x : Pt) : Nat := x.2.1 + x.2.2 + P.a

theorem dbl_turn {x y : Pt} (O : P.Ok) (g : Good x) (d : Dbl x) (e : turn P x = some y) :
    2 * (x.2.1 + P.a) ≤ y.2.1 + P.a ∧ size P y ≤ size P x ∧ y.2.2 < x.2.2 ∧ Good y := by
  obtain ⟨s, m, t⟩ := x
  have := O.a
  have z : P.z * s ≤ 1 := Nat.mul_le_mul O.z g
  rw [turn_dbl P d] at e; cases e
  simp only [Dbl, Good] at d g
  simp only [size, Good]; omega

theorem run_size {r : Nat} {x y : Pt} (O : P.Ok) (h : Run (turn P) Dbl r x y) (g : Good x) :
    2 ^ r * (x.2.1 + P.a) ≤ size P x ∧ size P y ≤ size P x ∧ ¬ Dbl y ∧ Good y := by
  induction h with
  | stop d => exact ⟨by simp only [size, Nat.pow_zero]; omega, Nat.le_refl _, d, g⟩
  | @go r x y z d e _ ih =>
    obtain ⟨h₁, h₂, _, h₄⟩ := dbl_turn O g d e
    obtain ⟨i₁, i₂, i₃⟩ := ih h₄
    refine ⟨?_, by omega, i₃⟩
    have := Nat.mul_le_mul_left (2 ^ r) h₁
    rw [Nat.pow_succ, Nat.mul_assoc]; omega

theorem run_lt {r m : Nat} {x y : Pt} (O : P.Ok) (h : Run (turn P) Dbl r x y) (g : Good x) (hm : size P x < 2 ^ m) : r < m := by
  have h₁ := (run_size O h g).1
  have := O.a
  have q := Nat.mul_le_mul_left (2 ^ r) (show 1 ≤ x.2.1 + P.a by omega)
  exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 (by omega)

theorem turn_size {x y : Pt} (O : P.Ok) (g : Good x) (d : ¬ Dbl x) (e : turn P x = some y) : size P y ≤ 4 * size P x ∧ Good y := by
  obtain ⟨s, m, t⟩ := x
  have := O.a; have := O.r; have := O.v; have := O.w
  simp only [Good] at g
  have w : ∀ w, w ≤ 2 → w * s ≤ 2 := fun w h => Nat.le_trans (Nat.mul_le_mul h g) (by omega)
  have w₁ := w P.w₁ (by omega)
  have w₂ := w P.w₂ (by omega)
  rcases cases m t with h | ⟨h, h'⟩ | ⟨n, rfl, h⟩ | ⟨n, rfl, h⟩
  · exact absurd h d
  · rw [turn_close P h h'] at e; cases e
  · rw [turn_odd P h] at e; cases e; simp only [size, Good]; omega
  · rw [turn_even P h] at e; cases e; simp only [size, Good]; omega

theorem run_ex (O : P.Ok) (w : Nat) : ∀ x : Pt, Good x → x.2.2 ≤ w → ∃ r y, Run (turn P) Dbl r x y := by
  induction w with
  | zero => rintro ⟨s, m, t⟩ _ h; exact ⟨0, _, .stop (by simp only [Dbl]; simp only at h; omega)⟩
  | succ w ih =>
    intro x g h
    by_cases d : Dbl x
    · obtain ⟨_, _, h₁, h₂⟩ := dbl_turn O g d (turn_dbl P d)
      obtain ⟨r, y, h'⟩ := ih _ h₂ (by omega)
      exact ⟨r + 1, y, .go d (turn_dbl P d) h'⟩
    · exact ⟨0, x, .stop d⟩

theorem turn_good {x y : Pt} (O : P.Ok) (g : Good x) (e : turn P x = some y) : Good y := by
  by_cases d : Dbl x
  · exact (dbl_turn O g d e).2.2.2
  · exact (turn_size O g d e).2

theorem walk (O : P.Ok) : Walk (turn P) Dbl Good Ord (size P) kind 10 2 where
  good g e := turn_good O g e
  irr h := by rcases h with h | h <;> exact Nat.lt_irrefl _ h.2.2
  kind_lt := kind_lt _
  halt _ _ l k e e' := l.elim (fun l => lt_halt l k e e') (fun l => lt_halt l k.symm e' e)
  dbl gx gy l d d' e e' := l.imp (fun l => lt_dbl O gx l d d' e e') (fun l => lt_dbl O gy l d' d e' e)
  keep _ _ l d d' k e e' := l.imp (fun l => lt_turn O l d d' k e e') (fun l => lt_turn O l d' d k.symm e' e)
  row g hm h := run_lt O h g hm
  grow {r m x y z} g hm h e := by
    obtain ⟨_, s, d, g'⟩ := run_size O h g
    have a := (turn_size O g' d e).1
    rw [Nat.pow_add]; omega

/-! ## Few starts -/

/-- **Few starts have a close call.**  Of the `t` with `c + t + a < 2^m`, fewer than `(10 (m + 2 R) + 1)^(R + 1)` lead from `(c, t)` to a close
call within `R + 1` rounds. -/
theorem few (O : P.Ok) (c R m : Nat) : ∃ L : List Nat, L.length < (10 * (m + 2 * R) + 1) ^ (R + 1) ∧
    ∀ t, c + t + P.a < 2 ^ m → Stops (turn P) Dbl R (0, c, t) → t ∈ L := by
  have H : Chain Good Ord (size P) (fun x => ∃ t, c + t + P.a < 2 ^ m ∧ x = (0, c, t)) m := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨t, _, rfl⟩; exact Nat.zero_le _
    · rintro x ⟨t, h, rfl⟩; exact h
    · rintro x x' ⟨t, _, rfl⟩ ⟨t', _, rfl⟩
      rcases Nat.lt_trichotomy t t' with l | l | l
      · exact .inr (.inl ⟨rfl, Nat.le_refl _, l⟩)
      · exact .inl (by rw [l])
      · exact .inr (.inr ⟨rfl, Nat.le_refl _, l⟩)
  obtain ⟨l, hl, L, a, b⟩ := count (walk O) R m _ H
  exact ⟨L.map fun x => x.2.2, by simp only [List.length_map]; omega, fun t h h' => List.mem_map.2 ⟨_, b _ ⟨⟨t, h, rfl⟩, h'⟩, rfl⟩⟩

/-- **All others run on.**  `enc` writes a state on the tape and `link` says that the machine follows the walk. -/
theorem runs {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {enc : Pt → Cfg Q} (O : P.Ok)
    (link : ∀ {x y}, turn P x = some y → ∃ n, 0 < n ∧ steps δ n (enc x) = some (enc y)) (R c t : Nat)
    (h : ¬ Stops (turn P) Dbl R (0, c, t)) : ∃ n d, R ≤ n ∧ steps δ n (enc (0, c, t)) = some d :=
  History.runs (Good := Good) (fun g e => ⟨turn_good O g e, link e⟩) (fun x g => run_ex O _ x g (Nat.le_refl _)) R _ (Nat.zero_le _) h

#print axioms few
#print axioms runs

end TM.HalvingWalk
