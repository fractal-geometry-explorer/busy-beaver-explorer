import Map
import TM.History

/-!
# Few solid blocks `1^N` lead to a halt

One turn at a time (`turn`), an epoch is a walk of the pair `(n, k)`: a doubling `(2n + 7, k - (n+5)/2)`, a failed doubling
`(n + 6 - 2k, 2k)`, or the end of the epoch, after which the next one starts from `(1, k')` or `(3, k')`, where `k'` is `2k` or `2k + 2`.

Take two states with the same letter, where the first has the smaller `k` and at least as large an `n` (`Lt`).  If both make the same kind of
turn, this order is kept (`lt_turn`), and they cannot both halt, since a halt needs `k = 1`.  So two starts with the same history cannot
both halt, and there are at most as many halting starts as histories.  A row of doublings from `D` counts as one entry of the history; below
the size `2^m` it is shorter than `m` (`run_lt`).

So this is a walk of `TM/History.lean` (`walk`), which counts the histories.

`few`: of the odd `N` with `N + 4 < 2^m`, fewer than `(3 (m + 3R) + 1)^(R + 1)` halt within `R` rounds from `A(N, 0)`, and the same from
`D(N, 0)`.  A round is a row of doublings and the turn after it.  `runs`: from all others the machine makes at least `R` steps.
-/

namespace H132148.Few

open TM TM.History

abbrev St := Sd × Nat × Nat

/-! ## Turns -/

/-- A doubling from `D`. -/
def Dbl (x : St) : Prop := x.1 = .D ∧ x.2.1 + 5 < 2 * x.2.2

instance (x : St) : Decidable (Dbl x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The states of the walk. -/
def Odd (x : St) : Prop := x.2.1 % 2 = 1 ∧ 1 ≤ x.2.2

/-- One turn of the walk, for odd `n` and `k ≥ 1`; `none` is the halt. -/
def turn : St → Option St
  | (s, n, k) =>
    if k = 1 then none
    else if 2 * k < n + 5 then some (oth s, n + 6 - 2 * k, 2 * k)
    else match s with
      | .D => if 2 * k = n + 5 then some (.D, 1, 2 * k + 2) else some (.D, 2 * n + 7, k - (n + 5) / 2)
      | .A => if (k - (n + 5) / 2) % 2 = 0 then some (.D, 1, 2 * k) else some (.D, 3, 2 * k)

theorem turnD (n k : Nat) : turn (.D, n, k) = if k = 1 then none else if 2 * k < n + 5 then some (.A, n + 6 - 2 * k, 2 * k)
    else if 2 * k = n + 5 then some (.D, 1, 2 * k + 2) else some (.D, 2 * n + 7, k - (n + 5) / 2) := rfl

theorem turnA (n k : Nat) : turn (.A, n, k) = if k = 1 then none else if 2 * k < n + 5 then some (.D, n + 6 - 2 * k, 2 * k)
    else if (k - (n + 5) / 2) % 2 = 0 then some (.D, 1, 2 * k) else some (.D, 3, 2 * k) := rfl

theorem reach_map {x y : St} (h : emap x = some y) : Reach (enc x) (enc y) := (map_step x).1 y h

/-- The drain from an even `n`, and the conversion after it. -/
theorem drain : ∀ (k : Nat) (s : Sd) (n : Nat), n % 2 = 0 →
    Reach (enc (s, n, k + 1)) (enc (if (k + 1) % 2 = 0 then s else oth s, n + 4 * k + 7, 0))
  | 0, s, n, h => reach_map (by simp [emap, h])
  | k + 1, s, n, h => by
    have h₁ : Reach (enc (s, n, k + 2)) (enc (oth s, n + 4, k + 1)) := reach_map (by simp [emap, h])
    have h₂ := reach_trans h₁ (drain k (oth s) (n + 4) (by omega))
    rw [show n + 4 + 4 * k + 7 = n + 4 * (k + 1) + 7 by omega] at h₂
    rcases Nat.mod_two_eq_zero_or_one (k + 1) with e | e
    · rw [ite_eq_left e] at h₂; rw [ite_eq_right (by omega)]; exact h₂
    · rw [ite_eq_right (by omega)] at h₂; rw [ite_eq_left (by omega)]
      cases s <;> exact h₂

/-- The conversion of a solid block of odd length. -/
theorem convert (s : Sd) (n : Nat) (h : n % 2 = 1) : Reach (enc (s, n, 0)) (enc (.D, cc s, (n + 1) / 2)) :=
  reach_map (by simp [emap, h])

/-- **A turn is what the machine does.** -/
theorem turn_reach {x y : St} (hx : Odd x) (h : turn x = some y) : Reach (enc x) (enc y) ∧ Odd y := by
  obtain ⟨s, n, k⟩ := x
  obtain ⟨h₁, h₂⟩ := hx
  simp only at h₁ h₂
  have fail : k ≠ 1 → 2 * k < n + 5 → emap (s, n, k) = some (oth s, n + 6 - 2 * k, 2 * k) := fun _ _ => by
    simp (disch := omega) only [emap, ite_f]
  cases s with
  | D =>
    rw [turnD] at h
    split at h
    · cases h
    split at h
    next h₃ h₄ =>
      cases h
      exact ⟨reach_map (fail h₃ h₄), by simp only; omega, by simp only; omega⟩
    split at h
    next h₅ =>
      cases h
      refine ⟨?_, rfl, by simp only; omega⟩
      have a : Reach (enc (.D, n, k)) (enc (.D, 2 * n + 10, 0)) := reach_map (by
        simp (disch := omega) only [emap, ite_f, ite_t, dc])
      have b : Reach (enc (.D, 2 * n + 10, 0)) (enc (.A, 2 * n + 13, 0)) := reach_map (by
        simp (disch := omega) only [emap, ite_f, ite_t, oth, ite_true])
      have c := convert .A (2 * n + 13) (by omega)
      rw [show (2 * n + 13 + 1) / 2 = 2 * k + 2 by omega] at c
      exact reach_trans a (reach_trans b c)
    next h₅ =>
      cases h
      refine ⟨reach_map ?_, by simp only; omega, by simp only; omega⟩
      simp (disch := omega) only [emap, ite_f, ite_t, dc]
  | A =>
    rw [turnA] at h
    split at h
    · cases h
    split at h
    next h₃ h₄ =>
      cases h
      exact ⟨reach_map (fail h₃ h₄), by simp only; omega, by simp only; omega⟩
    have key : Reach (enc (.A, n, k)) (enc (if (k - (n + 5) / 2) % 2 = 0 then .A else .D, 4 * k - 1, 0)) := by
      by_cases h₅ : 2 * k = n + 5
      · rw [ite_eq_left (by omega)]
        refine reach_map ?_
        simp (disch := omega) only [emap, ite_f, ite_t, dc]
        rw [show 2 * n + 6 + 3 = 4 * k - 1 by omega]
      · obtain ⟨j, e⟩ : ∃ j, k - (n + 5) / 2 = j + 1 := ⟨k - (n + 5) / 2 - 1, by omega⟩
        have a : Reach (enc (.A, n, k)) (enc (.A, 2 * n + 6, j + 1)) := reach_map (by
          simp (disch := omega) only [emap, ite_f, ite_t, dc]; rw [e])
        have b := drain j .A (2 * n + 6) (by omega)
        rw [show 2 * n + 6 + 4 * j + 7 = 4 * k - 1 by omega] at b
        rw [e]; exact reach_trans a b
    split at h
    next h₅ =>
      cases h
      rw [ite_eq_left h₅] at key
      have c := convert .A (4 * k - 1) (by omega)
      rw [show (4 * k - 1 + 1) / 2 = 2 * k by omega] at c
      exact ⟨reach_trans key c, rfl, by simp only; omega⟩
    next h₅ =>
      cases h
      rw [ite_eq_right h₅] at key
      have c := convert .D (4 * k - 1) (by omega)
      rw [show (4 * k - 1 + 1) / 2 = 2 * k by omega] at c
      exact ⟨reach_trans key c, by simp, by simp only; omega⟩

/-! ## The order that turns keep -/

/-- The first state has the smaller `k` and at least as large an `n`. -/
def Lt (x y : St) : Prop := x.1 = y.1 ∧ x.2.2 < y.2.2 ∧ y.2.1 ≤ x.2.1

/-- In order, one way or the other. -/
def Ord (x y : St) : Prop := Lt x y ∨ Lt y x

/-- The kind of a turn that is not a doubling from `D`: 0 for a failed doubling, 1 and 2 for the end of an epoch. -/
def kind : St → Nat
  | (_, n, k) => if 2 * k < n + 5 then 0 else 1 + (k - (n + 5) / 2) % 2

theorem kind_lt (x : St) : kind x < 3 := by unfold kind; repeat' split
                                            all_goals omega

theorem lt_turn {x y x' y' : St} (hx : Odd x) (hy : Odd y) (h : Lt x y) (dx : ¬ Dbl x) (dy : ¬ Dbl y) (hk : kind x = kind y)
    (ex : turn x = some x') (ey : turn y = some y') : Lt x' y' := by
  obtain ⟨s, n, k⟩ := x
  obtain ⟨s', n', k'⟩ := y
  obtain ⟨rfl, h₁, h₂⟩ := h
  obtain ⟨o₁, o₂⟩ := hx
  obtain ⟨o₃, o₄⟩ := hy
  have hk' : (if 2 * k < n + 5 then 0 else 1 + (k - (n + 5) / 2) % 2) = (if 2 * k' < n' + 5 then 0 else 1 + (k' - (n' + 5) / 2) % 2) := hk
  simp only at h₁ h₂ o₁ o₂ o₃ o₄
  cases s
  case' A => rw [turnA] at ex ey
  case' D =>
    replace dx : ¬ n + 5 < 2 * k := fun h => dx ⟨rfl, h⟩
    replace dy : ¬ n' + 5 < 2 * k' := fun h => dy ⟨rfl, h⟩
    rw [turnD] at ex ey
  all_goals
    repeat' split at ex
    all_goals repeat' split at ey
    all_goals first
      | contradiction
      | (exfalso; simp (disch := omega) only [ite_f, ite_t] at hk'; omega)
      | (cases ex; cases ey; refine ⟨rfl, ?_, ?_⟩ <;> simp only <;> omega)

theorem lt_halt {x y : St} (h : Lt x y) (hx : Odd x) (ex : turn x = none) (ey : turn y = none) : False := by
  obtain ⟨s, n, k⟩ := x
  obtain ⟨s', n', k'⟩ := y
  obtain ⟨rfl, h₁, h₂⟩ := h
  obtain ⟨_, o₂⟩ := hx
  have t : ∀ s n k, turn (s, n, k) = none → k = 1 := by
    intro s n k e
    cases s
    case' A => rw [turnA] at e
    case' D => rw [turnD] at e
    all_goals
      repeat' split at e
      all_goals first | assumption | cases e
  have := t _ _ _ ex; have := t _ _ _ ey
  simp only at h₁; omega

/-! ## Rows of doublings -/

theorem dbl_turn {x : St} (h : Dbl x) (hx : Odd x) : ∃ n k, x = (.D, n, k) ∧ turn x = some (.D, 2 * n + 7, k - (n + 5) / 2) ∧ n + 5 < 2 * k ∧ n % 2 = 1 := by
  obtain ⟨s, n, k⟩ := x
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨o, _⟩ := hx
  simp only at h₁ h₂ o; subst h₁
  refine ⟨n, k, rfl, ?_, h₂, o⟩
  rw [turnD, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem run_ex (w : Nat) : ∀ x : St, Odd x → x.2.2 ≤ w → ∃ r y, Run turn Dbl r x y := by
  induction w with
  | zero => intro x hx h; have := hx.2; omega
  | succ w ih =>
    intro x hx h
    by_cases d : Dbl x
    · obtain ⟨n, k, rfl, e, h₁, h₂⟩ := dbl_turn d hx
      obtain ⟨r, y, h'⟩ := ih _ (turn_reach hx e).2 (by simp only at h ⊢; omega)
      exact ⟨r + 1, y, .go d e h'⟩
    · exact ⟨0, x, .stop d⟩

/-- The size of a state. -/
def size (x : St) : Nat := x.2.1 + 2 * x.2.2

/-- After `r` doublings `n + 7` is `2^r` times larger, and the size has grown by `2 r`. -/
theorem run_size {r : Nat} {x y : St} (h : Run turn Dbl r x y) (hx : Odd x) :
    y.2.1 + 7 = 2 ^ r * (x.2.1 + 7) ∧ size y = size x + 2 * r ∧ Odd y ∧ ¬ Dbl y := by
  induction h with
  | stop d => exact ⟨by simp, by simp, hx, d⟩
  | @go r x y z d e _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (turn_reach hx e).2
    obtain ⟨n, k, rfl, e', h₄, h₅⟩ := dbl_turn d hx
    rw [e'] at e; cases e
    refine ⟨?_, ?_, h₃⟩
    · rw [h₁, Nat.pow_succ, Nat.mul_assoc]; congr 1
    · rw [h₂]; simp only [size]; omega

theorem run_lt {r m : Nat} {x y : St} (h : Run turn Dbl r x y) (hx : Odd x) (hm : size x < 2 ^ m) : r < m := by
  obtain ⟨h₁, h₂, h₃, _⟩ := run_size h hx
  have := h₃.2
  have := hx.1
  apply Classical.byContradiction; intro hr
  have p : 2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  have q := Nat.mul_le_mul_left (2 ^ r) (show 8 ≤ x.2.1 + 7 by omega)
  have l : r < 2 ^ r := Nat.lt_two_pow_self
  unfold size at h₂ hm; omega

theorem turn_size {x y : St} (hx : Odd x) (d : ¬ Dbl x) (h : turn x = some y) : size y ≤ 2 * size x + 4 := by
  obtain ⟨s, n, k⟩ := x
  obtain ⟨o₁, o₂⟩ := hx
  simp only at o₁ o₂
  unfold size
  cases s
  case' A => rw [turnA] at h
  case' D =>
    replace d : ¬ n + 5 < 2 * k := fun h => d ⟨rfl, h⟩
    rw [turnD] at h
  all_goals
    repeat' split at h
    all_goals first | contradiction | (cases h; simp only; omega) | (exfalso; omega)

theorem lt_dbl {x y x' y' : St} (ox : Odd x) (oy : Odd y) (l : Lt x y) (d : Dbl x) (d' : Dbl y) (e : turn x = some x')
    (e' : turn y = some y') : Lt x' y' := by
  obtain ⟨n, k, rfl, t, h₁, h₂⟩ := dbl_turn d ox
  obtain ⟨n', k', rfl, t', h₁', h₂'⟩ := dbl_turn d' oy
  rw [t] at e; rw [t'] at e'; cases e; cases e'
  obtain ⟨_, l₁, l₂⟩ := l
  simp only at l₁ l₂
  exact ⟨rfl, by simp only; omega, by simp only; omega⟩

theorem walk : Walk turn Dbl Odd Ord size kind 3 3 where
  good h e := (turn_reach h e).2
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

/-! ## Solid blocks -/

/-- The walk from the solid block of length `N = 2 j + 1`, after its conversion. -/
def start (s : Sd) (j : Nat) : St := (.D, cc s, j + 1)

/-- **Few solid blocks halt.**  Of the odd lengths `N` with `N + 4 < 2^m`, fewer than `(3 (m + 3R) + 1)^(R + 1)` halt within `R + 1` rounds. -/
theorem few (s : Sd) (R m : Nat) : ∃ L : List Nat, L.length < (3 * (m + 3 * R) + 1) ^ (R + 1) ∧
    ∀ N, N % 2 = 1 → N + 4 < 2 ^ m → Stops turn Dbl R (start s (N / 2)) → N ∈ L := by
  have hc : cc s = 1 ∨ cc s = 3 := by cases s <;> simp [cc]
  have H : Chain Odd Ord size (fun x => ∃ N, N % 2 = 1 ∧ N + 4 < 2 ^ m ∧ x = start s (N / 2)) m := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨N, _, _, rfl⟩; exact ⟨by simp only [start]; omega, by simp only [start]; omega⟩
    · rintro x ⟨N, _, h, rfl⟩; simp only [start, size]; omega
    · rintro x x' ⟨N, h, _, rfl⟩ ⟨N', h', _, rfl⟩
      rcases Nat.lt_trichotomy (N / 2) (N' / 2) with l | l | l
      · exact .inr (.inl ⟨rfl, by simp only [start]; omega, Nat.le_refl _⟩)
      · exact .inl (by rw [l])
      · exact .inr (.inr ⟨rfl, by simp only [start]; omega, Nat.le_refl _⟩)
  obtain ⟨l, hl, L, a, b⟩ := count walk R m _ H
  refine ⟨L.map fun x => 2 * x.2.2 - 1, by simp; omega, fun N h h₁ h₂ => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨N, h, h₁, rfl⟩, h₂⟩, by simp only [start]; omega⟩

/-- **All other solid blocks run on.** -/
theorem runs (s : Sd) (R N : Nat) (h : N % 2 = 1) (hs : ¬ Stops turn Dbl R (start s (N / 2))) : ∃ n c, R ≤ n ∧ steps n (enc (s, N, 0)) = some c := by
  obtain ⟨n₁, _, s₁⟩ := convert s N h
  rw [show (N + 1) / 2 = N / 2 + 1 by omega] at s₁
  have o : Odd (start s (N / 2)) := by cases s <;> exact ⟨by simp [start, cc], by simp [start]⟩
  obtain ⟨n, c, l, s₂⟩ := TM.History.runs (δ := trans) (enc := enc) (Good := Odd)
    (fun h e => ⟨(turn_reach h e).2, (turn_reach h e).1⟩) (fun x h => run_ex _ x h (Nat.le_refl _)) R _ o hs
  exact ⟨n₁ + n, c, by omega, steps_seq trans s₁ s₂⟩

#print axioms few
#print axioms runs

end H132148.Few
