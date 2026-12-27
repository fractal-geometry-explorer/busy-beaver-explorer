import Carry

/-! # 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---: a whole cycle of the low digits, counted in trips

`Carry.lean` proves one trip of the odometer (`trip_A`, `trip_B`).  Here the trips are added up: if the lowest `k`
digits all show `1` (digit 0), then after exactly `4^k - 1` trips they all show `0110` (digit 3), and every block
has changed by a closed-form amount.  This is the count the accelerator `c/digits_acc.c` uses for its jumps over
many visits: any number of visits is a sum of such cycles and single trips.

Digits are numbered from the right, digit 1 being the last one; block `i` is the block on the left of digit `i`.
Written by hand. -/

namespace H18251

open TM

/-- The blocks of digits `k, k-1, ..., 1`, in that order (as `DL` wants them). -/
def toL : Nat → (Nat → Nat) → List Nat
  | 0, _ => []
  | k + 1, g => g (k + 1) :: toL k g

/-- Digits that all show `1`, each with its block on the left: the counterpart of `DL`. -/
def ZL : List Nat → Tape → Tape
  | [], L => L
  | b :: bs, L => ZL bs (cons true (rep (b + 1) [false, true, false] L))

theorem toL_congr (k : Nat) (g g' : Nat → Nat) (h : ∀ i, 1 ≤ i → i ≤ k → g i = g' i) : toL k g = toL k g' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [toL]
    rw [h (k + 1) (by omega) (by omega), ih (fun i h1 h2 => h i h1 (by omega))]

theorem toL_map (k : Nat) (g : Nat → Nat) : (toL k g).map (· + 1) = toL k (fun i => g i + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [toL, List.map_cons, ih]

theorem fin2 (bs : List Nat) (x : Nat) : ∀ Y : Tape,
    Fin 2 bs x Y = rep (x + 2 + 1) [false, true, false] (ZL (bs.map (· + 1)) Y) := by
  induction bs with
  | nil =>
    intro Y
    show rep (2 + x + 1) _ _ = _
    rw [show 2 + x + 1 = x + 2 + 1 by omega]
    rfl
  | cons b bs ih =>
    intro Y
    show Fin 2 bs x (cons true (rep (2 + b) [false, true, false] Y)) = _
    rw [ih, show 2 + b = b + 1 + 1 by omega]
    rfl

/-- What the last block gains in a trip: `δ + 1` copies if no digit is carried, two otherwise. -/
def gain (δ : Nat) : Nat → Nat
  | 0 => δ + 1
  | _ + 1 => 2

/-- The right-end configuration with a last block of `x + 1` copies. -/
def RE (x : Nat) (T : Tape) : Config := ⟨rep (x + 1) [false, true, false] T, blank, .F⟩

theorem finform (δ k : Nat) (g : Nat → Nat) (x : Nat) (L : Tape) :
    (⟨Fin (δ + 1) (toL k g) x L, blank, .F⟩ : Config)
      = RE (x + gain δ k) (ZL (toL k (fun i => g i + if i = k then δ else 1)) L) := by
  cases k with
  | zero =>
    show (⟨rep (δ + 1 + x + 1) _ _, blank, .F⟩ : Config) = ⟨rep (x + (δ + 1) + 1) _ _, blank, .F⟩
    rw [show δ + 1 + x + 1 = x + (δ + 1) + 1 by omega]
    rfl
  | succ k =>
    have e : toL k (fun i => g i + 1) = toL k (fun i => g i + if i = k + 1 then δ else 1) :=
      toL_congr k _ _ (fun i _ h2 => by simp only [show ¬ (i = k + 1) by omega, ite_false])
    have e2 : toL (k + 1) (fun i => g i + if i = k + 1 then δ else 1)
        = (g (k + 1) + δ) :: toL k (fun i => g i + if i = k + 1 then δ else 1) := by
      simp only [toL, ite_true]
    rw [e2, ← e, ← toL_map]
    show (⟨Fin 2 (toL k g) x (cons true (rep (δ + 1 + g (k + 1)) [false, true, false] L)), blank, .F⟩ : Config) = _
    rw [fin2, show δ + 1 + g (k + 1) = g (k + 1) + δ + 1 by omega]
    rfl

/-- A number of trips of the odometer, each one an instance of `trip_A` or `trip_B`. -/
inductive Trips : Nat → Config → Config → Prop
  | refl (c : Config) : Trips 0 c c
  | a (bs : List Nat) (x : Nat) (L : Tape) :
      Trips 1 (RE x (DL bs (cons true L))) ⟨Fin 1 bs x (cons false L), blank, .F⟩
  | b (bs : List Nat) (x : Nat) (L : Tape) :
      Trips 1 (RE x (DL bs (cons false (rep 2 [false, true, false] L))))
        ⟨Fin 2 bs x (cons true (cons true (cons true (cons false L)))), blank, .F⟩
  | trans {m n : Nat} {c₁ c₂ c₃ : Config} : Trips m c₁ c₂ → Trips n c₂ c₃ → Trips (m + n) c₁ c₃

/-- Trips are runs of the machine. -/
theorem Trips.reach {n : Nat} {c c' : Config} (h : Trips n c c') : Reach c c' := by
  induction h with
  | refl c => exact Reach.refl c
  | a bs x L => exact trip_A bs x L
  | b bs x L => exact trip_B bs x L
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem Trips.congr {m n : Nat} {c₁ c₂ c₁' c₂' : Config} (h : Trips m c₁ c₂) (h1 : c₁ = c₁') (h2 : c₂ = c₂')
    (hn : m = n) : Trips n c₁' c₂' := by
  subst h1 h2 hn; exact h

theorem tripA' (k : Nat) (g : Nat → Nat) (x : Nat) (L : Tape) :
    Trips 1 (RE x (DL (toL k g) (cons true L)))
      (RE (x + gain 0 k) (ZL (toL k (fun i => g i + if i = k then 0 else 1)) (cons false L))) :=
  (Trips.a (toL k g) x L).congr rfl (finform 0 k g x (cons false L)) rfl

theorem tripB' (k : Nat) (g : Nat → Nat) (x : Nat) (L : Tape) :
    Trips 1 (RE x (DL (toL k g) (cons false (rep 2 [false, true, false] L))))
      (RE (x + gain 1 k) (ZL (toL k (fun i => g i + if i = k then 1 else 1))
        (cons true (cons true (cons true (cons false L)))))) :=
  (Trips.b (toL k g) x L).congr rfl (finform 1 k g x _) rfl

/-- What block `i` loses, less one, while the lowest `k` digits go from all 0 to all 3. -/
def ee (k i : Nat) : Nat := if i = k then 1 else 6 * 4 ^ (k - 1 - i)

/-- What the last block gains in that time. -/
def lam : Nat → Nat
  | 0 => 0
  | 1 => 4
  | k + 2 => 4 * lam (k + 1) + 6

theorem ee_self (k : Nat) : ee k k = 1 := by simp [ee]

theorem ee_succ (k i : Nat) (h2 : i ≤ k) : ee (k + 1) i = 4 * ee k i + (if i = k then 2 else 0) := by
  by_cases hik : i = k
  · subst hik
    simp [ee]
  · have h3 : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
    simp only [ee, hik, show ¬ (i = k + 1) by omega, ite_false, h3, Nat.pow_succ]
    generalize 4 ^ (k - 1 - i) = p
    omega

theorem lam_succ (k : Nat) : lam (k + 1) = 4 * lam k + (gain 0 k + gain 1 k + gain 0 k) := by
  cases k with
  | zero => rfl
  | succ k => simp only [lam, gain]

/-- **A whole cycle of the lowest `k` digits.**  From `L 1 (010)^(g₁'+1) 1 ... 1 (010)^(x+1) F>`-shaped tape, that
is every one of the lowest `k` digits showing digit 0 with block `i` holding `g i + ee k i + 2` copies, exactly
`4^k - 1` trips lead to the same digits all showing digit 3, block `i` holding `g i + 1` copies and the last block
`lam k` copies more.  Block `k` loses 2 copies, block `i < k` loses `6·4^(k-1-i) + 1`, and the last block gains
`6·4^(k-1) - 2`. -/
theorem cycle : ∀ (k : Nat) (g : Nat → Nat) (x : Nat) (L : Tape),
    Trips (4 ^ k - 1) (RE x (ZL (toL k (fun i => g i + ee k i + 1)) L)) (RE (x + lam k) (DL (toL k g) L)) := by
  intro k
  induction k with
  | zero => intro g x L; exact Trips.refl _
  | succ k ih =>
    intro g x L
    let g1 : Nat → Nat := fun i => g i + 3 * ee k i + (if i = k then 2 else 0)
    let g2 : Nat → Nat := fun i => g i + 2 * ee k i + (if i = k then 1 else 0)
    let g3 : Nat → Nat := fun i => g i + ee k i + (if i = k then 1 else 0)
    have c01 : toL k (fun i => g i + ee (k + 1) i + 1) = toL k (fun i => g1 i + ee k i + 1) :=
      toL_congr k _ _ (fun i _ h2 => by
        have hs := ee_succ k i h2
        show g i + ee (k + 1) i + 1 = g i + 3 * ee k i + (if i = k then 2 else 0) + ee k i + 1
        omega)
    have c12 : toL k (fun i => g1 i + if i = k then 0 else 1) = toL k (fun i => g2 i + ee k i + 1) :=
      toL_congr k _ _ (fun i _ _ => by
        show g i + 3 * ee k i + (if i = k then 2 else 0) + (if i = k then 0 else 1)
          = g i + 2 * ee k i + (if i = k then 1 else 0) + ee k i + 1
        by_cases hik : i = k
        · subst hik; have := ee_self i; simp only [ite_true]; omega
        · simp only [hik, ite_false]; omega)
    have c23 : toL k (fun i => g2 i + if i = k then 1 else 1) = toL k (fun i => g3 i + ee k i + 1) :=
      toL_congr k _ _ (fun i _ _ => by
        show g i + 2 * ee k i + (if i = k then 1 else 0) + (if i = k then 1 else 1)
          = g i + ee k i + (if i = k then 1 else 0) + ee k i + 1
        by_cases hik : i = k
        · subst hik; simp only [ite_true]; omega
        · simp only [hik, ite_false]; omega)
    have c34 : toL k (fun i => g3 i + if i = k then 0 else 1) = toL k (fun i => g i + ee k i + 1) :=
      toL_congr k _ _ (fun i _ _ => by
        show g i + ee k i + (if i = k then 1 else 0) + (if i = k then 0 else 1) = g i + ee k i + 1
        by_cases hik : i = k
        · subst hik; simp only [ite_true]
        · simp only [hik, ite_false])
    have e3 : rep (g (k + 1) + 3) [false, true, false] L
        = rep 2 [false, true, false] (rep (g (k + 1) + 1) [false, true, false] L) := by
      rw [show g (k + 1) + 3 = 2 + (g (k + 1) + 1) by omega, rep_add]
    have h1 := ih g1 x (cons true (rep (g (k + 1) + 3) [false, true, false] L))
    have a1 := tripA' k g1 (x + lam k) (rep (g (k + 1) + 3) [false, true, false] L)
    rw [c12] at a1
    have h2 := ih g2 (x + lam k + gain 0 k) (cons false (rep (g (k + 1) + 3) [false, true, false] L))
    rw [e3] at h2
    have b2 := tripB' k g2 (x + lam k + gain 0 k + lam k) (rep (g (k + 1) + 1) [false, true, false] L)
    rw [c23] at b2
    have h3 := ih g3 (x + lam k + gain 0 k + lam k + gain 1 k)
      (cons true (cons true (cons true (cons false (rep (g (k + 1) + 1) [false, true, false] L)))))
    have a3 := tripA' k g3 (x + lam k + gain 0 k + lam k + gain 1 k + lam k)
      (cons true (cons true (cons false (rep (g (k + 1) + 1) [false, true, false] L))))
    rw [c34] at a3
    have h4 := ih g (x + lam k + gain 0 k + lam k + gain 1 k + lam k + gain 0 k)
      (cons false (cons true (cons true (cons false (rep (g (k + 1) + 1) [false, true, false] L)))))
    have all := (((((h1.trans a1).trans (h2.congr (by rw [e3]) rfl rfl)).trans b2).trans h3).trans a3).trans h4
    refine all.congr ?_ ?_ ?_
    · show RE x (ZL (toL k (fun i => g1 i + ee k i + 1)) (cons true (rep (g (k + 1) + 3) [false, true, false] L)))
        = RE x (ZL (toL k (fun i => g i + ee (k + 1) i + 1))
            (cons true (rep (g (k + 1) + ee (k + 1) (k + 1) + 1 + 1) [false, true, false] L)))
      rw [c01, ee_self]
    · show RE (x + lam k + gain 0 k + lam k + gain 1 k + lam k + gain 0 k + lam k) _ = RE (x + lam (k + 1)) _
      rw [lam_succ, show x + lam k + gain 0 k + lam k + gain 1 k + lam k + gain 0 k + lam k
        = x + (4 * lam k + (gain 0 k + gain 1 k + gain 0 k)) by omega]
      rfl
    · have hp : 0 < 4 ^ k := Nat.pow_pos (by omega)
      rw [Nat.pow_succ]
      omega

/-- The same as a run of the machine. -/
theorem cycle_reach (k : Nat) (g : Nat → Nat) (x : Nat) (L : Tape) :
    Reach (RE x (ZL (toL k (fun i => g i + ee k i + 1)) L)) (RE (x + lam k) (DL (toL k g) L)) :=
  (cycle k g x L).reach

/-! ## Any number of trips from any digits

Now the count from any digits of the lowest `k` places to any later ones of the same cycle.  The number the digits
show is `t`; after `n` more trips it is `t + n`, and the blocks are given in closed form by `sz`: written with the
sizes `B` the blocks would have at the number 0, block `i` has gained one copy at each multiple of `4^(i+1)` and
each time digit `i+1` stepped to 2, and lost two each time digit `i` stepped to 2. -/

/-! ### Arithmetic of a base-4 number read digit by digit -/

theorem p4 (k : Nat) : 0 < 4 ^ k := Nat.pow_pos (by omega)

theorem div_succ (t k : Nat) : t / 4 ^ (k + 1) = t / 4 ^ k / 4 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

/-- No carry out of the lowest `k` digits: the rest of the number stays. -/
theorem div_same (t k : Nat) (h : t % 4 ^ k + 1 < 4 ^ k) : (t + 1) / 4 ^ k = t / 4 ^ k := by
  have h1 := Nat.div_add_mod t (4 ^ k)
  have h2 : t + 1 = 4 ^ k * (t / 4 ^ k) + (t % 4 ^ k + 1) := by omega
  rw [h2, Nat.mul_add_div (p4 k), Nat.div_eq_of_lt h]; rfl

/-- A carry out of the lowest `k` digits: the rest goes up by one. -/
theorem div_carry (t k : Nat) (h : t % 4 ^ k + 1 = 4 ^ k) : (t + 1) / 4 ^ k = t / 4 ^ k + 1 := by
  have h1 := Nat.div_add_mod t (4 ^ k)
  have h2 : t + 1 = 4 ^ k * (t / 4 ^ k + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  rw [h2, Nat.mul_div_cancel_left _ (p4 k)]

theorem carry_low (t i : Nat) (h : t % 4 ^ (i + 1) + 1 = 4 ^ (i + 1)) : t % 4 ^ i + 1 = 4 ^ i ∧ t / 4 ^ i % 4 = 3 := by
  rw [Nat.pow_succ, Nat.mod_mul] at h
  have hp := p4 i
  have h1 : t % 4 ^ i < 4 ^ i := Nat.mod_lt _ hp
  have h2 : t / 4 ^ i % 4 < 4 := Nat.mod_lt _ (by omega)
  generalize t / 4 ^ i % 4 = r at h h2 ⊢
  generalize t % 4 ^ i = m at h h1 ⊢
  generalize 4 ^ i = p at h h1 hp ⊢
  have h3 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases h3 with h3 | h3 | h3 | h3 <;> subst h3 <;> omega

theorem carry_all (t : Nat) : ∀ k, t % 4 ^ k + 1 = 4 ^ k → ∀ i, i ≤ k → t % 4 ^ i + 1 = 4 ^ i := by
  intro k
  induction k with
  | zero => intro h i hi; have : i = 0 := by omega
            subst this; exact h
  | succ k ih =>
    intro h i hi
    by_cases hik : i = k + 1
    · subst hik; exact h
    · exact ih (carry_low t k h).1 i (by omega)

theorem carry_digit (t k i : Nat) (h : t % 4 ^ k + 1 = 4 ^ k) (hi : i < k) : t / 4 ^ i % 4 = 3 :=
  (carry_low t i (carry_all t k h (i + 1) (by omega))).2

theorem step_digit (t k : Nat) (h : t % 4 ^ (k + 1) + 1 < 4 ^ (k + 1)) (hc : t % 4 ^ k + 1 = 4 ^ k) :
    t / 4 ^ k % 4 < 3 := by
  rw [Nat.pow_succ, Nat.mod_mul] at h
  have h2 : t / 4 ^ k % 4 < 4 := Nat.mod_lt _ (by omega)
  generalize t / 4 ^ k % 4 = r at h h2 ⊢
  generalize t % 4 ^ k = m at h hc
  generalize 4 ^ k = p at h hc
  have h3 : r < 3 ∨ r = 3 := by omega
  rcases h3 with h3 | h3
  · exact h3
  · subst h3; omega

theorem mod_add_lt (t n k : Nat) (h : t % 4 ^ k + n < 4 ^ k) : (t + n) % 4 ^ k = t % 4 ^ k + n := by
  rw [← Nat.mod_add_mod]; exact Nat.mod_eq_of_lt h

/-- The digits 0, 1, 2, 3 as they stand on the tape, nearest cell first. -/
def digW : Nat → List Bool
  | 0 => [true]
  | 1 => [false]
  | 2 => [true, true, true, false]
  | _ => [false, true, true, false]

/-- The lowest `k` digits `d i`, each with its block of `s i` copies on the left. -/
def ST : Nat → (Nat → Nat) → (Nat → Nat) → Tape → Tape
  | 0, _, _, L => L
  | k + 1, d, s, L => ST k d s (app (digW (d (k + 1))) (rep (s (k + 1)) [false, true, false] L))

/-- Digit `i + 1` of `t`. -/
def dg (t : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => t / 4 ^ i % 4

/-- What block `i + 1` has gained when the number is `t`. -/
def up (t i : Nat) : Nat := t / 4 ^ (i + 2) + (t / 4 ^ (i + 1) + 2) / 4

/-- How often block `i + 1` has been drained (two copies each time). -/
def dr (t i : Nat) : Nat := (t / 4 ^ i + 2) / 4

/-- The blocks when the number is `t`. -/
def sz (B : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => B (i + 1) + up t i - 2 * dr t i

/-- The last block (less one copy). -/
def xl (X t : Nat) : Nat := X + t + t / 4 + (t + 2) / 4

/-- The right-end configuration when the lowest `k` digits show `t`. -/
def Vis (k : Nat) (B : Nat → Nat) (X : Nat) (L : Tape) (t : Nat) : Config := RE (xl X t) (ST k (dg t) (sz B t) L)

/-- No block of the lowest `k` has run out. -/
def Room (k : Nat) (B : Nat → Nat) (t : Nat) : Prop := ∀ i, i < k → 2 * dr t i + 1 ≤ B (i + 1) + up t i

theorem ST_three (k : Nat) (d s g : Nat → Nat) (hd : ∀ i, i < k → d (i + 1) = 3)
    (hs : ∀ i, i < k → s (i + 1) = g (i + 1) + 1) : ∀ L, ST k d s L = DL (toL k g) L := by
  induction k with
  | zero => intro L; rfl
  | succ k ih =>
    intro L
    simp only [ST, toL, DL]
    rw [hd k (by omega), hs k (by omega),
      ih (fun i h => hd i (by omega)) (fun i h => hs i (by omega))]
    rfl

theorem ST_zero (k : Nat) (d s g : Nat → Nat) (hd : ∀ i, i < k → d (i + 1) = 0)
    (hs : ∀ i, i < k → s (i + 1) = g (i + 1) + 1) : ∀ L, ST k d s L = ZL (toL k g) L := by
  induction k with
  | zero => intro L; rfl
  | succ k ih =>
    intro L
    simp only [ST, toL, ZL]
    rw [hd k (by omega), hs k (by omega),
      ih (fun i h => hd i (by omega)) (fun i h => hs i (by omega))]
    rfl

theorem xl_step (X t k : Nat) (hc : t % 4 ^ k + 1 = 4 ^ k) (hq : t / 4 ^ k % 4 < 3) :
    xl X (t + 1) = xl X t + gain (if t / 4 ^ k % 4 = 1 then 1 else 0) k := by
  cases k with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one] at *
    simp only [xl, gain]
    split <;> omega
  | succ k =>
    have h := carry_digit t (k + 1) 0 hc (by omega)
    simp only [Nat.pow_zero, Nat.div_one] at h
    simp only [xl, gain]
    omega

/-- **One trip, whatever the lowest `k` digits are**, as long as they do not all show 3. -/
theorem vis_step (B : Nat → Nat) (X t : Nat) : ∀ (k : Nat) (L : Tape), t % 4 ^ k + 1 < 4 ^ k →
    Room k B t → Room k B (t + 1) → Trips 1 (Vis k B X L t) (Vis k B X L (t + 1)) := by
  intro k
  induction k with
  | zero => intro L h; simp at h
  | succ k ih =>
    intro L h r0 r1
    by_cases hc : t % 4 ^ k + 1 < 4 ^ k
    · have hd := div_same t k hc
      have h1 := ih (app (digW (dg t (k + 1))) (rep (sz B t (k + 1)) [false, true, false] L)) hc
        (fun i hi => r0 i (by omega)) (fun i hi => r1 i (by omega))
      refine h1.congr rfl ?_ rfl
      have e1 : dg (t + 1) (k + 1) = dg t (k + 1) := by simp only [dg, hd]
      have e2 : sz B (t + 1) (k + 1) = sz B t (k + 1) := by simp only [sz, up, dr, div_succ, hd]
      simp only [Vis, ST, e1, e2]
    · have hc : t % 4 ^ k + 1 = 4 ^ k := by
        have := Nat.mod_lt t (p4 k)
        omega
      have hq := step_digit t k h hc
      have hd := div_carry t k hc
      have R0 := r0 k (by omega)
      have R1 := r1 k (by omega)
      let g : Nat → Nat := fun i => sz B t i - 1
      let δ : Nat := if t / 4 ^ k % 4 = 1 then 1 else 0
      have low0 : ∀ T, ST k (dg t) (sz B t) T = DL (toL k g) T :=
        ST_three k _ _ g (fun i hi => carry_digit t k i hc hi) (fun i hi => by
          have := r0 i (by omega)
          show sz B t (i + 1) = sz B t (i + 1) - 1 + 1
          simp only [sz]; omega)
      have low1 : ∀ T, ST k (dg (t + 1)) (sz B (t + 1)) T = ZL (toL k (fun i => g i + if i = k then δ else 1)) T :=
        ST_zero k _ _ _ (fun i hi => by
          have a := carry_digit t k i hc hi
          have b := div_carry t i (carry_all t k hc i (by omega))
          simp only [dg, b]; omega) (fun i hi => by
          have a := carry_digit t k i hc hi
          have b := div_carry t i (carry_all t k hc i (by omega))
          have b' := div_carry t (i + 1) (carry_all t k hc (i + 1) (by omega))
          have R := r0 i (by omega)
          have R' := r1 i (by omega)
          show sz B (t + 1) (i + 1) = sz B t (i + 1) - 1 + (if i + 1 = k then δ else 1) + 1
          by_cases hik : i + 1 = k
          · subst hik
            simp only [ite_true, δ]
            simp only [sz, up, dr, div_succ t (i + 1), div_succ (t + 1) (i + 1), b, b'] at *
            split <;> omega
          · have a' := carry_digit t k (i + 1) hc (by omega)
            simp only [hik, ite_false]
            simp only [sz, up, dr, div_succ t (i + 1), div_succ (t + 1) (i + 1), b, b'] at *
            omega)
      have hx := xl_step X t k hc hq
      simp only [Vis, ST]
      rw [low0, low1, hx]
      have hq3 : t / 4 ^ k % 4 = 0 ∨ t / 4 ^ k % 4 = 1 ∨ t / 4 ^ k % 4 = 2 := by omega
      simp only [up, dr, div_succ t (k + 1), div_succ (t + 1) (k + 1), div_succ t k, div_succ (t + 1) k, hd] at R0 R1
      rcases hq3 with q | q | q
      · have d0 : dg t (k + 1) = 0 := q
        have d1 : dg (t + 1) (k + 1) = 1 := by simp only [dg, hd]; omega
        have e2 : sz B (t + 1) (k + 1) = sz B t (k + 1) := by
          simp only [sz, up, dr, div_succ t (k + 1), div_succ (t + 1) (k + 1), div_succ t k, div_succ (t + 1) k, hd]
          omega
        have hδ : δ = 0 := by simp [δ, q]
        rw [d0, d1, e2, hδ, q]
        exact tripA' k g (xl X t) (rep (sz B t (k + 1)) [false, true, false] L)
      · have d0 : dg t (k + 1) = 1 := q
        have d1 : dg (t + 1) (k + 1) = 2 := by simp only [dg, hd]; omega
        have e2 : sz B t (k + 1) = 2 + sz B (t + 1) (k + 1) := by
          simp only [sz, up, dr, div_succ t (k + 1), div_succ (t + 1) (k + 1), div_succ t k, div_succ (t + 1) k, hd]
          omega
        have hδ : δ = 1 := by simp [δ, q]
        rw [d0, d1, e2, hδ, q, rep_add]
        exact tripB' k g (xl X t) (rep (sz B (t + 1) (k + 1)) [false, true, false] L)
      · have d0 : dg t (k + 1) = 2 := q
        have d1 : dg (t + 1) (k + 1) = 3 := by simp only [dg, hd]; omega
        have e2 : sz B (t + 1) (k + 1) = sz B t (k + 1) := by
          simp only [sz, up, dr, div_succ t (k + 1), div_succ (t + 1) (k + 1), div_succ t k, div_succ (t + 1) k, hd]
          omega
        have hδ : δ = 0 := by simp [δ, q]
        rw [d0, d1, e2, hδ, q]
        exact tripA' k g (xl X t) (cons true (cons true (cons false (rep (sz B t (k + 1)) [false, true, false] L))))

/-- **Any number of trips.**  With `t` on the lowest `k` digits and `t + n` still in the same cycle, exactly `n` trips
lead to `t + n`, if no block runs out on the way. -/
theorem vis_many (k : Nat) (B : Nat → Nat) (X : Nat) (L : Tape) (t : Nat) : ∀ n, t % 4 ^ k + n < 4 ^ k →
    (∀ m, m ≤ n → Room k B (t + m)) → Trips n (Vis k B X L t) (Vis k B X L (t + n)) := by
  intro n
  induction n with
  | zero => intro _ _; exact Trips.refl _
  | succ n ih =>
    intro h r
    have h1 := ih (by omega) (fun m hm => r m (by omega))
    have h2 := vis_step B X (t + n) k L (by rw [mod_add_lt t n k (by omega)]; omega) (r n (by omega)) (r (n + 1) (by omega))
    exact h1.trans h2

theorem dr_mono (i s t : Nat) (h : s ≤ t) : dr s i ≤ dr t i :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_right h) 2)

theorem up_mono (i s t : Nat) (h : s ≤ t) : up s i ≤ up t i :=
  Nat.add_le_add (Nat.div_le_div_right h) (Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_right h) 2))

/-- The same with one check instead of `n`: the blocks as they are at the start survive all the drains up to the
end.  This is the test the accelerator makes before a jump. -/
theorem vis_jump (k : Nat) (B : Nat → Nat) (X : Nat) (L : Tape) (t n : Nat) (h : t % 4 ^ k + n < 4 ^ k)
    (hr : ∀ i, i < k → 2 * dr (t + n) i + 1 ≤ B (i + 1) + up t i) :
    Trips n (Vis k B X L t) (Vis k B X L (t + n)) :=
  vis_many k B X L t n h (fun m hm i hi => by
    have a := dr_mono i (t + m) (t + n) (by omega)
    have b := up_mono i t (t + m) (by omega)
    have c := hr i hi
    omega)

end H18251
