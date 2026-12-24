import Second

/-! # 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA---: any number of trips of the second form

`Second.lean` proves one trip of the odometer in its second form.  Here the trips are added up, from any digits of the
lowest `k` places to any later ones of the same cycle, for digits of any width (`jump2`).  This is the count behind
the function `bulk2` of `c/digits_acc.c`.

The tape at a visit is cut a little differently from the README: a copy of `100` that ends a digit C or D is counted
with the block on its right, so the digit words are A = `(10)^(2e+2)`, B = `(10)^(2e+1) 00`, C = `1110 (10)^(2e)`,
D = `1110 (10)^(2e-1) 00`, or `1` for width 0.  In this cut blocks never grow: block `i` (on the left of digit `i`)
loses a copy each time digit `i` steps from B to C, each time digit `i+1` steps from A to B, and once more in every
cycle of digit `i+1`: at the step from C to D if its width is at least 1, at the step from D to A if it is 0.
Written by hand (the arithmetic lemmas are the ones of `Cycle.lean`). -/

namespace H18251

open TM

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

/-! ### The tape -/

/-- A digit word of width `e`, nearest cell first, in front of the tape `L`. -/
def W2 : Nat → Nat → Tape → Tape
  | 0, e, L => rep (e + 1) [false, true, false, true] L
  | 1, e, L => cons false (cons false (cons false (cons true (rep e [false, true, false, true] L))))
  | 2, e, L => rep e [false, true, false, true] (cons false (cons true (cons true (cons true L))))
  | _, 0, L => cons true L
  | _, e + 1, L => cons false (cons false (cons false (cons true (rep e [false, true, false, true]
      (cons false (cons true (cons true (cons true L))))))))

/-- The lowest `k` digits `d i` of widths `w i`, each with its block of `s i` copies of `100` on the left. -/
def ST2 : Nat → (Nat → Nat) → (Nat → Nat) → (Nat → Nat) → Tape → Tape
  | 0, _, _, _, L => L
  | k + 1, d, w, s, L => ST2 k d w s (W2 (d (k + 1)) (w (k + 1)) (rep (s (k + 1)) [false, false, true] L))

/-- The visit of the right end with a last block of `x` copies. -/
def RE2 (x : Nat) (T : Tape) : Config := ⟨cons false (cons true (rep x [false, false, true] T)), blank, .F⟩

def wd : Nat → Option Nat
  | 0 => none
  | j + 1 => some j

/-- The digits `k, ..., 1` as the list that `DL2` wants, for blocks of `g i + 2` copies. -/
def toE : Nat → (Nat → Nat) → (Nat → Nat) → List (Nat × Option Nat)
  | 0, _, _ => []
  | k + 1, w, g => (g (k + 1), wd (w (k + 1))) :: toE k w g

theorem ST2_three (k : Nat) (d w s g : Nat → Nat) (hd : ∀ i, i < k → d (i + 1) = 3)
    (hs : ∀ i, i < k → s (i + 1) = g (i + 1) + 2) : ∀ L, ST2 k d w s L = DL2 (toE k w g) L := by
  induction k with
  | zero => intro L; rfl
  | succ k ih =>
    intro L
    simp only [ST2, toE]
    rw [hd k (by omega), hs k (by omega), ih (fun i h => hd i (by omega)) (fun i h => hs i (by omega))]
    cases w (k + 1) <;> rfl

/-- What a carry leaves behind for the block on the right of a digit of width `w`. -/
def kap : Nat → Nat
  | 0 => 1
  | _ + 1 => 2

/-- What the last block gains: from the stepped digit itself (`κ`) if nothing was carried. -/
def gain2 (κ : Nat) (w : Nat → Nat) : Nat → Nat
  | 0 => κ
  | _ + 1 => kap (w 1)

theorem last_form (n : Nat) (M : Tape) :
    rep (n + 1) [false, true, false] M = cons false (cons true (rep n [false, false, true] (cons false M))) := by
  have h := rep_rotate n [false, true] [false, false, true] [false, true, false] rfl (cons false M)
  simp only [app_cons, app_nil] at h
  rw [h]
  have h2 := rep_app_comm n [false, true, false] M
  simp only [app_cons, app_nil] at h2
  exact h2.symm

theorem shiftA (e : Nat) (T : Tape) :
    cons false (rep e [true, false, true, false] T) = rep e [false, true, false, true] (cons false T) :=
  rep_rotate e [false] [true, false, true, false] [false, true, false, true] rfl T

/-- The carried part after a trip, read again as digits A with their blocks. -/
theorem fin2_form (x : Nat) (w g s' : Nat → Nat) : ∀ (k κ : Nat) (M : Tape), 1 ≤ κ →
    (∀ i, i < k → s' (i + 1) = g (i + 1) + if i + 1 = k then κ else kap (w (i + 2))) →
    (⟨Fin2 κ (toE k w g) x M, blank, .F⟩ : Config)
      = RE2 (x + gain2 κ w k) (ST2 k (fun _ => 0) w s' (cons false M)) := by
  intro k
  induction k with
  | zero =>
    intro κ M _ _
    show (⟨rep (κ + x + 1) [false, true, false] M, blank, .F⟩ : Config) = _
    rw [last_form, Nat.add_comm κ x]; rfl
  | succ k ih =>
    intro κ M hκ hs
    have h0 := hs k (by omega)
    simp only [ite_true] at h0
    have hlow : ∀ i, i < k → s' (i + 1) = g (i + 1) + if i + 1 = k then kap (w (k + 1)) else kap (w (i + 2)) := by
      intro i hi
      have := hs i (by omega)
      rw [ite_eq_right (by omega)] at this
      by_cases hik : i + 1 = k
      · subst hik; simpa using this
      · simpa [hik] using this
    have hg : ∀ κ', gain2 κ' w (k + 1) = gain2 (kap (w (k + 1))) w k := by
      intro κ'; cases k <;> rfl
    obtain ⟨p, hp⟩ : ∃ p, κ + g (k + 1) = p + 1 := ⟨κ + g (k + 1) - 1, by omega⟩
    have eb : cons false (rep (κ + g (k + 1)) [false, true, false] M)
        = rep (κ + g (k + 1)) [false, false, true] (cons false M) :=
      rep_rotate _ [false] [false, true, false] [false, false, true] rfl M
    rw [hg]
    cases hw : w (k + 1) with
    | zero =>
      have h := ih 1 (rep 1 [true, false, true, false] (rep (κ + g (k + 1)) [false, true, false] M)) (by omega)
        (by rw [hw] at hlow; exact hlow)
      simp only [toE, hw, wd, Fin2]
      rw [h, shiftA, eb]
      simp only [ST2, hw, W2, h0, kap]
      rw [Nat.add_comm (g (k + 1)) κ]
    | succ j =>
      have h := ih 2 (rep 2 [true, false, true, false] (rep j [true, false, true, false]
        (rep (κ + g (k + 1)) [false, true, false] M))) (by omega) (by rw [hw] at hlow; exact hlow)
      simp only [toE, hw, wd, Fin2]
      rw [h, ← rep_add, shiftA, eb]
      simp only [ST2, hw, W2, h0, kap]
      rw [Nat.add_comm (g (k + 1)) κ, show 2 + j = j + 1 + 1 by omega]

/-! ### Counting trips -/

/-- A number of trips of the second form, each one an instance of `trip2_A`, `trip2_B` or `trip2_C`. -/
inductive Trips2 : Nat → Config → Config → Prop
  | refl (c : Config) : Trips2 0 c c
  | a (es : List (Nat × Option Nat)) (x : Nat) (L : Tape) :
      Trips2 1 (RE2 x (DL2 es (cons false (cons true (cons false (cons true L))))))
        ⟨Fin2 1 es x (cons false (cons false (cons true L))), blank, .F⟩
  | b (es : List (Nat × Option Nat)) (x j : Nat) (L : Tape) :
      Trips2 1 (RE2 x (DL2 es (cons false (cons false (cons false (cons true
          (rep j [false, true, false, true] (cons false (cons false (cons true L))))))))))
        ⟨Fin2 2 es x (rep j [true, false, true, false] (cons true (cons true (cons true L)))), blank, .F⟩
  | c (es : List (Nat × Option Nat)) (x : Nat) (L : Tape) :
      Trips2 1 (RE2 x (DL2 es (cons false (cons true (cons true (cons true L))))))
        ⟨Fin2 1 es x (cons false (cons true (cons true L))), blank, .F⟩
  | trans {m n : Nat} {c₁ c₂ c₃ : Config} : Trips2 m c₁ c₂ → Trips2 n c₂ c₃ → Trips2 (m + n) c₁ c₃

/-- Trips are runs of the machine. -/
theorem Trips2.reach {n : Nat} {c c' : Config} (h : Trips2 n c c') : Reach c c' := by
  induction h with
  | refl c => exact Reach.refl c
  | a es x L => exact trip2_A es x L
  | b es x j L => exact trip2_B es x j L
  | c es x L => exact trip2_C es x L
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem Trips2.congr {m n : Nat} {c₁ c₂ c₁' c₂' : Config} (h : Trips2 m c₁ c₂) (h1 : c₁ = c₁') (h2 : c₂ = c₂')
    (hn : m = n) : Trips2 n c₁' c₂' := by
  subst h1 h2 hn; exact h

/-- What stepping a digit from `q` gives the block on its right. -/
def kapq : Nat → Nat → Nat
  | 0, _ => 1
  | 1, _ => 2
  | _, 0 => 2
  | _, _ + 1 => 1

/-- One trip that steps a digit `q` < 3 of width `e` with a block of `m` copies on its left (one copy more before
the step from B to C). -/
theorem trip_any (k : Nat) (w g s' : Nat → Nat) (x q e m : Nat) (L : Tape) (hq : q < 3)
    (hs : ∀ i, i < k → s' (i + 1) = g (i + 1) + if i + 1 = k then kapq q e else kap (w (i + 2))) :
    Trips2 1 (RE2 x (DL2 (toE k w g) (W2 q e (rep (if q = 1 then m + 1 else m) [false, false, true] L))))
      (RE2 (x + gain2 (kapq q e) w k) (ST2 k (fun _ => 0) w s' (W2 (q + 1) e (rep m [false, false, true] L)))) := by
  have hq3 : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hq3 with h | h | h
  · subst h
    exact (Trips2.a (toE k w g) x (rep e [false, true, false, true] (rep m [false, false, true] L))).congr rfl
      (fin2_form x w g s' k 1 _ (by omega) hs) rfl
  · subst h
    have f := fin2_form x w g s' k 2 (rep e [true, false, true, false] (cons true (cons true (cons true
      (rep m [false, false, true] L))))) (by omega) hs
    rw [shiftA] at f
    exact (Trips2.b (toE k w g) x e (rep m [false, false, true] L)).congr rfl f rfl
  · subst h
    cases e with
    | succ e =>
      exact (Trips2.a (toE k w g) x (rep e [false, true, false, true] (cons false (cons true (cons true (cons true
        (rep m [false, false, true] L))))))).congr rfl (fin2_form x w g s' k 1 _ (by omega) hs) rfl
    | zero =>
      refine (Trips2.c (toE k w g) x (rep m [false, false, true] L)).congr rfl ?_ rfl
      cases k with
      | zero =>
        show (⟨rep (1 + x + 1) [false, true, false] _, blank, .F⟩ : Config) = _
        rw [last_form]
        have e1 := rep_app_comm (x + 1) [false, false, true] (cons true (rep m [false, false, true] L))
        simp only [app_cons, app_nil] at e1
        rw [Nat.add_comm 1 x, e1]; rfl
      | succ k =>
        let s2 : Nat → Nat := fun i => if i = k + 1 then g (k + 1) + 1 else s' i
        have f := fin2_form x w g s2 (k + 1) 1 (cons false (cons true (cons true (rep m [false, false, true] L))))
          (by omega) (fun i hi => by
            by_cases hik : i = k
            · subst hik; simp [s2]
            · have := hs i hi
              simpa [s2, hik] using this)
        rw [f]
        have low : ∀ T, ST2 k (fun _ => 0) w s2 T = ST2 k (fun _ => 0) w s' T := by
          have : ∀ n, n ≤ k → ∀ T, ST2 n (fun _ => 0) w s2 T = ST2 n (fun _ => 0) w s' T := by
            intro n
            induction n with
            | zero => intro _ T; rfl
            | succ n ihn =>
              intro hn T
              have : s2 (n + 1) = s' (n + 1) := by simp [s2]; omega
              simp only [ST2, this]
              exact ihn (by omega) _
          exact this k (Nat.le_refl k)
        have h0 := hs k (by omega)
        simp only [ite_true] at h0
        have h2 : s2 (k + 1) = g (k + 1) + 1 := by simp [s2]
        have e1 := rep_app_comm (g (k + 1) + 1) [false, false, true] (cons true (rep m [false, false, true] L))
        simp only [app_cons, app_nil] at e1
        simp only [ST2, low, h2, h0, kapq, e1]
        rfl

/-- Digit `i + 1` of `t`. -/
def dg (t : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => t / 4 ^ i % 4

/-- How often a digit of width `w` with `u` steps behind it has taken a copy from the block on its right. -/
def tk (w u : Nat) : Nat := (u + 3) / 4 + (if w = 0 then u else u + 1) / 4

/-- What block `i + 1` has lost when the number is `t`. -/
def loss (w : Nat → Nat) (t i : Nat) : Nat := (t / 4 ^ i + 2) / 4 + tk (w (i + 2)) (t / 4 ^ (i + 1))

/-- The blocks when the number is `t`. -/
def sz (w B : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => B (i + 1) - loss w t i

/-- The last block. -/
def xl (w : Nat → Nat) (X t : Nat) : Nat := X + 2 * t - tk (w 1) t

/-- The visit of the right end when the lowest `k` digits show `t`. -/
def Vis2 (k : Nat) (w B : Nat → Nat) (X : Nat) (L : Tape) (t : Nat) : Config :=
  RE2 (xl w X t) (ST2 k (dg t) w (sz w B t) L)

/-- Every block of the lowest `k` has at least two copies. -/
def Room (k : Nat) (w B : Nat → Nat) (t : Nat) : Prop := ∀ i, i < k → loss w t i + 2 ≤ B (i + 1)

theorem tk_le (w u : Nat) : tk w u ≤ 2 * u := by
  simp only [tk]; split <;> omega

/-- The change of a block when the digit on its left steps from `q` (or carries). -/
theorem tk_step (w u : Nat) : tk w (u + 1) + (if u % 4 = 3 then kap w else kapq (u % 4) w) = tk w u + 2 := by
  have h : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
  cases w with
  | zero => rcases h with h | h | h | h <;> simp only [h, tk, kap, kapq] <;> simp <;> omega
  | succ w => rcases h with h | h | h | h <;> simp only [h, tk, kap, kapq] <;> simp <;> omega

theorem ST2_congr (k : Nat) (d d' w s : Nat → Nat) (hd : ∀ i, i < k → d (i + 1) = d' (i + 1)) :
    ∀ L, ST2 k d w s L = ST2 k d' w s L := by
  induction k with
  | zero => intro L; rfl
  | succ k ih =>
    intro L
    simp only [ST2, hd k (by omega)]
    exact ih (fun i h => hd i (by omega)) _

/-- **One trip, whatever the lowest `k` digits are**, as long as they do not all show D. -/
theorem vis2_step (w B : Nat → Nat) (X t : Nat) : ∀ (k : Nat) (L : Tape), t % 4 ^ k + 1 < 4 ^ k →
    Room k w B t → Room k w B (t + 1) → Trips2 1 (Vis2 k w B X L t) (Vis2 k w B X L (t + 1)) := by
  intro k
  induction k with
  | zero => intro L h; simp at h
  | succ k ih =>
    intro L h r0 r1
    by_cases hc : t % 4 ^ k + 1 < 4 ^ k
    · have hd := div_same t k hc
      have h1 := ih (W2 (dg t (k + 1)) (w (k + 1)) (rep (sz w B t (k + 1)) [false, false, true] L)) hc
        (fun i hi => r0 i (by omega)) (fun i hi => r1 i (by omega))
      refine h1.congr rfl ?_ rfl
      have e1 : dg (t + 1) (k + 1) = dg t (k + 1) := by simp only [dg, hd]
      have e2 : sz w B (t + 1) (k + 1) = sz w B t (k + 1) := by simp only [sz, loss, div_succ, hd]
      simp only [Vis2, ST2, e1, e2]
    · have hc : t % 4 ^ k + 1 = 4 ^ k := by
        have := Nat.mod_lt t (p4 k)
        omega
      have hq := step_digit t k h hc
      have hd := div_carry t k hc
      have R0 := r0 k (by omega)
      have R1 := r1 k (by omega)
      let g : Nat → Nat := fun i => sz w B t i - 2
      have low0 : ∀ T, ST2 k (dg t) w (sz w B t) T = DL2 (toE k w g) T :=
        ST2_three k _ w _ g (fun i hi => carry_digit t k i hc hi) (fun i hi => by
          have := r0 i (by omega)
          show sz w B t (i + 1) = sz w B t (i + 1) - 2 + 2
          simp only [sz]; omega)
      have low1 : ∀ T, ST2 k (dg (t + 1)) w (sz w B (t + 1)) T = ST2 k (fun _ => 0) w (sz w B (t + 1)) T :=
        ST2_congr k _ _ w _ (fun i hi => by
          have a := carry_digit t k i hc hi
          have b := div_carry t i (carry_all t k hc i (by omega))
          simp only [dg, b]; omega)
      have hs : ∀ i, i < k → sz w B (t + 1) (i + 1)
          = g (i + 1) + if i + 1 = k then kapq (t / 4 ^ k % 4) (w (k + 1)) else kap (w (i + 2)) := by
        intro i hi
        have a := carry_digit t k i hc hi
        have b := div_carry t i (carry_all t k hc i (by omega))
        have b' := div_carry t (i + 1) (carry_all t k hc (i + 1) (by omega))
        have R := r0 i (by omega)
        have R' := r1 i (by omega)
        have T := tk_step (w (i + 2)) (t / 4 ^ (i + 1))
        show B (i + 1) - loss w (t + 1) i = B (i + 1) - loss w t i - 2 + _
        simp only [loss, b, b'] at R R' ⊢
        by_cases hik : i + 1 = k
        · subst hik
          simp only [show ¬ (t / 4 ^ (i + 1) % 4 = 3) by omega, ite_false] at T
          simp only [ite_true, show i + 1 + 1 = i + 2 from rfl]
          omega
        · have a' := carry_digit t k (i + 1) hc (by omega)
          simp only [a', ite_true] at T
          simp only [hik, ite_false]
          omega
      have hx : xl w X (t + 1) = xl w X t + gain2 (kapq (t / 4 ^ k % 4) (w (k + 1))) w k := by
        have T := tk_step (w 1) t
        have l0 := tk_le (w 1) t
        have l1 := tk_le (w 1) (t + 1)
        cases k with
        | zero =>
          simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add] at hq ⊢
          simp only [show ¬ (t % 4 = 3) by omega, ite_false] at T
          simp only [xl, gain2]
          omega
        | succ k =>
          have a := carry_digit t (k + 1) 0 hc (by omega)
          simp only [Nat.pow_zero, Nat.div_one] at a
          simp only [a, ite_true] at T
          simp only [xl, gain2]
          omega
      have d1 : dg (t + 1) (k + 1) = t / 4 ^ k % 4 + 1 := by simp only [dg, hd]; omega
      have e2 : sz w B t (k + 1)
          = if t / 4 ^ k % 4 = 1 then sz w B (t + 1) (k + 1) + 1 else sz w B (t + 1) (k + 1) := by
        have f : (t / 4 ^ k + 1) / 4 = t / 4 ^ k / 4 := by omega
        simp only [sz, loss, div_succ t k, div_succ (t + 1) k, hd, f] at R0 R1 ⊢
        split <;> omega
      have key := trip_any k w g (sz w B (t + 1)) (xl w X t) (t / 4 ^ k % 4) (w (k + 1)) (sz w B (t + 1) (k + 1)) L hq hs
      refine key.congr ?_ ?_ rfl
      · simp only [Vis2, ST2]
        rw [low0, e2]; rfl
      · simp only [Vis2, ST2]
        rw [low1, hx, d1]

/-- **Any number of trips.** -/
theorem vis2_many (k : Nat) (w B : Nat → Nat) (X : Nat) (L : Tape) (t : Nat) : ∀ n, t % 4 ^ k + n < 4 ^ k →
    (∀ m, m ≤ n → Room k w B (t + m)) → Trips2 n (Vis2 k w B X L t) (Vis2 k w B X L (t + n)) := by
  intro n
  induction n with
  | zero => intro _ _; exact Trips2.refl _
  | succ n ih =>
    intro h r
    have h1 := ih (by omega) (fun m hm => r m (by omega))
    have h2 := vis2_step w B X (t + n) k L (by rw [mod_add_lt t n k (by omega)]; omega) (r n (by omega))
      (r (n + 1) (by omega))
    exact h1.trans h2

theorem tk_mono (w u v : Nat) (h : u ≤ v) : tk w u ≤ tk w v := by
  simp only [tk]; split <;> omega

theorem loss_mono (w : Nat → Nat) (i s t : Nat) (h : s ≤ t) : loss w s i ≤ loss w t i :=
  Nat.add_le_add (Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_div_right h) 2))
    (tk_mono _ _ _ (Nat.div_le_div_right h))

/-- **The jump.**  With `t` on the lowest `k` digits, of any widths, and `t + n` still in the same cycle, exactly `n`
trips lead to `t + n`, if every block still has two copies at the end (blocks only shrink). -/
theorem jump2 (k : Nat) (w B : Nat → Nat) (X : Nat) (L : Tape) (t n : Nat) (h : t % 4 ^ k + n < 4 ^ k)
    (hr : Room k w B (t + n)) : Trips2 n (Vis2 k w B X L t) (Vis2 k w B X L (t + n)) :=
  vis2_many k w B X L t n h (fun m hm i hi => by
    have a := loss_mono w i (t + m) (t + n) (by omega)
    have b := hr i hi
    omega)

end H18251
