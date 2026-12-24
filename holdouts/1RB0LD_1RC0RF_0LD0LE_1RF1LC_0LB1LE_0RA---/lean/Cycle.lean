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

end H18251
